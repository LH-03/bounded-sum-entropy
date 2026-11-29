import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stirling's formula with its first correction and a uniform remainder -/

noncomputable section

open Finset Filter
open scoped Topology

namespace BoundedSumEntropy

private theorem stirling_step_lower (n : ℕ) :
    1/(12*((n:ℝ)+2)) - 1/(12*((n:ℝ)+3)) ≤
      Real.log (Stirling.stirlingSeq (n+1))-Real.log (Stirling.stirlingSeq (n+2)) := by
  have h := sum_le_hasSum ({0} : Finset ℕ) (fun _ _ => by positivity)
    (Stirling.log_stirlingSeq_sdiff_hasSum n)
  have h' : 1/(3*(2*(n:ℝ)+3)^2) ≤
      Real.log (Stirling.stirlingSeq (n+1))-Real.log (Stirling.stirlingSeq (n+2)) := by
    refine le_trans ?_ h
    simp only [sum_singleton, Nat.cast_zero, zero_add, Nat.cast_one, mul_one, pow_one, Nat.cast_add]
    apply le_of_eq
    field_simp
    ring
  calc
    _ = 1/(12*((n:ℝ)+2)*((n:ℝ)+3)) := by field_simp; ring
    _ ≤ 1/(3*(2*(n:ℝ)+3)^2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 ≤ (n:ℝ) by positivity])
    _ ≤ _ := h'

private theorem tendsto_stirling_log : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq (n+1)))
    atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have h : Tendsto (fun n : ℕ => Stirling.stirlingSeq (n+1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    (tendsto_add_atTop_iff_nat 1).mpr Stirling.tendsto_stirlingSeq_sqrt_pi
  exact (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp h

private theorem stirling_inv_tendsto (c : ℕ) :
    Tendsto (fun n : ℕ => 1/(12*((n:ℝ)+(c:ℝ)))) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat c).mpr (tendsto_const_div_atTop_nhds_zero_nat (1/12:ℝ))
  refine h.congr (fun n => ?_)
  change (1/12:ℝ)/(↑(n+c):ℝ) = _
  rw [div_div, Nat.cast_add]

theorem stirling_log_correction (n : ℕ) (hn : 1 ≤ n) :
    1/(12*((n:ℝ)+1)) ≤ Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) ∧
      Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) ≤ 1/(12*(n:ℝ)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  let S (k : ℕ) := Real.log (Stirling.stirlingSeq (k+1))
  let L : ℝ := Real.log (Real.sqrt Real.pi)
  let a (k : ℕ) := S k - 1/(12*((k:ℝ)+2))
  let b (k : ℕ) := S k - 1/(12*((k:ℝ)+1))
  have ha : Antitone a := antitone_nat_of_succ_le (fun k => by
    have h := stirling_step_lower k
    change 1/(12*((k:ℝ)+2)) - 1/(12*((k:ℝ)+3)) ≤ S k-S (k+1) at h
    dsimp [a]
    push_cast
    rw [show (k:ℝ)+1+2=(k:ℝ)+3 by ring]
    linarith)
  have hb : Monotone b := monotone_nat_of_le_succ (fun k => by
    have h := Stirling.log_stirlingSeq_sdiff_le (k+1)
    have he : 1/(12*((k:ℝ)+1)) - 1/(12*((k:ℝ)+2)) = 1/(12*((k:ℝ)+1)*((k:ℝ)+2)) := by
      field_simp
      ring
    dsimp [b]
    push_cast at h ⊢
    rw [show (k:ℝ)+1+1=(k:ℝ)+2 by ring] at h ⊢
    linarith [he])
  have hLa : Tendsto a atTop (𝓝 L) := by
    simpa [a, S, L] using tendsto_stirling_log.sub (stirling_inv_tendsto 2)
  have hLb : Tendsto b atTop (𝓝 L) := by
    simpa [b, S, L] using tendsto_stirling_log.sub (stirling_inv_tendsto 1)
  have ha' := ha.le_of_tendsto hLa m
  have hb' := hb.ge_of_tendsto hLb m
  dsimp [a,b,S,L] at ha' hb' ⊢
  push_cast
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
  exact ⟨by linarith, by linarith⟩

def factorialLogCore (n : ℕ) : ℝ := ((n:ℝ)+1/2)*Real.log n - n + (1/2)*Real.log (2*Real.pi)

/-- The first Stirling correction suffices for the order needed in the binomial score. -/
theorem log_factorial_second_order (n : ℕ) (hn : 1 ≤ n) :
    |Real.log n.factorial - factorialLogCore n - 1/(12*(n:ℝ))| ≤ 1/(12*(n:ℝ)^2) := by
  have hpos : 0 < (n:ℝ) := by positivity
  have h := stirling_log_correction n hn
  have he : Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) =
      Real.log n.factorial - factorialLogCore n := by
    rw [factorialLogCore, Stirling.log_stirlingSeq_formula, Real.log_div hpos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]
    ring
  rw [he] at h
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
  calc
    _ ≤ 1/(12*(n:ℝ)) - 1/(12*((n:ℝ)+1)) := by linarith [h.1]
    _ = 1/(12*(n:ℝ)*((n:ℝ)+1)) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by nlinarith)

end BoundedSumEntropy
