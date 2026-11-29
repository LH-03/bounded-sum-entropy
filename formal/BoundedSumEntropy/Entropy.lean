import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Shannon entropy and the exact optimum for residue weights

Real probability weights may vanish. Entropy uses natural logarithms.
-/

noncomputable section

open scoped BigOperators

namespace BoundedSumEntropy

variable {ι : Type*} [Fintype ι]

/-- Natural-log Shannon entropy, with value zero for a zero weight. -/
def entropy (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- Normalizer for the Gibbs weights attached to the row entropies. -/
def partition (h : ι → ℝ) : ℝ := ∑ i, Real.exp (h i)

def gibbs (h : ι → ℝ) (i : ι) : ℝ := Real.exp (h i) / partition h

theorem partition_pos [Nonempty ι] (h : ι → ℝ) : 0 < partition h :=
  Finset.sum_pos (fun i _ => Real.exp_pos (h i)) Finset.univ_nonempty

theorem gibbs_pos [Nonempty ι] (h : ι → ℝ) (i : ι) : 0 < gibbs h i :=
  div_pos (Real.exp_pos _) (partition_pos h)

theorem sum_gibbs [Nonempty ι] (h : ι → ℝ) : ∑ i, gibbs h i = 1 := by
  simp only [gibbs, ← Finset.sum_div]
  exact div_self (partition_pos h).ne'

theorem log_gibbs [Nonempty ι] (h : ι → ℝ) (i : ι) :
    Real.log (gibbs h i) = h i - Real.log (partition h) := by
  rw [gibbs, Real.log_div (Real.exp_pos _).ne' (partition_pos h).ne', Real.log_exp]

private theorem scale_negMulLog (x : ℝ) {y : ℝ} (hy : 0 < y) :
    y * Real.negMulLog (x / y) = Real.negMulLog x + x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [Real.negMulLog_def, Real.log_div hx hy.ne']
    field_simp
    ring

theorem tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x + x * Real.log y ≤ y - x := by
  rw [← scale_negMulLog x hy]
  have bound := mul_le_mul_of_nonneg_left
    (Real.negMulLog_le_one_sub_self (div_nonneg hx hy.le)) hy.le
  convert bound using 1
  field_simp

theorem tangent_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    Real.negMulLog x + x * Real.log y < y - x := by
  rw [← scale_negMulLog x hy]
  have hdiv : x / y ≠ 1 := fun he => hne (by simpa using (div_eq_iff hy.ne').mp he)
  have bound := mul_lt_mul_of_pos_left
    (Real.negMulLog_lt_one_sub_self (div_nonneg hx hy.le) hdiv) hy
  convert bound using 1
  field_simp

private theorem score_identity [Nonempty ι] (p h : ι → ℝ) (hp : ∑ i, p i = 1) :
    (∑ i, (Real.negMulLog (p i) + p i * Real.log (gibbs h i))) =
      entropy p + (∑ i, p i * h i) - Real.log (partition h) := by
  simp_rw [log_gibbs, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, entropy]
  ring

theorem entropy_score_le [Nonempty ι] (p h : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    entropy p + (∑ i, p i * h i) ≤ Real.log (partition h) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tangent_le (hn i) (gibbs_pos h i))
  rw [score_identity p h hp, Finset.sum_sub_distrib, sum_gibbs, hp] at hsum
  linarith

theorem entropy_score_eq_iff [Nonempty ι] (p h : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    entropy p + (∑ i, p i * h i) = Real.log (partition h) ↔ p = gibbs h := by
  constructor
  · intro heq
    funext i
    by_contra hne
    have strict := Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ => tangent_le (hn j) (gibbs_pos h j))
      ⟨i, Finset.mem_univ i, tangent_lt (hn i) (gibbs_pos h i) hne⟩
    rw [score_identity p h hp, Finset.sum_sub_distrib, sum_gibbs, hp, heq] at strict
    linarith
  · rintro rfl
    have hid := score_identity (gibbs h) h (sum_gibbs h)
    have hz (i : ι) : Real.negMulLog (gibbs h i) + gibbs h i * Real.log (gibbs h i) = 0 := by
      rw [Real.negMulLog_def]
      ring
    simp_rw [hz] at hid
    simp only [Finset.sum_const_zero] at hid
    linarith

end BoundedSumEntropy
