import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict decrease of collision probability under independent reflection averaging

Convolution of finite integer laws is multiplication of their probability polynomials.
The statements below even allow signed real coefficients.
-/

noncomputable section

open Polynomial Finset
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def energy (N : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ range (N+1), p.coeff k ^ 2

theorem energy_nonneg (N : ℕ) (p : ℝ[X]) : 0 ≤ energy N p :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_eq_zero_iff {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    energy N p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have all_zero := (sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ range (N+1)) => sq_nonneg (p.coeff k))).mp h
    ext k
    by_cases hk : k ≤ N
    · have := all_zero k (mem_range.mpr (by omega))
      simpa using this
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega : N < k))]
  · rintro rfl
    simp [energy]

theorem energy_as_coeff (N : ℕ) (p : ℝ[X]) :
    energy N p = (p * p.reflect N).coeff N := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * (p.reflect N).coeff j) N]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ N := by simpa using hk
  simp [coeff_reflect, revAt_le (Nat.sub_le N k), Nat.sub_sub_self hk', pow_two]

theorem energy_mul_reflect {N M : ℕ} (p R : ℝ[X])
    (hp : p.natDegree ≤ N) (hR : R.natDegree ≤ M) :
    energy (N+M) (p * R) = energy (N+M) (p.reflect N * R) := by
  have href : (p.reflect N).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  rw [energy_as_coeff, energy_as_coeff, reflect_mul p R hp hR,
      reflect_mul _ R href hR, reflect_reflect]
  apply congrArg (fun f : ℝ[X] => f.coeff (N+M))
  ac_rfl

theorem energy_midpoint (N : ℕ) (p q : ℝ[X]) :
    energy N (C (1/2 : ℝ) * (p+q)) + energy N (C (1/2 : ℝ) * (p-q)) =
      (energy N p + energy N q) / 2 := by
  unfold energy
  rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  simp only [coeff_C_mul, coeff_add, coeff_sub]
  ring

def reflectMean (N : ℕ) (p : ℝ[X]) := C (1/2 : ℝ) * (p + p.reflect N)

theorem reflection_energy_identity {N M : ℕ} (p R : ℝ[X])
    (hp : p.natDegree ≤ N) (hR : R.natDegree ≤ M) :
    energy (N+M) (reflectMean N p * R) +
      energy (N+M) (C (1/2 : ℝ) * ((p - p.reflect N)*R)) =
    energy (N+M) (p*R) := by
  have h := energy_midpoint (N+M) (p*R) (p.reflect N * R)
  rw [← energy_mul_reflect p R hp hR] at h
  simpa [reflectMean, add_mul, sub_mul, mul_assoc] using h

theorem reflection_energy_le {N M : ℕ} (p R : ℝ[X])
    (hp : p.natDegree ≤ N) (hR : R.natDegree ≤ M) :
    energy (N+M) (reflectMean N p * R) ≤ energy (N+M) (p*R) := by
  linarith [reflection_energy_identity p R hp hR,
    energy_nonneg (N+M) (C (1/2 : ℝ) * ((p-p.reflect N)*R))]

theorem reflection_energy_eq_iff {N M : ℕ} (p R : ℝ[X])
    (hp : p.natDegree ≤ N) (hR : R.natDegree ≤ M) (hR0 : R ≠ 0) :
    energy (N+M) (reflectMean N p * R) = energy (N+M) (p*R) ↔ p = p.reflect N := by
  let D := C (1/2 : ℝ) * ((p - p.reflect N)*R)
  have href : (p.reflect N).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  have hdeg : (p-p.reflect N).natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le hp href)
  have hD : D.natDegree ≤ N+M := by
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hdeg hR)
  have hid := reflection_energy_identity p R hp hR
  change energy (N+M) (reflectMean N p * R) + energy (N+M) D = _ at hid
  constructor
  · intro h
    have hz : energy (N+M) D = 0 := by linarith
    have hz' := (energy_eq_zero_iff hD).mp hz
    have hconst : C (1/2 : ℝ) ≠ 0 := by simp
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hconst)).resolve_right hR0)
  · intro h
    have hz : D = 0 := by simp [D, sub_eq_zero.mpr h]
    have he := (energy_eq_zero_iff hD).mpr hz
    linarith

end BoundedSumEntropy
