import BoundedSumEntropy.ResidueFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp

/-! # Characteristic functions of normalized integer sums -/

noncomputable section

open Finset Polynomial Complex
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

def scaledChar (r : ℕ) (p : ℝ[X]) (z : ℂ) : ℂ :=
  p.eval₂ Complex.ofRealHom (Complex.exp (Complex.I*z/(r:ℂ)))

theorem scaledChar_support (r : ℕ) (p : ℝ[X]) (z : ℂ) :
    scaledChar r p z = ∑ k ∈ p.support, (p.coeff k:ℂ)*Complex.exp (Complex.I*((k:ℂ)/r)*z) := by
  rw [scaledChar, eval₂_eq_sum, Polynomial.sum_def]
  apply sum_congr rfl
  intro k _
  rw [← Complex.exp_nat_mul]
  change (p.coeff k:ℂ)*Complex.exp ((k:ℂ)*(Complex.I*z/(r:ℂ))) = _
  congr 2
  ring

theorem scaledChar_range {r d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (z : ℂ) :
    scaledChar r p z = ∑ k ∈ range (d+1), (p.coeff k:ℂ)*Complex.exp (Complex.I*((k:ℂ)/r)*z) := by
  rw [scaledChar_support]
  apply sum_subset
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hp))
  · intro k _ hk
    have hz : p.coeff k=0 := notMem_support_iff.mp hk
    simp [hz]

theorem scaledChar_mul (r : ℕ) (p q : ℝ[X]) (z : ℂ) :
    scaledChar r (p*q) z = scaledChar r p z*scaledChar r q z := by simp [scaledChar, eval₂_mul]

theorem scaledChar_prod {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) (z : ℂ) :
    scaledChar r (∏ i, p i) z = ∏ i, scaledChar r (p i) z :=
  map_prod (Polynomial.eval₂RingHom Complex.ofRealHom (Complex.exp (Complex.I*z/(r:ℂ)))) p univ

theorem scaledChar_differentiable (r : ℕ) (p : ℝ[X]) : Differentiable ℂ (scaledChar r p) := by
  simp_rw [show scaledChar r p = _ from funext (scaledChar_support r p)]
  fun_prop

theorem scaledChar_at_residue {r : ℕ} [NeZero r] (p : ℝ[X]) (k : ZMod r) :
    scaledChar r p ((2*Real.pi*(k.val:ℝ)):ℂ) = residueChar k p := by
  rw [scaledChar, residueChar, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 2
  push_cast
  ring

theorem scaledChar_neg_real (r : ℕ) (p : ℝ[X]) (x : ℝ) :
    scaledChar r p (-(x:ℂ)) = conj (scaledChar r p x) := by
  simp only [scaledChar_support, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_div₀, Complex.conj_natCast]
  apply sum_congr rfl
  intro k _
  congr 2
  ring

theorem scaledChar_reflect {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : p.natDegree ≤ r) (z : ℂ) :
    scaledChar r (p.reflect r) z = Complex.exp (Complex.I*z)*scaledChar r p (-z) := by
  let t := Complex.exp (-(Complex.I*z)/(r:ℂ))
  let : Invertible t := invertibleOfNonzero (Complex.exp_ne_zero _)
  have h := eval₂_reflect_mul_pow Complex.ofRealHom t r p hp
  have hinv : ⅟t = Complex.exp (Complex.I*z/(r:ℂ)) := by
    rw [invOf_eq_inv]
    dsimp only [t]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hpow : t^r = Complex.exp (-(Complex.I*z)) := by
    dsimp only [t]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [hinv, hpow] at h
  have h₁ : Complex.exp (-(Complex.I*z)/(r:ℂ)) = Complex.exp (Complex.I*(-z)/(r:ℂ)) := by congr 1; ring
  dsimp only [t] at h
  rw [h₁] at h
  change scaledChar r (p.reflect r) z * Complex.exp (-(Complex.I*z)) = scaledChar r p (-z) at h
  rw [Complex.exp_neg] at h
  have h' := (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero (Complex.I*z))).mp h
  exact h'.trans (mul_comm _ _)

theorem norm_scaledChar_reflectMean_le {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : p.natDegree ≤ r) (x : ℝ) :
    ‖scaledChar r (reflectMean r p) x‖ ≤ ‖scaledChar r p x‖ := by
  have h : scaledChar r (reflectMean r p) x = (1/2:ℂ)*(scaledChar r p x + scaledChar r (p.reflect r) x) := by
    simp [scaledChar, reflectMean, eval₂_mul, eval₂_add]
  rw [h, scaledChar_reflect hr hp, scaledChar_neg_real, norm_mul, norm_div, norm_one, Complex.norm_two]
  have hexp : ‖Complex.exp (Complex.I*(x:ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hb := norm_add_le (scaledChar r p x) (Complex.exp (Complex.I*(x:ℂ))*conj (scaledChar r p x))
  rw [norm_mul, hexp, one_mul, Complex.norm_conj] at hb
  linarith

end BoundedSumEntropy
