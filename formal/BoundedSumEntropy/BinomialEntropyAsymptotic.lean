import BoundedSumEntropy.BinomialScoreExpansion
import BoundedSumEntropy.EntropyBudget
import BoundedSumEntropy.EvenMoments

/-! # Fair-binomial entropy to second-order accuracy -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

private def binExpected (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ k, binMass n k.val * f k
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro k _
    ring

private theorem binExpected_const (n : ℕ) (c : ℝ) : binExpected n (fun _ => c) = c := by
  change ∑ k : Fin (n+1), binMass n k.val*c = c
  rw [← sum_mul, binMass_sum, one_mul]

private theorem binExpected_mul (n : ℕ) (c : ℝ) (f : Fin (n+1) → ℝ) :
    binExpected n (fun k => c*f k) = c*binExpected n f := map_smul (binExpected n) c f

private theorem binExpected_le (n : ℕ) {f g : Fin (n+1) → ℝ} (h : ∀ k, f k ≤ g k) :
    binExpected n f ≤ binExpected n g := by
  change (∑ k : Fin (n+1), binMass n k.val * f k) ≤ ∑ k : Fin (n+1), binMass n k.val * g k
  exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (binMass_nonneg n k.val))

private theorem abs_binExpected_le (n : ℕ) (f : Fin (n+1) → ℝ) :
    |binExpected n f| ≤ binExpected n (fun k => |f k|) := by
  change |∑ k : Fin (n+1), binMass n k.val * f k| ≤ ∑ k : Fin (n+1), binMass n k.val*|f k|
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, abs_of_nonneg (binMass_nonneg _ _)]

private theorem binExpected_moment (n d : ℕ) :
    binExpected n (fun k => (standardizedBinPoint n k.val)^d) =
      signMean (List.replicate n (1:ℝ)) (fun z => z^d)/(n:ℝ)^d := by
  change (∑ k : Fin (n+1), binMass n k.val*(standardizedBinPoint n k.val)^d) = _
  rw [signMean_unit, Fin.sum_univ_eq_sum_range (fun k => binMass n k*(standardizedBinPoint n k)^d)]
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  simp [standardizedBinPoint, div_pow, mul_div_assoc']

private theorem binExpected_square (n : ℕ) (hn : 1 ≤ n) :
    binExpected n (fun k => (standardizedBinPoint n k.val)^2) = 1/(n:ℝ) := by
  rw [binExpected_moment, unit_sign_square]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

private theorem binExpected_fourth (n : ℕ) (hn : 1 ≤ n) :
    binExpected n (fun k => (standardizedBinPoint n k.val)^4) = 3/(n:ℝ)^2-2/(n:ℝ)^3 := by
  rw [binExpected_moment, unit_sign_fourth]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

private theorem binExpected_sixth (n : ℕ) (hn : 1 ≤ n) :
    binExpected n (fun k => (standardizedBinPoint n k.val)^6) ≤ 15/(n:ℝ)^3 := by
  rw [binExpected_moment, unit_sign_sixth]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn'' : (n:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (15*(n:ℝ)^3)/(n:ℝ)^6 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp

private theorem binExpected_score_expansion (n : ℕ) (hn : 1 ≤ n) :
    binExpected n (fun k => fairBinomialScoreApprox n k.val) = gaussianEntropy n - 1/(6*(n:ℝ)^2) := by
  let t (k : Fin (n+1)) := standardizedBinPoint n k.val
  change binExpected n (fun k => ((1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) + (n:ℝ)/2*t k^2 +
     (n:ℝ)/12*t k^4 - t k^2/2 + 1/(4*(n:ℝ)))) = _
  simp_rw [show ∀ k, t k^2/2 = (1/2:ℝ)*t k^2 by intro k; ring]
  rw [show (fun k => ((1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) + (n:ℝ)/2*t k^2 +
      (n:ℝ)/12*t k^4 - (1/2:ℝ)*t k^2 + 1/(4*(n:ℝ)))) =
      (((fun _ => (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2)) + (fun k => (n:ℝ)/2*t k^2) +
        (fun k => (n:ℝ)/12*t k^4)) - (fun k => (1/2:ℝ)*t k^2)) + (fun _ => 1/(4*(n:ℝ))) from rfl]
  simp only [map_add, map_sub, binExpected_const, binExpected_mul, t, binExpected_square _ hn, binExpected_fourth _ hn]
  rw [gaussianEntropy_split n hn]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem binExpected_error_bound (n : ℕ) (hn : 1 ≤ n) :
    binExpected n (fun k => fairBinomialScoreError n k.val) ≤ 20/(n:ℝ)^2 := by
  let t (k : Fin (n+1)) := standardizedBinPoint n k.val
  have he : (fun k : Fin (n+1) => fairBinomialScoreError n k.val) =
      (fun k => (n:ℝ)*t k^6) + (fun k => t k^4) + (fun k => (n:ℝ)⁻¹*t k^2) + (fun _ => 1/(n:ℝ)^2) := by
    funext k
    unfold fairBinomialScoreError
    dsimp [t]
    ring
  rw [he, map_add, map_add, map_add, binExpected_const, binExpected_mul, binExpected_mul]
  simp only [t, binExpected_square _ hn, binExpected_fourth _ hn]
  have h := mul_le_mul_of_nonneg_left (binExpected_sixth n hn) (show 0 ≤ (n:ℝ) by positivity)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have he₁ : (n:ℝ)*(15/(n:ℝ)^3) = 15/(n:ℝ)^2 := by field_simp
  have he₂ : (n:ℝ)⁻¹*(1/(n:ℝ)) = 1/(n:ℝ)^2 := by field_simp
  rw [he₁] at h
  rw [he₂]
  have h4 : 3/(n:ℝ)^2-2/(n:ℝ)^3 ≤ 3/(n:ℝ)^2 := sub_le_self _ (by positivity)
  calc
    _ ≤ 15/(n:ℝ)^2+3/(n:ℝ)^2+1/(n:ℝ)^2+1/(n:ℝ)^2 :=
      add_le_add_left (add_le_add_left (add_le_add h h4) _) _
    _ = _ := by ring

/-- The order `n⁻¹` terms of the fair-binomial entropy cancel. -/
theorem fair_binomial_entropy_asymptotic (n : ℕ) (hn : 1 ≤ n) :
    |binEntropy n - gaussianEntropy n| ≤ 10241/(n:ℝ)^2 := by
  have hS : binEntropy n = binExpected n (fun k => -Real.log (binMass n k.val)) := by
    simp only [binEntropy, entropy, binExpected, LinearMap.coe_mk, AddHom.coe_mk, Real.negMulLog_def, neg_mul, mul_neg]
  have hA := binExpected_score_expansion n hn
  have hE := binExpected_error_bound n hn
  have h : |binEntropy n - binExpected n (fun k => fairBinomialScoreApprox n k.val)| ≤ 512*(20/(n:ℝ)^2) := by
    rw [hS, ← map_sub]
    refine (abs_binExpected_le n _).trans ?_
    have hpoint (k : Fin (n+1)) := fairBinomialScore_expansion n k.val hn (Nat.le_of_lt_succ k.isLt)
    apply (binExpected_le n hpoint).trans
    rw [binExpected_mul]
    exact mul_le_mul_of_nonneg_left hE (by norm_num)
  rw [hA] at h
  have hs : 1/(6*(n:ℝ)^2) ≤ 1/(n:ℝ)^2 := by
    rw [show 1/(6*(n:ℝ)^2)=(1/6:ℝ)*(1/(n:ℝ)^2) by ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  rw [show binEntropy n-gaussianEntropy n =
    (binEntropy n-(gaussianEntropy n-1/(6*(n:ℝ)^2))) + -(1/(6*(n:ℝ)^2)) by ring]
  refine (abs_add_le _ _).trans ?_
  have hpos : 0 ≤ 1/(6*(n:ℝ)^2) := by positivity
  rw [abs_neg, abs_of_nonneg hpos]
  calc
    _ ≤ 512*(20/(n:ℝ)^2)+1/(n:ℝ)^2 := add_le_add h hs
    _ = _ := by ring

end BoundedSumEntropy
