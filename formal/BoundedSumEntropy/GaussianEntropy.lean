import BoundedSumEntropy.Entropy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic.FunProp

/-! # The discrete Gaussian bound for Shannon entropy -/

noncomputable section

open Finset Filter Asymptotics Complex
open scoped BigOperators FourierTransform Real

namespace BoundedSumEntropy

private def latticeGaussian (a μ : ℝ) (k : ℤ) : ℝ := Real.exp (-Real.pi*a*((k:ℝ)-μ)^2)

private theorem latticeGaussian_summable {a : ℝ} (ha : 0 < a) (μ : ℝ) : Summable (latticeGaussian a μ) := by
  let z : ℂ := (-(a*μ):ℝ)*Complex.I
  let τ : ℂ := (a:ℂ)*Complex.I
  have hτ : 0 < τ.im := by simpa [τ] using ha
  have H := ((summable_jacobiTheta₂_term_iff z τ).mpr hτ).norm.mul_left (Real.exp (-Real.pi*a*μ^2))
  convert H using 1
  funext k
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  simp only [latticeGaussian, z, τ, Complex.mul_I_im, Complex.ofReal_re]
  congr 1
  ring

private theorem latticeGaussian_max_at_zero {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    ∑' k : ℤ, latticeGaussian a μ k ≤ (1 / Real.sqrt a) * ∑' k : ℤ, latticeGaussian (1/a) 0 k := by
  let f (x : ℝ) : ℂ := Real.exp (-Real.pi*a*x^2)
  have hc : Continuous f := by unfold f; fun_prop
  have hf (x : ℝ) : f x = Complex.exp (-((Real.pi*a:ℝ):ℂ)*(x:ℂ)^2) := by
    simp only [f, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    congr 1
    ring
  have hbd : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2:ℝ)) := by
    rw [show f = _ from funext hf]
    exact (isLittleO_exp_neg_mul_sq_cocompact (by simpa using mul_pos Real.pi_pos ha) (-2)).isBigO
  have hF (x : ℝ) : 𝓕 f x = ((1 / Real.sqrt a * Real.exp (-Real.pi/a*x^2):ℝ):ℂ) := by
    have hf' : f = fun x : ℝ => Complex.exp (-Real.pi*(a:ℂ)*(x:ℂ)^2) := by
      funext x
      rw [hf, Complex.ofReal_mul]
      congr 1
      ring
    rw [hf', fourier_gaussian_pi (b := (a:ℂ)) (by simpa using ha)]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow ha.le, Complex.ofReal_exp]
    push_cast
    rfl
  have hFnorm (k : ℤ) : ‖𝓕 f (k:ℝ)‖ = (1/Real.sqrt a)*latticeGaussian (1/a) 0 k := by
    rw [hF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), latticeGaussian, sub_zero]
    congr 2
    ring
  have hS : Summable fun k : ℤ => ‖𝓕 f (k:ℝ)‖ := by
    simp_rw [hFnorm]
    exact (latticeGaussian_summable (by positivity : 0 < 1/a) 0).mul_left _
  have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hbd hS.of_norm (-μ)
  have hPoisson' : ((∑' k : ℤ, latticeGaussian a μ k : ℝ) : ℂ) =
      ∑' k : ℤ, 𝓕 f (k:ℝ) * fourier k ((-μ:ℝ) : UnitAddCircle) := by
    rw [Complex.ofReal_tsum, ← hPoisson]
    apply tsum_congr
    intro k
    simp only [latticeGaussian, f]
    congr 2
    ring
  have hTerm (k : ℤ) : ‖𝓕 f (k:ℝ) * fourier k ((-μ:ℝ) : UnitAddCircle)‖ = ‖𝓕 f (k:ℝ)‖ := by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  calc
    _ = ‖((∑' k : ℤ, latticeGaussian a μ k : ℝ) : ℂ)‖ := by
      have h : 0 ≤ ∑' k : ℤ, latticeGaussian a μ k := tsum_nonneg fun _ => Real.exp_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
    _ = ‖∑' k : ℤ, 𝓕 f (k:ℝ) * fourier k ((-μ:ℝ) : UnitAddCircle)‖ := by rw [hPoisson']
    _ ≤ ∑' k : ℤ, ‖𝓕 f (k:ℝ) * fourier k ((-μ:ℝ) : UnitAddCircle)‖ :=
      norm_tsum_le_tsum_norm (by simpa only [hTerm] using hS)
    _ = _ := by simp_rw [hTerm, hFnorm, tsum_mul_left]

private theorem latticeGaussian_zero_bound {x : ℝ} (hx : 0 < x) :
    ∑' k : ℤ, latticeGaussian x 0 k ≤ 1 + 2 / (1-Real.exp (-Real.pi*x)) * Real.exp (-Real.pi*x) := by
  let τ : ℂ := (x:ℂ)*Complex.I
  have hτ : τ.im = x := by simp [τ]
  have he : ((∑' k : ℤ, latticeGaussian x 0 k : ℝ) : ℂ) = jacobiTheta τ := by
    rw [Complex.ofReal_tsum, jacobiTheta]
    apply tsum_congr
    intro k
    simp only [latticeGaussian, sub_zero, Complex.ofReal_exp]
    congr 1
    push_cast
    unfold τ
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hbound := norm_jacobiTheta_sub_one_le (hτ.symm ▸ hx : 0 < τ.im)
  rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hτ] at hbound
  linarith [le_abs_self ((∑' k : ℤ, latticeGaussian x 0 k)-1)]

private theorem latticeDecay_le {n : ℕ} (hn : 1 ≤ n) :
    2 / (1 - Real.exp (-(Real.pi^2*(n:ℝ)/2))) * Real.exp (-(Real.pi^2*(n:ℝ)/2)) ≤ 8/(n:ℝ)^2 := by
  let x := Real.pi^2*(n:ℝ)/2
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := by
    have hp : 2 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (n:ℝ) by positivity)]
  have hx : 1 ≤ x := hnr.trans hnx
  have hsmall : Real.exp (-x) ≤ 1/2 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)]
    linarith [Real.add_one_le_exp x]
  have hsmall' : Real.exp (-x) ≤ 2/(n:ℝ)^2 := by
    rw [Real.exp_neg]
    have hq : (n:ℝ)^2/2 ≤ Real.exp x := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith),
        mul_nonneg (sub_nonneg.mpr hnx) (show 0 ≤ x+(n:ℝ) by linarith)]
    have hr : 0 < (n:ℝ)^2/2 := by positivity
    simpa only [inv_div] using (inv_le_inv₀ (Real.exp_pos _) hr).mpr hq
  change 2/(1-Real.exp (-x))*Real.exp (-x) ≤ 8/(n:ℝ)^2
  have hc : 2/(1-Real.exp (-x)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ 4*Real.exp (-x) := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ ≤ 4*(2/(n:ℝ)^2) := mul_le_mul_of_nonneg_left hsmall' (by norm_num)
    _ = _ := by ring

/-- The uniform logarithmic normalizer bound for the finite lifted lattice Gibbs law. -/
theorem gaussian_partition_le (n m : ℕ) (hn : 1 ≤ n) (μ : ℝ) :
    Real.log (partition (fun k : Fin (m+1) => -(2/(n:ℝ))*((k.val:ℝ)-μ)^2)) ≤
      (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) + 8/(n:ℝ)^2 := by
  let a := 2/(Real.pi*(n:ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  let Z := partition (fun k : Fin (m+1) => -(2/(n:ℝ))*((k.val:ℝ)-μ)^2)
  have hterm (k : ℕ) : Real.exp (-(2/(n:ℝ))*((k:ℝ)-μ)^2) = latticeGaussian a μ (k:ℤ) := by
    rw [latticeGaussian, Int.cast_natCast]
    congr 1
    dsimp [a]
    field_simp
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have hfin : Z ≤ ∑' k : ℤ, latticeGaussian a μ k := by
    unfold Z partition
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-(2/(n:ℝ))*((k:ℝ)-μ)^2))]
    simp_rw [hterm]
    have h := (latticeGaussian_summable ha μ).sum_le_tsum ((range (m+1)).map emb)
      (fun k _ => Real.exp_nonneg (-Real.pi*a*((k:ℝ)-μ)^2))
    simpa [emb, latticeGaussian] using h
  have hscale : 1/Real.sqrt a = Real.sqrt (Real.pi*(n:ℝ)/2) := by
    rw [one_div, ← Real.sqrt_inv]
    congr 1
    simp [a]
  have harg : Real.pi*(1/a) = Real.pi^2*(n:ℝ)/2 := by dsimp [a]; field_simp
  have hZ : Z ≤ Real.sqrt (Real.pi*(n:ℝ)/2) * (1+8/(n:ℝ)^2) := by
    apply hfin.trans ((latticeGaussian_max_at_zero ha μ).trans ?_)
    rw [hscale]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply (latticeGaussian_zero_bound (one_div_pos.mpr ha)).trans
    simp only [neg_mul, harg]
    exact add_le_add_right (latticeDecay_le hn) 1
  have hpos : 0 < Z := partition_pos _
  have hb : 0 < 1+8/(n:ℝ)^2 := by positivity
  have hr : 0 < Real.pi*(n:ℝ)/2 := by positivity
  calc
    _ ≤ Real.log (Real.sqrt (Real.pi*(n:ℝ)/2) * (1+8/(n:ℝ)^2)) := Real.log_le_log hpos hZ
    _ ≤ _ := by
      rw [Real.log_mul (Real.sqrt_pos_of_pos hr).ne' hb.ne', Real.log_sqrt hr.le]
      linarith [Real.log_le_sub_one_of_pos hb]

/-- Entropy of a law on the integer quotient in terms of any prescribed center.
The support cap appears only in the finite Gibbs law and never in the error term. -/
theorem entropy_integer_quadratic_bound (n m : ℕ) (hn : 1 ≤ n) (p : Fin (m+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (μ : ℝ) :
    entropy p ≤ (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) +
      2/(n:ℝ) * (∑ k, p k * ((k.val:ℝ)-μ)^2) + 8/(n:ℝ)^2 := by
  have h := (entropy_score_le p (fun k => -(2/(n:ℝ))*((k.val:ℝ)-μ)^2) hp ht).trans
    (gaussian_partition_le n m hn μ)
  have he : (∑ k : Fin (m+1), p k * (-(2/(n:ℝ))*((k.val:ℝ)-μ)^2)) =
      -(2/(n:ℝ)) * (∑ k : Fin (m+1), p k*((k.val:ℝ)-μ)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [he] at h
  linarith

end BoundedSumEntropy
