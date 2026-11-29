import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy estimates for the quadratic coefficient of an even comparison -/

noncomputable section

open Finset Metric Complex Filter
open scoped NNReal ENNReal BigOperators Topology

namespace BoundedSumEntropy

private def complexTaylorCoeff (F : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n F 0/(n.factorial:ℂ)

private theorem complexTaylor_hasSum {F : ℂ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hF : DiffContOnCl ℂ F (ball 0 (R:ℝ))) (z : ℂ) (hz : ‖z‖₊ < R) :
    HasSum (fun n => complexTaylorCoeff F n*z^n) (F z) := by
  have hp := hF.hasFPowerSeriesOnBall (R := R) hR
  have hCoeff : cauchyPowerSeries F 0 (R:ℝ) = FormalMultilinearSeries.ofScalars ℂ (complexTaylorCoeff F) :=
    hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hmem : z ∈ eball (0:ℂ) (R:ℝ≥0∞) := mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr hz)
  have h := hp.hasSum hmem
  rw [hCoeff, zero_add] at h
  convert h using 1
  funext n
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    prod_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact mul_comm _ _

private theorem complexTaylor_bound {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : DiffContOnCl ℂ F (ball 0 R)) (hbound : ∀ z ∈ sphere 0 R, ‖F z‖ ≤ M) (n : ℕ) :
    ‖complexTaylorCoeff F n‖ ≤ M/R^n := by
  rw [complexTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hF hbound
  rw [mul_div_assoc, mul_comm (n.factorial:ℝ)] at h
  exact h

theorem even_analytic_quartic_error {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hF : DiffContOnCl ℂ F (ball 0 R)) (hbound : ∀ z ∈ sphere 0 R, ‖F z‖ ≤ M)
    (heven : ∀ z, F (-z) = F z) (z : ℂ) (hz : ‖z‖ ≤ R/2) :
    ‖F z-(F 0+(iteratedDeriv 2 F 0/2)*z^2)‖ ≤ 2*M*(‖z‖/R)^4 := by
  let Rp : ℝ≥0 := ⟨R,hR.le⟩
  let a := complexTaylorCoeff F
  have series (w : ℂ) (hw : ‖w‖ < R) : HasSum (fun n => a n*w^n) (F w) :=
    complexTaylor_hasSum (R := Rp) (show 0 < Rp from hR) hF w (show ‖w‖₊ < Rp from hw)
  have hC (n : ℕ) : ‖a n‖ ≤ M/R^n := complexTaylor_bound hR hF hbound n
  let t := ‖z‖/R
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hR.le
  have ht : t ≤ 1/2 := by
    apply (div_le_iff₀ hR).mpr
    simpa [div_eq_mul_inv,mul_comm] using hz
  have htz : ‖z‖ < R := by linarith
  let g (n : ℕ) := (a n*z^n+a n*(-z)^n)/2
  have hsum : HasSum g (F z) := by
    have h := ((series z htz).add (series (-z) (by simpa using htz))).div_const (2:ℂ)
    rw [heven, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at h
    exact h
  have hfirst : (∑ n ∈ range 4, g n) = F 0+(iteratedDeriv 2 F 0/2)*z^2 := by
    norm_num [sum_range_succ, g, a, complexTaylorCoeff, Nat.factorial, iteratedDeriv_zero]
    ring
  have hterm (n : ℕ) : ‖g n‖ ≤ M*t^n := by
    have hx : ‖a n*z^n‖ ≤ M*t^n := by
      rw [norm_mul, norm_pow]
      calc
        _ ≤ (M/R^n)*‖z‖^n := mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = _ := by unfold t; rw [div_pow]; ring
    have hy : ‖a n*(-z)^n‖ ≤ M*t^n := by
      rw [norm_mul, norm_pow, norm_neg, ← norm_pow, ← norm_mul]
      exact hx
    unfold g
    rw [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have hgeometric : Summable (fun n : ℕ => M*t^4*t^n) :=
    (summable_geometric_of_lt_one ht0 (by linarith)).mul_left _
  have htail (n : ℕ) : ‖g (n+4)‖ ≤ M*t^4*t^n := by
    simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hterm (n+4)
  have hnorm : Summable fun n : ℕ => ‖g (n+4)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hgeometric
  have htailbound : ‖∑' n : ℕ, g (n+4)‖ ≤ 2*M*t^4 := by
    calc
      _ ≤ ∑' n : ℕ, ‖g (n+4)‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n : ℕ, M*t^4*t^n := hnorm.tsum_le_tsum htail hgeometric
      _ = M*t^4*(1-t)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 (by linarith)]
      _ ≤ _ := by
        have hi : (1-t)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        have h := mul_le_mul_of_nonneg_left hi (mul_nonneg hM (by positivity : 0 ≤ t^4))
        exact h.trans_eq (by ring)
  have hsplit := hsum.summable.sum_add_tsum_nat_add 4
  rw [hsum.tsum_eq, hfirst] at hsplit
  have hout : F z-(F 0+(iteratedDeriv 2 F 0/2)*z^2) = ∑' n : ℕ, g (n+4) := by
    rw [← hsplit]
    ring
  rw [hout]
  exact htailbound

private theorem even_analytic_quadratic_lower_pos {F : ℂ → ℂ} {R M δ : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hF : DiffContOnCl ℂ F (ball 0 R)) (hbound : ∀ z ∈ sphere 0 R, ‖F z‖ ≤ M)
    (heven : ∀ z, F (-z)=F z) (hreal : ∀ x : ℝ, 0 ≤ (F (x:ℂ)).re)
    (hzero : (F 0).re ≤ M*δ^2) : -5*M*δ/R^2 ≤ (iteratedDeriv 2 F 0/2).re := by
  let s := Real.sqrt δ
  let x := R*s/2
  let a := iteratedDeriv 2 F 0/2
  have hs : 0 < s := Real.sqrt_pos_of_pos hδ
  have hs₁ : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hδ₁⟩
  have hx : 0 < x := div_pos (mul_pos hR hs) (by norm_num)
  have hx₁ : x ≤ R/2 := by
    dsimp [x]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hR.le hs₁) (by norm_num)
  have hx₂ : x^2 = R^2*δ/4 := by
    dsimp [x, s]
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le]
    norm_num
  have hx₄ : 2*M*(x/R)^4 = M*δ^2/8 := by
    have H : (x/R)^2 = δ/4 := by rw [div_pow, hx₂]; field_simp
    rw [show (x/R)^4=((x/R)^2)^2 by ring, H]
    ring
  have hn : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hrem := even_analytic_quartic_error hR hM hF hbound heven (x:ℂ) (by rwa [hn])
  rw [hn, hx₄] at hrem
  have hre : |(F (x:ℂ)).re - ((F 0).re+a.re*x^2)| ≤ M*δ^2/8 := by
    change ‖F (x:ℂ)-(F 0+a*(x:ℂ)^2)‖ ≤ M*δ^2/8 at hrem
    calc
      _ = |(F (x:ℂ)-(F 0+a*(x:ℂ)^2)).re| := by
        rw [← Complex.ofReal_pow]
        simp only [sub_re, add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      _ ≤ ‖F (x:ℂ)-(F 0+a*(x:ℂ)^2)‖ := abs_re_le_norm _
      _ ≤ _ := hrem
  have hb := (abs_le.mp hre).2
  rw [hx₂] at hb
  have hMδ : 0 ≤ M*δ^2 := mul_nonneg hM (sq_nonneg _)
  have h := hreal x
  have hco : -5*M*δ^2 ≤ a.re*(R^2*δ) := by linarith [hzero, hb, hMδ, h]
  change -5*M*δ/R^2 ≤ a.re
  apply (div_le_iff₀ (by positivity : 0 < R^2)).mpr
  apply le_of_mul_le_mul_right _ hδ
  linear_combination hco

/-- A nonnegative even analytic comparison with zero-frequency defect at most
`M * δ²` has quadratic coefficient bounded below on the scale `M * δ / R²`. -/
theorem even_analytic_quadratic_lower {F : ℂ → ℂ} {R M δ : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hF : DiffContOnCl ℂ F (ball 0 R)) (hbound : ∀ z ∈ sphere 0 R, ‖F z‖ ≤ M)
    (heven : ∀ z, F (-z)=F z) (hreal : ∀ x : ℝ, 0 ≤ (F (x:ℂ)).re)
    (hzero : (F 0).re ≤ M*δ^2) : -5*M*δ/R^2 ≤ (iteratedDeriv 2 F 0/2).re := by
  by_cases he : δ=0
  · subst δ
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hzero
    rw [mul_zero, zero_div]
    have hlim : Tendsto (fun n : ℕ => (-5*M/R^2)/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat _)
    apply le_of_tendsto' hlim
    intro n
    let ε := 1/((n+1:ℕ):ℝ)
    have he₀ : 0 < ε := by dsimp [ε]; positivity
    have he₁ : ε ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ n+1 by omega))
    have h0 : (F 0).re ≤ M*ε^2 := hzero.trans (mul_nonneg hM (sq_nonneg _))
    have h := even_analytic_quadratic_lower_pos hR hM he₀ he₁ hF hbound heven hreal h0
    change (-5*M/R^2)/((n+1:ℕ):ℝ) ≤ _
    exact (show (-5*M/R^2)/((n+1:ℕ):ℝ) = -5*M*ε/R^2 by dsimp [ε]; ring).le.trans h
  · exact even_analytic_quadratic_lower_pos hR hM (lt_of_le_of_ne hδ (Ne.symm he)) hδ₁ hF hbound heven hreal hzero

end BoundedSumEntropy
