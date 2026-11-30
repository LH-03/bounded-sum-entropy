import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-!
# Periodic Fourier smoothing tools for Lemma 6.2

Provides the 4-fold uniform smoothing operator `smoothAvg η`, the exact
Fourier series of `sawtoothSq`, `sawtoothSmooth η`, and `periodicTriangle t`,
along with their `ℓ²` and high-frequency tail bounds.
-/

noncomputable section

open Finset Filter MeasureTheory Complex
open scoped BigOperators Real

namespace BoundedSumEntropy

/-- Centered sawtooth `h(y) = {y} - 1/2`. -/
def sawtooth (y : ℝ) : ℝ := Int.fract y - 1 / 2

/-- Squared sawtooth `h(y)^2 = ({y} - 1/2)^2`, which is continuous and 1-periodic. -/
def sawtoothSq (y : ℝ) : ℝ := sawtooth y ^ 2

/-- Distance from `y` to the nearest integer. -/
def distToInt (y : ℝ) : ℝ := min (Int.fract y) (1 - Int.fract y)

/-- Periodic triangle kernel `(1 - dist(y, ℤ) / (2 t))_+`. -/
def periodicTriangle (t y : ℝ) : ℝ := max 0 (1 - distToInt y / (2 * t))

/-- 1D uniform average on `[-1, 1]`. -/
def unifAvg (f : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, f u

/-- Complex-valued 1D uniform average on `[-1, 1]`. -/
def unifAvgC (f : ℝ → ℂ) : ℂ := (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, f u

/-- 4-fold uniform average supported on `[-η, η]`. -/
def smoothAvg (η : ℝ) (f : ℝ → ℝ) : ℝ :=
  unifAvg (fun u₁ => unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ =>
    f (η / 4 * (u₁ + u₂ + u₃ + u₄))))))

/-- Complex-valued 4-fold uniform average supported on `[-η, η]`. -/
def smoothAvgC (η : ℝ) (f : ℝ → ℂ) : ℂ :=
  unifAvgC (fun u₁ => unifAvgC (fun u₂ => unifAvgC (fun u₃ => unifAvgC (fun u₄ =>
    f (η / 4 * (u₁ + u₂ + u₃ + u₄))))))

/-- Smoothed sawtooth `h_η(y) = E[h(y + Z)]`. -/
def sawtoothSmooth (η y : ℝ) : ℝ := smoothAvg η (fun z => sawtooth (y + z))

/-- Real sinc function `sin(x)/x` with `sinc(0) = 1`. -/
def realSinc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x

theorem realSinc_abs_le_one (x : ℝ) : |realSinc x| ≤ 1 := by
  unfold realSinc
  split_ifs with hx
  · norm_num
  · rw [abs_div]
    exact (div_le_one (abs_pos.mpr hx)).mpr (Real.abs_sin_le_abs)

theorem realSinc_abs_le_inv {x : ℝ} (hx : x ≠ 0) : |realSinc x| ≤ 1 / |x| := by
  unfold realSinc
  rw [ite_eq_right hx, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)

theorem sawtooth_abs_le (y : ℝ) : |sawtooth y| ≤ 1 / 2 := by
  unfold sawtooth
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have h1 : Int.fract y < 1 := Int.fract_lt_one y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sawtoothSq_le (y : ℝ) : sawtoothSq y ≤ 1 / 4 := by
  unfold sawtoothSq
  have h := sawtooth_abs_le y
  nlinarith [sq_abs (sawtooth y), abs_nonneg (sawtooth y)]

theorem sawtooth_periodic (y : ℝ) (n : ℤ) : sawtooth (y + n) = sawtooth y := by
  simp [sawtooth, Int.fract_add_intCast]

theorem sawtoothSq_periodic (y : ℝ) (n : ℤ) : sawtoothSq (y + n) = sawtoothSq y := by
  simp [sawtoothSq, sawtooth_periodic]

theorem distToInt_nonneg (y : ℝ) : 0 ≤ distToInt y := by
  unfold distToInt
  exact le_min (Int.fract_nonneg y) (by linarith [Int.fract_lt_one y])

theorem distToInt_le_abs (y : ℝ) : distToInt y ≤ |y| := by
  unfold distToInt
  by_cases hy : 0 ≤ y
  · by_cases hy1 : y < 1
    · rw [Int.fract_eq_self.mpr ⟨hy, hy1⟩, abs_of_nonneg hy]
      exact min_le_left _ _
    · push Not at hy1
      exact (min_le_left _ _).trans ((Int.fract_lt_one y).le.trans (hy1.trans (le_abs_self y)))
  · push Not at hy
    by_cases hy1 : -1 ≤ y
    · have hfl : ⌊y⌋ = -1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hy1, by norm_num; linarith⟩
      have hfr : Int.fract y = y + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
      rw [hfr, abs_of_neg hy]
      exact (min_le_right _ _).trans_eq (by ring)
    · push Not at hy1
      have habs : 1 ≤ |y| := by rw [abs_of_neg hy]; linarith
      exact (min_le_left _ _).trans ((Int.fract_lt_one y).le.trans habs)

theorem distToInt_periodic (y : ℝ) (n : ℤ) : distToInt (y + n) = distToInt y := by
  simp [distToInt, Int.fract_add_intCast]

theorem distToInt_eq_abs_on_Icc {x : ℝ} (hx1 : -1 / 2 ≤ x) (hx2 : x ≤ 1 / 2) :
    distToInt x = |x| := by
  unfold distToInt
  by_cases h0 : 0 ≤ x
  · have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
    rw [hfr, abs_of_nonneg h0, min_eq_left (by linarith)]
  · push Not at h0
    have hfl : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract x = x + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
    rw [hfr, abs_of_neg h0, min_eq_right (by linarith)]
    ring

/-! ### Exact 1D exponential integral and `unifAvgC` -/

theorem unifAvgC_exp (α : ℝ) :
    unifAvgC (fun u => Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))) = (realSinc α : ℂ) := by
  unfold unifAvgC realSinc
  by_cases hα : α = 0
  · subst hα
    simp; norm_num
  · rw [ite_eq_right hα]
    have hαC : (Complex.I * (α : ℂ)) ≠ 0 := by
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) / (Complex.I * (α : ℂ)))
          (Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (α : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (α : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (α : ℂ))
      simpa [mul_div_cancel_right₀ _ hαC] using h2
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (Complex.I * (α : ℂ) * (u : ℂ))) volume (-1) 1 :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    push_cast
    rw [Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have he1 : Complex.I * (α : ℂ) * 1 = (α : ℂ) * Complex.I := by ring
    have he2 : Complex.I * (α : ℂ) * (-1) = -((α : ℂ) * Complex.I) := by ring
    rw [he1, he2]
    field_simp [hI, hα']
    ring_nf; simp [Complex.I_sq]; ring

theorem unifAvgC_exp_shift (k : ℤ) (α y : ℝ) :
    unifAvgC (fun u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((y + α * u : ℝ) : ℂ))) =
      (realSinc (2 * Real.pi * (k : ℝ) * α) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := by
  have hsplit : ∀ u : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((y + α * u : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * (u : ℂ)) := by
    intro u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  unfold unifAvgC
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]
  have h := unifAvgC_exp (2 * Real.pi * (k : ℝ) * α)
  unfold unifAvgC at h
  rw [h, mul_comm]

theorem smoothAvgC_exp_shift (η : ℝ) (k : ℤ) (y : ℝ) :
    smoothAvgC η (fun z => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((y + z : ℝ) : ℂ))) =
      (((realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := by
  have hα : 2 * Real.pi * (k : ℝ) * (η / 4) = Real.pi * (k : ℝ) * η / 2 := by ring
  unfold smoothAvgC
  have hstep : ∀ a : ℝ,
      unifAvgC (fun u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + η / 4 * u : ℝ) : ℂ))) =
        (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)) := by
    intro a
    rw [unifAvgC_exp_shift, hα]
  have hmul : ∀ (c : ℂ) (f : ℝ → ℂ), unifAvgC (fun u => c * f u) = c * unifAvgC f := by
    intro c f; unfold unifAvgC; rw [intervalIntegral.integral_const_mul]; ring
  have h4 : ∀ u₁ u₂ u₃ : ℝ,
      unifAvgC (fun u₄ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((y + η / 4 * (u₁ + u₂ + u₃ + u₄) : ℝ) : ℂ))) =
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((y + η / 4 * (u₁ + u₂ + u₃) : ℝ) : ℂ)) := by
    intro u₁ u₂ u₃
    have : ∀ u₄ : ℝ, y + η / 4 * (u₁ + u₂ + u₃ + u₄) = (y + η / 4 * (u₁ + u₂ + u₃)) + η / 4 * u₄ :=
      fun _ => by ring
    simp_rw [this]
    exact hstep _
  simp_rw [h4, hmul]
  have h3 : ∀ u₁ u₂ : ℝ,
      unifAvgC (fun u₃ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((y + η / 4 * (u₁ + u₂ + u₃) : ℝ) : ℂ))) =
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((y + η / 4 * (u₁ + u₂) : ℝ) : ℂ)) := by
    intro u₁ u₂
    have : ∀ u₃ : ℝ, y + η / 4 * (u₁ + u₂ + u₃) = (y + η / 4 * (u₁ + u₂)) + η / 4 * u₃ :=
      fun _ => by ring
    simp_rw [this]
    exact hstep _
  simp_rw [h3, hmul]
  have h2 : ∀ u₁ : ℝ,
      unifAvgC (fun u₂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((y + η / 4 * (u₁ + u₂) : ℝ) : ℂ))) =
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((y + η / 4 * u₁ : ℝ) : ℂ)) := by
    intro u₁
    have : ∀ u₂ : ℝ, y + η / 4 * (u₁ + u₂) = (y + η / 4 * u₁) + η / 4 * u₂ :=
      fun _ => by ring
    simp_rw [this]
    exact hstep _
  simp_rw [h2, hmul]
  rw [hstep y]
  push_cast
  ring

/-! ### Exact Fourier series of `sawtoothSq` -/

private def sawtoothSqCircle : C(UnitAddCircle, ℂ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (fun x => ((x - 1 / 2) ^ 2 : ℝ))
  continuous_toFun := by
    apply AddCircle.liftIco_continuous
    · norm_num
    · fun_prop

private theorem sawtoothSqCircle_apply (y : ℝ) :
    sawtoothSqCircle (y : UnitAddCircle) = (sawtoothSq y : ℂ) := by
  have hper : (y : UnitAddCircle) = ((Int.fract y : ℝ) : UnitAddCircle) := by
    have : y = Int.fract y + (⌊y⌋ : ℝ) := (Int.floor_add_fract y).symm.trans (add_comm _ _)
    conv_lhs => rw [this]
    rw [QuotientAddGroup.mk_add]
    have hz : ((⌊y⌋ : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [hz, add_zero]
  rw [hper]
  change AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ => (((x - 1 / 2) ^ 2 : ℝ) : ℂ))
    ((Int.fract y : ℝ) : UnitAddCircle) = _
  rw [AddCircle.liftIco_coe_apply (by simp [Int.fract_nonneg, Int.fract_lt_one])]
  rfl

private theorem fourierCoeff_sawtoothSqCircle (k : ℤ) :
    fourierCoeff sawtoothSqCircle k =
      if k = 0 then (1 / 12 : ℂ) else ((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral sawtoothSqCircle k 0]
  simp only [one_div, inv_one, one_smul, zero_add]
  have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      fourier (-k) (x : UnitAddCircle) • sawtoothSqCircle (x : UnitAddCircle) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * (((x - 1 / 2) ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [sawtoothSqCircle_apply, sawtoothSq, sawtooth, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩,
      smul_eq_mul, fourier_coe_apply]
    congr 1
    push_cast
    ring_nf
  have hint_eq : ∫ x in (0 : ℝ)..1, fourier (-k) (x : UnitAddCircle) • sawtoothSqCircle (x : UnitAddCircle) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * (((x - 1 / 2) ^ 2 : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with x hne' hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact hcongr x ⟨hx.1, lt_of_le_of_ne hx.2 hne'⟩
  rw [hint_eq]
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => ((((t - 1 / 2) ^ 3 / 3 : ℝ) : ℂ)))
          ((((x - 1 / 2) ^ 2 : ℝ) : ℂ)) x := by
      intro x _
      have hreal : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
        have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
        have h2 := h1.pow 3
        convert h2.div_const 3 using 1; ring
      exact hreal.ofReal_comp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · rw [ite_eq_right hk]
    let c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hk'
    -- Antiderivative of `e^{c t} (t - 1/2)^2` is `e^{c t} ((t - 1/2)^2 / c - 2(t - 1/2) / c^2 + 2 / c^3)`
    let F : ℝ → ℂ := fun t =>
      Complex.exp (c * (t : ℂ)) *
        ((((t - 1 / 2 : ℝ) : ℂ) ^ 2) / c - 2 * ((t - 1 / 2 : ℝ) : ℂ) / c ^ 2 + 2 / c ^ 3)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (c * (x : ℂ)) * (((x - 1 / 2) ^ 2 : ℝ) : ℂ)) x := by
      intro x _
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x := by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_comm] using h1.cexp
      have hlin : HasDerivAt (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ)) 1 x := by
        have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
        simpa using h1.ofReal_comp
      have hpoly : HasDerivAt
          (fun t : ℝ => (((t - 1 / 2 : ℝ) : ℂ) ^ 2) / c - 2 * ((t - 1 / 2 : ℝ) : ℂ) / c ^ 2 + 2 / c ^ 3)
          (2 * ((x - 1 / 2 : ℝ) : ℂ) / c - 2 / c ^ 2) x := by
        have hp1 := (hlin.pow 2).div_const c
        have hp2 := (hlin.const_mul 2).div_const (c ^ 2)
        have hp3 := (hp1.sub hp2).add_const (2 / c ^ 3)
        convert hp3 using 1; ring
      have hprod := hexp.mul hpoly
      convert hprod using 1
      push_cast
      field_simp [hc]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have he1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      dsimp [c]
      rw [mul_one, show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    dsimp [F]
    rw [he1, mul_zero, Complex.exp_zero]
    have hc2 : c ^ 2 = -((4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    have hdenom : ((2 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hdiff :
        1 * ((((1 - 1 / 2 : ℝ) : ℂ) ^ 2) / c - 2 * ((1 - 1 / 2 : ℝ) : ℂ) / c ^ 2 + 2 / c ^ 3) -
        1 * ((((0 - 1 / 2 : ℝ) : ℂ) ^ 2) / c - 2 * ((0 - 1 / 2 : ℝ) : ℂ) / c ^ 2 + 2 / c ^ 3) =
        -2 / c ^ 2 := by
      norm_num
      ring
    rw [hdiff, hc2]
    push_cast
    field_simp [hdenom]
    ring

private theorem summable_inv_int_sq : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine (summable_int_iff_summable_nat_and_neg (f := fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)).mpr ?_
  constructor
  · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hnat
    split_ifs <;> simp
  · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hnat
    split_ifs <;> simp

theorem sawtoothSq_fourier_hasSum (y : ℝ) :
    HasSum
      (fun k : ℤ =>
        (if k = 0 then (1 / 12 : ℂ) else ((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      (sawtoothSq y : ℂ) := by
  have hsum : Summable (fourierCoeff sawtoothSqCircle) := by
    have hnorm : Summable (fun k : ℤ => ‖fourierCoeff sawtoothSqCircle k‖) := by
      have hdom : Summable (fun k : ℤ => (if k = 0 then (1 / 12 : ℝ) else 0) +
          (1 / (2 * Real.pi ^ 2)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)) :=
        (summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [Finset.mem_singleton.not.mp hk])).add
          (summable_inv_int_sq.mul_left _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      rw [fourierCoeff_sawtoothSqCircle k]
      by_cases hk : k = 0
      · subst hk; norm_num
      · simp only [hk, ite_false, zero_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))]
        rw [show 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) = (1 / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) by ring]
    exact hnorm.of_norm
  have hfs := hasSum_fourier_series_of_summable hsum
  have heval := hfs.map (ContinuousMap.evalCLM ℂ (y : UnitAddCircle)) (ContinuousMap.evalCLM ℂ _).continuous
  rw [ContinuousMap.evalCLM_apply, sawtoothSqCircle_apply] at heval
  refine heval.congr_fun (fun k => ?_)
  simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    fourierCoeff_sawtoothSqCircle k, fourier_coe_apply]
  congr 2
  push_cast
  ring

theorem tsum_inv_two_pi_sq_k_sq :
    ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) = 1 / 6 := by
  have h0 := sawtoothSq_fourier_hasSum 0
  have hre := h0.map Complex.reCLM Complex.reCLM.continuous
  simp only [Complex.reCLM_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re] at hre
  have hsaw0 : sawtoothSq 0 = 1 / 4 := by norm_num [sawtoothSq, sawtooth]
  rw [hsaw0] at hre
  have hre' : HasSum (fun k : ℤ => (if k = 0 then (1 / 12 : ℝ) else 0) +
      (if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))) (1 / 4) := by
    refine hre.congr_fun (fun k => ?_)
    simp only [Function.comp_apply, Complex.reCLM_apply]
    by_cases hk : k = 0
    · subst hk; norm_num
    · simp only [hk, ite_false, zero_add, Complex.ofReal_re]
  have h1 : HasSum (fun k : ℤ => if k = 0 then (1 / 12 : ℝ) else 0) (1 / 12) := by
    simpa using hasSum_ite_eq (0 : ℤ) (1 / 12 : ℝ)
  have h2 := hre'.sub h1
  have hsub : (fun k : ℤ => ((if k = 0 then (1 / 12 : ℝ) else 0) +
      (if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))) -
      (if k = 0 then (1 / 12 : ℝ) else 0)) =
      fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    funext k; ring
  rw [hsub] at h2
  rw [h2.tsum_eq]
  norm_num

/-! ### Exact Fourier series of `sawtoothSmooth η` and `smoothAvg η (sawtoothSq (y + ·))` -/

/-- Exact `k`-th Fourier coefficient of `sawtoothSmooth η`. -/
def sawtoothSmoothCoeff (η : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then 0
  else (Complex.I / (2 * Real.pi * (k : ℂ))) * (((realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ)

/-- Fundamental theorem of calculus for `sawtooth` on any interval `[a, b]`:
`∫ t in a..b, sawtooth t = (sawtoothSq b - sawtoothSq a) / 2`. -/
theorem integral_sawtooth_eq_sub_sawtoothSq (a b : ℝ) :
    ∫ t in a..b, sawtooth t = (sawtoothSq b - sawtoothSq a) / 2 := by
  -- First prove for `a ≤ b` with `⌊a⌋ = ⌊b⌋` or `b = ⌊a⌋ + 1`, then glue across integer grid points
  have hunit (m : ℤ) (x y : ℝ) (hx : (m : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (m : ℝ) + 1) :
      ∫ t in x..y, sawtooth t = (sawtoothSq y - sawtoothSq x) / 2 := by
    have hcongr : ∀ t ∈ Set.Ioo x y, sawtooth t = t - (m : ℝ) - 1 / 2 := by
      intro t ht
      have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      unfold sawtooth Int.fract; rw [hfl]
    have hint1 : IntervalIntegrable (fun t : ℝ => t - (m : ℝ) - 1 / 2) volume x y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_eq : ∫ t in x..y, sawtooth t = ∫ t in x..y, (t - (m : ℝ) - 1 / 2) := by
      apply intervalIntegral.integral_congr_ae
      have hmem : ∀ᵐ t ∂volume, t ∈ Set.uIoc x y → t ∈ Set.Ioo x y := by
        rw [Set.uIoc_of_le hxy]
        have hne : ∀ᵐ t ∂volume, t ≠ y := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t ht hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      filter_upwards [hmem] with t ht hmem'
      exact hcongr t (ht hmem')
    rw [hint_eq]
    have hderiv : ∀ t ∈ Set.uIcc x y,
        HasDerivAt (fun u : ℝ => (u - (m : ℝ) - 1 / 2) ^ 2 / 2) (t - (m : ℝ) - 1 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => u - (m : ℝ) - 1 / 2) 1 t :=
        ((hasDerivAt_id t).sub_const _).sub_const _
      convert (h1.pow 2).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    have hsq_at (u : ℝ) (hu1 : (m : ℝ) ≤ u) (hu2 : u ≤ (m : ℝ) + 1) :
        (u - (m : ℝ) - 1 / 2) ^ 2 = sawtoothSq u := by
      rcases lt_or_eq_of_le hu2 with hlt | rfl
      · have hfl : ⌊u⌋ = m := Int.floor_eq_iff.mpr ⟨hu1, hlt⟩
        unfold sawtoothSq sawtooth Int.fract; rw [hfl]
      · rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, sawtoothSq, sawtooth,
          Int.fract_intCast]
        push_cast; ring
    rw [hsq_at y (hx.trans hxy) hy, hsq_at x hx (hxy.trans hy)]
    ring
  -- Extend to arbitrary `a ≤ b` by induction on `n = (⌊b⌋ - ⌊a⌋).toNat`
  have hle (x y : ℝ) (hxy : x ≤ y) :
      ∫ t in x..y, sawtooth t = (sawtoothSq y - sawtoothSq x) / 2 := by
    have hint_saw (u v : ℝ) : IntervalIntegrable sawtooth volume u v := by
      have hmeas : Measurable sawtooth := (measurable_id.sub (measurable_from_top.comp (Monotone.measurable (fun _ _ h => Int.floor_mono h)))).sub measurable_const
      constructor
      · refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable (1 / 2) ?_
        filter_upwards with t
        simpa [Real.norm_eq_abs] using sawtooth_abs_le t
      · refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable (1 / 2) ?_
        filter_upwards with t
        simpa [Real.norm_eq_abs] using sawtooth_abs_le t
    have hfl_le : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
    generalize hd : (⌊y⌋ - ⌊x⌋).toNat = d
    induction d generalizing x with
    | zero =>
      have hfl_eq : ⌊x⌋ = ⌊y⌋ := by omega
      exact hunit ⌊x⌋ x y (Int.floor_le x) hxy (by rw [hfl_eq]; exact (Int.lt_floor_add_one y).le)
    | succ d ih =>
      let m : ℤ := ⌊x⌋ + 1
      have hxm : x ≤ (m : ℝ) := by dsimp [m]; push_cast; exact (Int.lt_floor_add_one x).le
      have hmy : (m : ℝ) ≤ y := by
        have : m ≤ ⌊y⌋ := by omega
        exact (Int.cast_le.mpr this).trans (Int.floor_le y)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_saw x m) (hint_saw m y)]
      have h1 := hunit ⌊x⌋ x m (Int.floor_le x) hxm (by dsimp [m]; push_cast; rfl)
      have hfl_m : ⌊(m : ℝ)⌋ = m := Int.floor_intCast m
      have h2 := ih m hmy (by omega) (by rw [hfl_m]; omega)
      rw [h1, h2]
      ring
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · rw [intervalIntegral.integral_symm, hle b a hba]; ring

private theorem unifAvgC_hasSum_of_bound {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℂ) (f : ℝ → ℂ) (B : ι → ℝ)
    (hcont : ∀ i, Continuous (F i))
    (hB : ∀ i u, ‖F i u‖ ≤ B i)
    (hB_sum : Summable B)
    (hsum : ∀ u, HasSum (fun i => F i u) (f u)) :
    HasSum (fun i => unifAvgC (F i)) (unifAvgC f) := by
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (F := F) (f := f) (bound := fun i _ => B i)
    (fun i => (hcont i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall (fun u _ => hB i u))
    (Filter.Eventually.of_forall (fun _ _ => hB_sum))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun u _ => hsum u))
  exact hint.mul_left (1 / 2 : ℂ)

/-- Exact Fourier series of the 4-fold smoothed sawtooth `sawtoothSmooth η y`. -/
theorem sawtoothSmooth_fourier_hasSum {η : ℝ} (hη0 : 0 < η) (y : ℝ) :
    HasSum
      (fun k : ℤ => sawtoothSmoothCoeff η k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      (sawtoothSmooth η y : ℂ) := by
  let α : ℝ := η / 4
  have hα0 : 0 < α := by positivity
  -- Step 1: 1-fold smoothing `s1 a = unifAvg (fun u => sawtooth (a + α u))` has explicit Fourier series
  let s1 (a : ℝ) : ℝ := unifAvg (fun u => sawtooth (a + α * u))
  let c1 (k : ℤ) : ℂ :=
    if k = 0 then 0
    else (Complex.I / (2 * Real.pi * (k : ℂ))) * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)
  have hs1_eq (a : ℝ) : s1 a = (sawtoothSq (a + α) - sawtoothSq (a - α)) / (4 * α) := by
    unfold s1 unifAvg
    have hcomp := intervalIntegral.integral_comp_mul_add (f := sawtooth) (a := (-1 : ℝ)) (b := 1) (c := α) (d := a) hα0.ne'
    have h1 : ∫ u in (-1 : ℝ)..1, sawtooth (a + α * u) = α⁻¹ * ∫ t in (a - α)..(a + α), sawtooth t := by
      have hcomm : (fun u => sawtooth (a + α * u)) = fun u => sawtooth (α * u + a) := by
        funext u; ring_nf
      rw [hcomm, hcomp]
      congr 2 <;> ring
    rw [h1, integral_sawtooth_eq_sub_sawtoothSq]
    field_simp [hα0.ne']
    ring
  have hs1_hasSum (a : ℝ) :
      HasSum (fun k : ℤ => c1 k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ))) (s1 a : ℂ) := by
    have hp := sawtoothSq_fourier_hasSum (a + α)
    have hm := sawtoothSq_fourier_hasSum (a - α)
    have hsub := (hp.sub hm).div_const ((4 * α : ℝ) : ℂ)
    rw [hs1_eq a, Complex.ofReal_div, Complex.ofReal_sub]
    refine hsub.congr_fun (fun k => ?_)
    by_cases hk : k = 0
    · subst hk; simp [c1]
    · simp only [c1, hk, ite_false]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      have harg_eq : Real.pi * (k : ℝ) * η / 2 = 2 * Real.pi * (k : ℝ) * α := by dsimp [α]; ring
      rw [realSinc, ite_eq_right (by rw [harg_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) hα0.ne')]
      rw [harg_eq, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
      have hexp_p : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + α : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)) *
            Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_m : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a - α : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)) *
            Complex.exp (-(((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_p, hexp_m]
      push_cast
      field_simp [hpi, hk', hα', Complex.I_ne_zero]
      ring_nf; simp [Complex.I_sq]
  -- Helper: applying `unifAvg` to a real function whose complex lift has a dominated Fourier series
  have havg_step (g : ℝ → ℝ) (cg : ℤ → ℂ) (Bg : ℤ → ℝ)
      (hBg : ∀ k, ‖cg k‖ ≤ Bg k) (hBg_sum : Summable Bg)
      (hg : ∀ a : ℝ, HasSum (fun k : ℤ => cg k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ))) (g a : ℂ)) :
      ∀ a : ℝ, HasSum (fun k : ℤ => cg k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)))
        ((unifAvg (fun u => g (a + α * u)) : ℝ) : ℂ) := by
    intro a
    have h1 := unifAvgC_hasSum_of_bound
      (F := fun k u => cg k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ)))
      (f := fun u => (g (a + α * u) : ℂ)) (B := Bg)
      (fun k => by fun_prop)
      (fun k u => by
        rw [norm_mul]
        have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ) =
            ((2 * Real.pi * (k : ℝ) * (a + α * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hnorm1, mul_one]; exact hBg k)
      hBg_sum (fun u => hg (a + α * u))
    have hlift : unifAvgC (fun u => (g (a + α * u) : ℂ)) = ((unifAvg (fun u => g (a + α * u)) : ℝ) : ℂ) := by
      unfold unifAvgC unifAvg
      rw [intervalIntegral.integral_ofReal]
      push_cast; rfl
    rw [hlift] at h1
    refine h1.congr_fun (fun k => ?_)
    unfold unifAvgC
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]
    have hu := unifAvgC_exp_shift k α a
    unfold unifAvgC at hu
    rw [mul_assoc (cg k), hu, show 2 * Real.pi * (k : ℝ) * α = Real.pi * (k : ℝ) * η / 2 by dsimp [α]; ring]
  -- Dominated bound for `c1` (since `|c1 k| ≤ 1/(π^2 η k^2)`)
  have hB1 : ∀ k : ℤ, ‖c1 k‖ ≤ (1 / (Real.pi ^ 2 * η)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [c1]
    · simp only [c1, hk, ite_false, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_intCast]
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have harg_ne : Real.pi * (k : ℝ) * η / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hk_ne) hη0.ne') (by norm_num)
      have hsinc := realSinc_abs_le_inv harg_ne
      simp only [Complex.norm_ofNat, abs_of_pos Real.pi_pos]
      have habs : |Real.pi * (k : ℝ) * η / 2| = Real.pi * |(k : ℝ)| * η / 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hη0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs] at hsinc
      calc
        1 / (2 * Real.pi * |(k : ℝ)|) * |realSinc (Real.pi * (k : ℝ) * η / 2)|
          ≤ 1 / (2 * Real.pi * |(k : ℝ)|) * (1 / (Real.pi * |(k : ℝ)| * η / 2)) :=
            mul_le_mul_of_nonneg_left hsinc (by positivity)
        _ = (1 / (Real.pi ^ 2 * η)) * (1 / (k : ℝ) ^ 2) := by
            have : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
            field_simp [Real.pi_ne_zero, hη0.ne', abs_ne_zero.mpr hk_ne]
            linarith
  have hB1_sum : Summable (fun k : ℤ => (1 / (Real.pi ^ 2 * η)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)) :=
    summable_inv_int_sq.mul_left _
  -- Apply `havg_step` 3 times!
  let s2 (a : ℝ) : ℝ := unifAvg (fun u => s1 (a + α * u))
  let s3 (a : ℝ) : ℝ := unifAvg (fun u => s2 (a + α * u))
  let s4 (a : ℝ) : ℝ := unifAvg (fun u => s3 (a + α * u))
  have hs2 := havg_step s1 c1 _ hB1 hB1_sum hs1_hasSum
  have hB2 : ∀ k, ‖c1 k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)‖ ≤
      (1 / (Real.pi ^ 2 * η)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (realSinc_abs_le_one _)).trans (hB1 k)
  have hs3 := havg_step s2 _ _ hB2 hB1_sum hs2
  have hB3 : ∀ k, ‖c1 k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)‖ ≤
      (1 / (Real.pi ^ 2 * η)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (realSinc_abs_le_one _)).trans (hB2 k)
  have hs4 := havg_step s3 _ _ hB3 hB1_sum hs3 y
  have hs4_eq : s4 y = sawtoothSmooth η y := by
    unfold s4 s3 s2 s1 sawtoothSmooth smoothAvg
    congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄
    congr 1; dsimp [α]; ring
  rw [← hs4_eq]
  refine hs4.congr_fun (fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [sawtoothSmoothCoeff, c1]
  · simp only [sawtoothSmoothCoeff, c1, hk, ite_false]
    push_cast
    ring

/-- Exact Fourier series of `smoothAvg η (fun z => sawtoothSq (y + z))`. -/
theorem sawtoothSqSmooth_fourier_hasSum {η : ℝ} (y : ℝ) :
    HasSum
      (fun k : ℤ =>
        (if k = 0 then (1 / 12 : ℂ)
         else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      (smoothAvg η (fun z => sawtoothSq (y + z)) : ℂ) := by
  let α : ℝ := η / 4
  let c0 (k : ℤ) : ℂ := if k = 0 then (1 / 12 : ℂ) else ((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)
  let B (k : ℤ) : ℝ := (if k = 0 then (1 / 12 : ℝ) else 0) +
    (1 / (2 * Real.pi ^ 2)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)
  have hB_sum : Summable B :=
    (summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [Finset.mem_singleton.not.mp hk])).add
      (summable_inv_int_sq.mul_left _)
  have hB0 : ∀ k, ‖c0 k‖ ≤ B k := by
    intro k
    by_cases hk : k = 0
    · subst hk; norm_num [c0, B]
    · simp only [c0, B, hk, ite_false, zero_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))]
      rw [show 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) = (1 / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) by ring]
  have havg_step (g : ℝ → ℝ) (cg : ℤ → ℂ) (hcg : ∀ k, ‖cg k‖ ≤ B k)
      (hg : ∀ a : ℝ, HasSum (fun k : ℤ => cg k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ))) (g a : ℂ)) :
      ∀ a : ℝ, HasSum (fun k : ℤ => cg k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)))
        ((unifAvg (fun u => g (a + α * u)) : ℝ) : ℂ) := by
    intro a
    have h1 := unifAvgC_hasSum_of_bound
      (F := fun k u => cg k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ)))
      (f := fun u => (g (a + α * u) : ℂ)) (B := B)
      (fun k => by fun_prop)
      (fun k u => by
        rw [norm_mul]
        have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (k : ℂ) * ((a + α * u : ℝ) : ℂ) =
            ((2 * Real.pi * (k : ℝ) * (a + α * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hnorm1, mul_one]; exact hcg k)
      hB_sum (fun u => hg (a + α * u))
    have hlift : unifAvgC (fun u => (g (a + α * u) : ℂ)) = ((unifAvg (fun u => g (a + α * u)) : ℝ) : ℂ) := by
      unfold unifAvgC unifAvg; rw [intervalIntegral.integral_ofReal]; push_cast; rfl
    rw [hlift] at h1
    refine h1.congr_fun (fun k => ?_)
    unfold unifAvgC
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc]
    have hu := unifAvgC_exp_shift k α a
    unfold unifAvgC at hu
    rw [mul_assoc (cg k), hu, show 2 * Real.pi * (k : ℝ) * α = Real.pi * (k : ℝ) * η / 2 by dsimp [α]; ring]
  have h1 := havg_step sawtoothSq c0 hB0 sawtoothSq_fourier_hasSum
  have hB1 : ∀ k, ‖c0 k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)‖ ≤ B k := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (realSinc_abs_le_one _)).trans (hB0 k)
  have h2 := havg_step _ _ hB1 h1
  have hB2 : ∀ k, ‖c0 k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)‖ ≤ B k := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (realSinc_abs_le_one _)).trans (hB1 k)
  have h3 := havg_step _ _ hB2 h2
  have hB3 : ∀ k, ‖c0 k * (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ) *
      (realSinc (Real.pi * (k : ℝ) * η / 2) : ℂ)‖ ≤ B k := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (realSinc_abs_le_one _)).trans (hB2 k)
  have h4 := havg_step _ _ hB3 h3 y
  have heq : unifAvg (fun u₁ => unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ =>
      sawtoothSq ((((y + α * u₁) + α * u₂) + α * u₃) + α * u₄))))) =
      smoothAvg η (fun z => sawtoothSq (y + z)) := by
    unfold smoothAvg
    congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄
    congr 1; dsimp [α]; ring
  rw [heq] at h4
  refine h4.congr_fun (fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [c0, realSinc]
  · simp only [c0, hk, ite_false]; push_cast; ring

/-- `ℓ²` norm bound `∑' k, ‖sawtoothSmoothCoeff η k‖^2 ≤ 1 / 12`. -/
theorem sawtoothSmoothCoeff_l2_le (η : ℝ) :
    ∑' k : ℤ, ‖sawtoothSmoothCoeff η k‖ ^ 2 ≤ 1 / 12 := by
  have hdom : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
    have h1 := summable_inv_int_sq.mul_left (1 / (4 * Real.pi ^ 2))
    refine h1.congr (fun k => ?_)
    split_ifs <;> ring
  have hle (k : ℤ) : ‖sawtoothSmoothCoeff η k‖ ^ 2 ≤
      if k = 0 then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    by_cases hk : k = 0
    · subst hk; simp [sawtoothSmoothCoeff]
    · simp only [sawtoothSmoothCoeff, hk, ite_false, norm_mul, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_pow]
      simp only [Complex.norm_ofNat, Complex.norm_intCast, abs_of_pos Real.pi_pos]
      have hsinc : |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (realSinc_abs_le_one _)
      have h1 : 1 / (2 * Real.pi * |(k : ℝ)|) * |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 ≤
          1 / (2 * Real.pi * |(k : ℝ)|) :=
        mul_le_of_le_one_right (by positivity) hsinc
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      exact h2.trans_eq (by rw [div_pow, one_pow, mul_pow, mul_pow, sq_abs]; norm_num)
  have hsum_le : ∑' k : ℤ, ‖sawtoothSmoothCoeff η k‖ ^ 2 ≤
      ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) :=
    Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hdom) hdom
  have hhalf : ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro k; split_ifs <;> ring
  rw [hhalf, tsum_inv_two_pi_sq_k_sq] at hsum_le
  linarith

/-- High-frequency tail bound: `∑' |k| > M, |k| * ‖sawtoothSmoothCoeff η k‖ ≤ 1 / (η^4 * M^3)`. -/
theorem sawtoothSmoothCoeff_tail_le {η : ℝ} (hη0 : 0 < η) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℤ => if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) ∧
    (∑' k : ℤ, if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) ≤
      1 / (η ^ 4 * (M : ℝ) ^ 3) := by
  -- Elementary telescoping: for `j ≥ 2`, `1 / j^4 ≤ (1 / 3) * (1 / (j - 1)^3 - 1 / j^3)`
  have htelesc (j : ℕ) (hj : 2 ≤ j) :
      (1 : ℝ) / (j : ℝ) ^ 4 ≤ (1 / 3 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) ^ 3 - 1 / (j : ℝ) ^ 3) := by
    have hj_pos : (0 : ℝ) < j := by positivity
    have hjm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hjm_pos ⊢
    rw [div_sub_div _ _ (pow_ne_zero 3 hjm_pos.ne') (pow_ne_zero 3 hj_pos.ne')]
    rw [one_mul, mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hq : 0 ≤ 2 * (j : ℝ) ^ 2 - 8 / 3 * (j : ℝ) + 1 := by nlinarith
    have hmul : 0 ≤ (j : ℝ) ^ 3 * (2 * (j : ℝ) ^ 2 - 8 / 3 * (j : ℝ) + 1) := mul_nonneg (by positivity) hq
    nlinarith
  -- Sum of `1 / j^4` for `j ≥ M + 1` is at most `1 / (3 * M^3)`
  have hnat4 : Summable (fun j : ℕ => if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0) := by
    refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
    split_ifs <;> simp
  have hnat4_le : (∑' j : ℕ, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0) ≤ 1 / (3 * (M : ℝ) ^ 3) := by
    refine hnat4.tsum_le_of_sum_range_le (fun N => ?_)
    -- Bound partial sum by telescoping
    have hpart : ∀ N : ℕ, (∑ j ∈ range N, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0) ≤
        if M < N then 1 / (3 * (M : ℝ) ^ 3) - 1 / (3 * ((N - 1 : ℕ) : ℝ) ^ 3) else 0 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]
        by_cases hMN : M < N
        · have hMN1 : M < N + 1 := by omega
          rw [ite_eq_left hMN] at ih
          rw [ite_eq_left hMN, ite_eq_left hMN1]
          have hN2 : 2 ≤ N := by omega
          have ht := htelesc N hN2
          have hsub : N + 1 - 1 = N := by omega
          rw [hsub]
          have ht' : (1 : ℝ) / (N : ℝ) ^ 4 ≤ 1 / (3 * ((N - 1 : ℕ) : ℝ) ^ 3) - 1 / (3 * (N : ℝ) ^ 3) := by
            linarith [show (1 / 3 : ℝ) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3 - 1 / (N : ℝ) ^ 3) =
              1 / (3 * ((N - 1 : ℕ) : ℝ) ^ 3) - 1 / (3 * (N : ℝ) ^ 3) by ring]
          linarith
        · by_cases hMN1 : M < N + 1
          · have hNeq : N = M := by omega
            subst hNeq
            rw [ite_eq_right (lt_irrefl N)] at ih
            rw [ite_eq_right (lt_irrefl N), ite_eq_left hMN1, add_zero]
            have hsub : N + 1 - 1 = N := by omega
            rw [hsub, sub_self]
            exact ih
          · rw [ite_eq_right hMN] at ih
            rw [ite_eq_right hMN, ite_eq_right hMN1, add_zero]
            exact ih
    have hp := hpart N
    split_ifs at hp with hMN
    · have : 0 ≤ 1 / (3 * ((N - 1 : ℕ) : ℝ) ^ 3) := by positivity
      linarith
    · exact hp.trans (by positivity)
  -- Pointwise bound: for `|k| > M`, `|k| * ‖sawtoothSmoothCoeff η k‖ ≤ (8 / (π^5 η^4)) / |k|^4`
  let C0 : ℝ := 8 / (Real.pi ^ 5 * η ^ 4)
  have hpt (k : ℤ) :
      (if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) ≤
        C0 * (if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) := by
    by_cases hlt : M < k.natAbs
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hk_ne : k ≠ 0 := fun h => by subst h; simp at hlt
      have hk_pos : (0 : ℝ) < k.natAbs := by exact_mod_cast (show 0 < k.natAbs by omega)
      have habs_eq : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      simp only [sawtoothSmoothCoeff, hk_ne, ite_false, norm_mul, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_pow, Complex.norm_ofNat, Complex.norm_intCast,
        abs_of_pos Real.pi_pos, habs_eq]
      have harg_ne : Real.pi * (k : ℝ) * η / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk_ne)) hη0.ne') (by norm_num)
      have hsinc := realSinc_abs_le_inv harg_ne
      have habs_arg : |Real.pi * (k : ℝ) * η / 2| = Real.pi * (k.natAbs : ℝ) * η / 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, habs_eq, abs_of_pos hη0,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs_arg] at hsinc
      have hsinc4 : |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 ≤
          (1 / (Real.pi * (k.natAbs : ℝ) * η / 2)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hsinc 4
      calc
        (k.natAbs : ℝ) * (1 / (2 * Real.pi * (k.natAbs : ℝ)) * |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4)
          ≤ (k.natAbs : ℝ) * (1 / (2 * Real.pi * (k.natAbs : ℝ)) * (1 / (Real.pi * (k.natAbs : ℝ) * η / 2)) ^ 4) := by
            gcongr
        _ = C0 * (1 / (k.natAbs : ℝ) ^ 4) := by
            dsimp [C0]; field_simp [Real.pi_ne_zero, hη0.ne', hk_pos.ne']; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero]
  have hint4 : Summable (fun k : ℤ => if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) := by
    refine (summable_int_iff_summable_nat_and_neg (f := fun k : ℤ =>
      if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0)).mpr ?_
    exact ⟨by simpa using hnat4, by simpa using hnat4⟩
  have hint4_eq : (∑' k : ℤ, if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) ≤
      2 * (∑' j : ℕ, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0) := by
    refine hint4.tsum_le_of_sum_le (fun s => ?_)
    let s1 := s.image Int.natAbs
    have h1 : (∑ k ∈ s, if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) ≤
        2 * ∑ j ∈ s1, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0 := by
      rw [two_mul]
      have hpart : (∑ k ∈ s, if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) =
          (∑ k ∈ s.filter (0 ≤ ·), if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) +
          (∑ k ∈ s.filter (fun x : ℤ => ¬0 ≤ x), if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) :=
        (sum_filter_add_sum_filter_not s (0 ≤ ·) _).symm
      rw [hpart]
      have hpos_le : (∑ k ∈ s.filter (0 ≤ ·), if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) ≤
          ∑ j ∈ s1, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0 := by
        have hinj : Set.InjOn Int.natAbs (s.filter (0 ≤ ·) : Set ℤ) := by
          intro a ha b hb hab
          have ha0 := (mem_filter.mp (mem_coe.mp ha)).2
          have hb0 := (mem_filter.mp (mem_coe.mp hb)).2
          omega
        rw [← Finset.sum_image hinj (f := fun j : ℕ => if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (image_subset_image (filter_subset _ _)) (fun _ _ _ => by split_ifs <;> positivity)
      have hneg_le : (∑ k ∈ s.filter (fun x : ℤ => ¬0 ≤ x), if M < k.natAbs then (1 : ℝ) / (k.natAbs : ℝ) ^ 4 else 0) ≤
          ∑ j ∈ s1, if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0 := by
        have hinj : Set.InjOn Int.natAbs (s.filter (fun x : ℤ => ¬0 ≤ x) : Set ℤ) := by
          intro a ha b hb hab
          have ha0 := (mem_filter.mp (mem_coe.mp ha)).2
          have hb0 := (mem_filter.mp (mem_coe.mp hb)).2
          omega
        rw [← Finset.sum_image hinj (f := fun j : ℕ => if M < j then (1 : ℝ) / (j : ℝ) ^ 4 else 0)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (image_subset_image (filter_subset _ _)) (fun _ _ _ => by split_ifs <;> positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hnat4.sum_le_tsum s1 (fun _ _ => by split_ifs <;> positivity)) (by norm_num))
  have hmain_sum : Summable (fun k : ℤ => if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hpt (hint4.mul_left C0)
  refine ⟨hmain_sum, ?_⟩
  have h1 := Summable.tsum_le_tsum hpt hmain_sum (hint4.mul_left C0)
  rw [tsum_mul_left] at h1
  have hpi5 : (16 : ℝ) ≤ 3 * Real.pi ^ 5 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have h2 : (81 : ℝ) ≤ Real.pi ^ 4 := by nlinarith
    nlinarith
  calc
    (∑' k : ℤ, if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0)
      ≤ C0 * (2 * (1 / (3 * (M : ℝ) ^ 3))) := by
        have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
        exact h1.trans (mul_le_mul_of_nonneg_left (hint4_eq.trans (by linarith)) hC0)
    _ = (16 / (3 * Real.pi ^ 5)) * (1 / (η ^ 4 * (M : ℝ) ^ 3)) := by dsimp [C0]; ring
    _ ≤ 1 * (1 / (η ^ 4 * (M : ℝ) ^ 3)) := by
        gcongr
        exact (div_le_one (by positivity)).mpr hpi5
    _ = 1 / (η ^ 4 * (M : ℝ) ^ 3) := one_mul _

/-! ### Exact Fourier series and grid average of `periodicTriangle` -/

/-- Exact nonnegative `k`-th Fourier coefficient of `periodicTriangle t`. -/
def periodicTriangleCoeff (t : ℝ) (k : ℤ) : ℝ :=
  2 * t * (realSinc (2 * Real.pi * (k : ℝ) * t)) ^ 2

theorem periodicTriangleCoeff_nonneg {t : ℝ} (ht : 0 < t) (k : ℤ) :
    0 ≤ periodicTriangleCoeff t k := by
  unfold periodicTriangleCoeff; positivity

private def periodicTriangleCircle (t : ℝ) : C(UnitAddCircle, ℂ) where
  toFun := AddCircle.liftIco (1 : ℝ) (-1 / 2) (fun x => ((max 0 (1 - |x| / (2 * t)) : ℝ) : ℂ))
  continuous_toFun := by
    apply AddCircle.liftIco_continuous
    · norm_num
    · fun_prop

private theorem periodicTriangleCircle_apply {t : ℝ} (y : ℝ) :
    periodicTriangleCircle t (y : UnitAddCircle) = (periodicTriangle t y : ℂ) := by
  -- Shift `y` into `[-1/2, 1/2)`
  let z : ℝ := Int.fract (y + 1 / 2) - 1 / 2
  have hz1 : -1 / 2 ≤ z := by dsimp [z]; linarith [Int.fract_nonneg (y + 1 / 2)]
  have hz2 : z < 1 / 2 := by dsimp [z]; linarith [Int.fract_lt_one (y + 1 / 2)]
  have hshift : (y : UnitAddCircle) = (z : UnitAddCircle) := by
    have : y = z + (⌊y + 1 / 2⌋ : ℝ) := by
      dsimp [z]; linarith [Int.floor_add_fract (y + 1 / 2)]
    conv_lhs => rw [this]
    rw [QuotientAddGroup.mk_add]
    have h0 : ((⌊y + 1 / 2⌋ : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [h0, add_zero]
  rw [hshift]
  change AddCircle.liftIco (1 : ℝ) (-1 / 2) (fun x : ℝ => ((max 0 (1 - |x| / (2 * t)) : ℝ) : ℂ))
    (z : UnitAddCircle) = _
  rw [AddCircle.liftIco_coe_apply (by constructor <;> linarith)]
  have hdist : distToInt y = |z| := by
    have : y = z + (⌊y + 1 / 2⌋ : ℝ) := by
      dsimp [z]; linarith [Int.floor_add_fract (y + 1 / 2)]
    rw [this, distToInt_periodic, distToInt_eq_abs_on_Icc hz1 hz2.le]
  simp [periodicTriangle, hdist]

private theorem fourierCoeff_periodicTriangleCircle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) (k : ℤ) :
    fourierCoeff (periodicTriangleCircle t) k = (periodicTriangleCoeff t k : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (periodicTriangleCircle t) k (-1 / 2)]
  simp only [one_div, inv_one, one_smul]
  have hrange : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hrange]
  have hcongr : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      fourier (-k) (x : UnitAddCircle) • periodicTriangleCircle t (x : UnitAddCircle) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          ((max 0 (1 - |x| / (2 * t)) : ℝ) : ℂ) := by
    intro x hx
    rw [periodicTriangleCircle_apply, smul_eq_mul, fourier_coe_apply, periodicTriangle,
      distToInt_eq_abs_on_Icc hx.1.le hx.2.le]
    congr 1; push_cast; ring_nf
  -- Split `[-1/2, 1/2]` into `[-1/2, -2t]`, `[-2t, 0]`, `[0, 2t]`, `[2t, 1/2]`
  let f (x : ℝ) : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      ((max 0 (1 - |x| / (2 * t)) : ℝ) : ℂ)
  have hint_eq : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      fourier (-k) (x : UnitAddCircle) • periodicTriangleCircle t (x : UnitAddCircle) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with x hne' hx
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
    exact hcongr x ⟨hx.1, lt_of_le_of_ne hx.2 hne'⟩
  rw [hint_eq]
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hint (a b : ℝ) : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable _ _
  have hzero_left : ∫ x in (-1 / 2 : ℝ)..(-(2 * t)), f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1 / 2 : ℝ)) (b := -(2 * t))]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hmax : max (0 : ℝ) (1 - |x| / (2 * t)) = 0 := by
      rw [max_eq_left_iff, sub_nonpos, one_le_div (by positivity)]
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    simp [f, hmax]
  have hzero_right : ∫ x in (2 * t)..(1 / 2 : ℝ), f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := (2 * t)) (b := (1 / 2 : ℝ))]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hmax : max (0 : ℝ) (1 - |x| / (2 * t)) = 0 := by
      rw [max_eq_left_iff, sub_nonpos, one_le_div (by positivity)]
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    simp [f, hmax]
  have hsplit : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x =
      (∫ x in (-(2 * t))..0, f x) + (∫ x in (0 : ℝ)..(2 * t), f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) (-(2 * t))) (hint (-(2 * t)) (1 / 2)),
      hzero_left, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-(2 * t)) (2 * t)) (hint (2 * t) (1 / 2)),
      hzero_right, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-(2 * t)) 0) (hint 0 (2 * t))]
  change ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x = _
  rw [hsplit]
  -- Evaluate the two linear pieces
  have hpos_eq : ∫ x in (0 : ℝ)..(2 * t), f x =
      ∫ x in (0 : ℝ)..(2 * t), Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ((1 - x / (2 * t) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by positivity)] at hx
    have hmax : max (0 : ℝ) (1 - |x| / (2 * t)) = 1 - x / (2 * t) := by
      rw [abs_of_nonneg hx.1, max_eq_right_iff, sub_nonneg, div_le_one (by positivity)]
      exact hx.2
    simp [f, hmax]
  have hneg_eq : ∫ x in (-(2 * t))..0, f x =
      ∫ x in (-(2 * t))..0, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ((1 + x / (2 * t) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hmax : max (0 : ℝ) (1 - |x| / (2 * t)) = 1 + x / (2 * t) := by
      rw [abs_of_nonpos hx.2, neg_div, sub_neg_eq_add, max_eq_right_iff]
      have : -x / (2 * t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hx.1])
      linarith [neg_div (2 * t) x]
    simp [f, hmax]
  rw [hpos_eq, hneg_eq]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      periodicTriangleCoeff, realSinc, ite_true, one_pow, mul_one]
    have h1 : ∫ x in (-(2 * t))..0, ((1 + x / (2 * t) : ℝ) : ℂ) = (t : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      congr 1
      have hd : ∀ x ∈ Set.uIcc (-(2 * t)) 0,
          HasDerivAt (fun u : ℝ => u + u ^ 2 / (4 * t)) (1 + x / (2 * t)) x := by
        intro x _
        have h' := (hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const (4 * t))
        convert h' using 1; simp; field_simp [ht0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [ht0.ne']; ring
    have h2 : ∫ x in (0 : ℝ)..(2 * t), ((1 - x / (2 * t) : ℝ) : ℂ) = (t : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      congr 1
      have hd : ∀ x ∈ Set.uIcc 0 (2 * t),
          HasDerivAt (fun u : ℝ => u - u ^ 2 / (4 * t)) (1 - x / (2 * t)) x := by
        intro x _
        have h' := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const (4 * t))
        convert h' using 1; simp; field_simp [ht0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [ht0.ne']; ring
    rw [h1, h2]; push_cast; ring
  · let c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    -- Antiderivative of `e^{c x} (1 + x/(2t))` is `e^{c x} ((1 + x/(2t))/c - 1/(2t c^2))`
    let Fneg (x : ℝ) : ℂ := Complex.exp (c * (x : ℂ)) * (((1 + x / (2 * t) : ℝ) : ℂ) / c - 1 / (2 * (t : ℂ) * c ^ 2))
    let Fpos (x : ℝ) : ℂ := Complex.exp (c * (x : ℂ)) * (((1 - x / (2 * t) : ℝ) : ℂ) / c + 1 / (2 * (t : ℂ) * c ^ 2))
    have hd_neg : ∀ x ∈ Set.uIcc (-(2 * t)) 0,
        HasDerivAt Fneg (Complex.exp (c * (x : ℂ)) * ((1 + x / (2 * t) : ℝ) : ℂ)) x := by
      intro x _
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x := by
        have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_comm] using h1.cexp
      have hlin : HasDerivAt (fun u : ℝ => ((1 + u / (2 * t) : ℝ) : ℂ) / c - 1 / (2 * (t : ℂ) * c ^ 2))
          (1 / (2 * (t : ℂ) * c)) x := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u / (2 * t)) (1 / (2 * t)) x := by
          simpa using ((hasDerivAt_id x).div_const (2 * t)).const_add 1
        have h2 := (h1.ofReal_comp.div_const c).sub_const (1 / (2 * (t : ℂ) * c ^ 2))
        convert h2 using 1; push_cast; ring
      convert hexp.mul hlin using 1; field_simp [hc, htC]; ring
    have hd_pos : ∀ x ∈ Set.uIcc 0 (2 * t),
        HasDerivAt Fpos (Complex.exp (c * (x : ℂ)) * ((1 - x / (2 * t) : ℝ) : ℂ)) x := by
      intro x _
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x := by
        have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_comm] using h1.cexp
      have hlin : HasDerivAt (fun u : ℝ => ((1 - u / (2 * t) : ℝ) : ℂ) / c + 1 / (2 * (t : ℂ) * c ^ 2))
          (-(1 / (2 * (t : ℂ) * c))) x := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u / (2 * t)) (-(1 / (2 * t))) x := by
          simpa using ((hasDerivAt_id x).div_const (2 * t)).const_sub 1
        have h2 := (h1.ofReal_comp.div_const c).add_const (1 / (2 * (t : ℂ) * c ^ 2))
        convert h2 using 1; push_cast; ring
      convert hexp.mul hlin using 1; field_simp [hc, htC]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_neg (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_pos (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [Fneg, Fpos]
    have h0a : (1 + -(2 * t) / (2 * t) : ℝ) = 0 := by field_simp [ht0.ne']; ring
    have h0b : (1 - (2 * t) / (2 * t) : ℝ) = 0 := by field_simp [ht0.ne']; ring
    rw [h0a, h0b, Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_div, one_mul, one_mul]
    simp only [periodicTriangleCoeff, realSinc]
    have harg_ne : 2 * Real.pi * (k : ℝ) * t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) ht0.ne'
    rw [ite_eq_right harg_ne]
    push_cast
    rw [Complex.sin]
    -- Use `e^{2θi} + e^{-2θi} - 2 = (e^{θi} - e^{-θi})^2`
    let θ : ℂ := ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ)
    have hθ_ne : θ ≠ 0 := Complex.ofReal_ne_zero.mpr harg_ne
    have hcp : c * (2 * (t : ℂ)) = -(2 * θ * Complex.I) := by
      dsimp [c, θ]; push_cast; ring
    have hcm : c * -(2 * (t : ℂ)) = 2 * θ * Complex.I := by
      dsimp [c, θ]; push_cast; ring
    have he2p : Complex.exp (2 * θ * Complex.I) = Complex.exp (θ * Complex.I) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he2m : Complex.exp (-(2 * θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he_inv : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hcp, hcm, he2p, he2m]
    have hc_eq : 2 * (t : ℂ) * c ^ 2 = -(2 * θ ^ 2 / (t : ℂ)) := by
      dsimp [c, θ]; push_cast; field_simp [htC]; ring_nf; simp [Complex.I_sq]
    rw [hc_eq]
    have hcomb :
        (1 / c - 1 / -(2 * θ ^ 2 / (t : ℂ)) -
            Complex.exp (θ * Complex.I) ^ 2 * (0 - 1 / -(2 * θ ^ 2 / (t : ℂ)))) +
          (Complex.exp (-(θ * Complex.I)) ^ 2 * (0 + 1 / -(2 * θ ^ 2 / (t : ℂ))) -
            (1 / c + 1 / -(2 * θ ^ 2 / (t : ℂ)))) =
        (t : ℂ) / (2 * θ ^ 2) * (2 - Complex.exp (θ * Complex.I) ^ 2 - Complex.exp (-(θ * Complex.I)) ^ 2) := by
      field_simp [hc, htC, hθ_ne]; ring
    simp only [add_zero, sub_zero, zero_div]
    rw [hcomb]
    have hsq_id : 2 - Complex.exp (θ * Complex.I) ^ 2 - Complex.exp (-(θ * Complex.I)) ^ 2 =
        -(Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I))) ^ 2 := by
      linear_combination -2 * he_inv
    rw [hsq_id]
    have hθ_eq : 2 * (Real.pi : ℂ) * (k : ℂ) * (t : ℂ) = θ := by dsimp [θ]; push_cast; ring
    rw [hθ_eq, neg_mul]
    field_simp [hθ_ne, htC]
    ring_nf
    simp [Complex.I_sq]
    ring

theorem periodicTriangle_fourier_hasSum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) (y : ℝ) :
    HasSum
      (fun k : ℤ => (periodicTriangleCoeff t k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      (periodicTriangle t y : ℂ) := by
  have hsum : Summable (fourierCoeff (periodicTriangleCircle t)) := by
    have hdom : Summable (fun k : ℤ => (if k = 0 then 2 * t else 0) +
        (1 / (2 * Real.pi ^ 2 * t)) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)) :=
      (summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [Finset.mem_singleton.not.mp hk])).add
        (summable_inv_int_sq.mul_left _)
    have hnorm : Summable (fun k : ℤ => ‖fourierCoeff (periodicTriangleCircle t) k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      rw [fourierCoeff_periodicTriangleCircle ht0 ht1 k, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (periodicTriangleCoeff_nonneg ht0 k)]
      by_cases hk : k = 0
      · subst hk; simp [periodicTriangleCoeff, realSinc]
      · simp only [hk, ite_false, zero_add, periodicTriangleCoeff]
        have harg_ne : 2 * Real.pi * (k : ℝ) * t ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) ht0.ne'
        have hsinc := realSinc_abs_le_inv harg_ne
        have hsq : realSinc (2 * Real.pi * (k : ℝ) * t) ^ 2 ≤ (1 / |2 * Real.pi * (k : ℝ) * t|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsinc 2
        calc
          2 * t * realSinc (2 * Real.pi * (k : ℝ) * t) ^ 2
            ≤ 2 * t * (1 / |2 * Real.pi * (k : ℝ) * t|) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 1 / (2 * Real.pi ^ 2 * t) * (1 / (k : ℝ) ^ 2) := by
              rw [div_pow, one_pow, sq_abs]
              field_simp [Real.pi_ne_zero, ht0.ne', Int.cast_ne_zero.mpr hk]
    exact hnorm.of_norm
  have hfs := hasSum_fourier_series_of_summable hsum
  have heval := hfs.map (ContinuousMap.evalCLM ℂ (y : UnitAddCircle)) (ContinuousMap.evalCLM ℂ _).continuous
  rw [ContinuousMap.evalCLM_apply, periodicTriangleCircle_apply] at heval
  refine heval.congr_fun (fun k => ?_)
  simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    fourierCoeff_periodicTriangleCircle ht0 ht1 k, fourier_coe_apply]
  congr 2; push_cast; ring

theorem periodicTriangleCoeff_hasSum_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    HasSum (periodicTriangleCoeff t) 1 := by
  have h0 := periodicTriangle_fourier_hasSum ht0 ht1 0
  have hre := h0.map Complex.reCLM Complex.reCLM.continuous
  simp only [Complex.reCLM_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re] at hre
  have hval : periodicTriangle t 0 = 1 := by simp [periodicTriangle, distToInt]
  rwa [hval] at hre

/-- Uniform grid average of `periodicTriangle t` is at most `4 t + 1 / r`. -/
theorem periodicTriangle_grid_avg_le {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht0 : 0 < t) :
    (1 / (r : ℝ)) * ∑ j : Fin r, periodicTriangle t ((j.val : ℝ) / r) ≤ 4 * t + 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  let K : ℕ := Nat.floor (2 * t * (r : ℝ))
  have hterm (j : Fin r) :
      periodicTriangle t ((j.val : ℝ) / r) ≤
        if j.val ≤ K ∨ r - j.val ≤ K then 1 else 0 := by
    have hle1 : periodicTriangle t ((j.val : ℝ) / r) ≤ 1 := by
      unfold periodicTriangle
      exact max_le (by norm_num) (by have := distToInt_nonneg ((j.val : ℝ) / r); linarith [div_nonneg this (by positivity : (0 : ℝ) ≤ 2 * t)])
    split_ifs with h
    · exact hle1
    · push Not at h
      have hK1 : 2 * t * (r : ℝ) < (j.val : ℝ) := by
        have h1 : K + 1 ≤ j.val := by omega
        have h2 : 2 * t * (r : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : ((K + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h1
        push_cast at h3; linarith
      have hK2 : 2 * t * (r : ℝ) < ((r - j.val : ℕ) : ℝ) := by
        have h1 : K + 1 ≤ r - j.val := by omega
        have h2 : 2 * t * (r : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : ((K + 1 : ℕ) : ℝ) ≤ ((r - j.val : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h3; linarith
      have hfr : Int.fract ((j.val : ℝ) / r) = (j.val : ℝ) / r :=
        Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hr_pos).mpr (by exact_mod_cast j.isLt)⟩
      have hd1 : 2 * t ≤ (j.val : ℝ) / r := (le_div_iff₀ hr_pos).mpr hK1.le
      have hd2 : 2 * t ≤ 1 - (j.val : ℝ) / r := by
        rw [Nat.cast_sub j.isLt.le] at hK2
        rw [le_sub_iff_add_le]
        have := (div_le_iff₀ hr_pos).mpr (by linarith : 2 * t * (r : ℝ) + (j.val : ℝ) ≤ 1 * (r : ℝ))
        linarith [show (2 * t * (r : ℝ) + (j.val : ℝ)) / (r : ℝ) = 2 * t + (j.val : ℝ) / (r : ℝ) by field_simp [hr_pos.ne']]
      have hdist : 2 * t ≤ distToInt ((j.val : ℝ) / r) := by
        unfold distToInt; rw [hfr]; exact le_min hd1 hd2
      have hdiv : 1 ≤ distToInt ((j.val : ℝ) / r) / (2 * t) := (one_le_div (by positivity)).mpr hdist
      unfold periodicTriangle
      exact max_le le_rfl (by linarith)
  have hsum_le : ∑ j : Fin r, periodicTriangle t ((j.val : ℝ) / r) ≤
      ∑ j : Fin r, (if j.val ≤ K ∨ r - j.val ≤ K then (1 : ℝ) else 0) :=
    sum_le_sum (fun j _ => hterm j)
  -- Count `j : Fin r` with `j ≤ K ∨ r - j ≤ K`: at most `2 * K + 1`
  have hcount : (∑ j : Fin r, if j.val ≤ K ∨ r - j.val ≤ K then (1 : ℝ) else 0) ≤ 2 * (K : ℝ) + 1 := by
    have hsplit : ∀ j : Fin r,
        (if j.val ≤ K ∨ r - j.val ≤ K then (1 : ℝ) else 0) ≤
          (if j.val ≤ K then 1 else 0) + (if 1 ≤ j.val ∧ r - j.val ≤ K then 1 else 0) := by
      intro j
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases h1 : j.val ≤ K <;> by_cases h2 : r - j.val ≤ K <;> simp [h1, h2, show 1 ≤ j.val by omega]
    refine (sum_le_sum (fun j _ => hsplit j)).trans ?_
    rw [sum_add_distrib]
    have h1 : (∑ j : Fin r, if j.val ≤ K then (1 : ℝ) else 0) ≤ (K : ℝ) + 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ K then (1 : ℝ) else 0)]
      have hcard : (∑ j ∈ range r, if j ≤ K then (1 : ℝ) else 0) = (((range r).filter (· ≤ K)).card : ℝ) := by
        simp [sum_boole]
      rw [hcard]
      have hsub : (range r).filter (· ≤ K) ⊆ range (K + 1) := by
        intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
      have hc := card_le_card hsub
      rw [card_range] at hc
      exact_mod_cast hc
    have h2 : (∑ j : Fin r, if 1 ≤ j.val ∧ r - j.val ≤ K then (1 : ℝ) else 0) ≤ (K : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if 1 ≤ j ∧ r - j ≤ K then (1 : ℝ) else 0)]
      have hcard : (∑ j ∈ range r, if 1 ≤ j ∧ r - j ≤ K then (1 : ℝ) else 0) =
          (((range r).filter (fun j => 1 ≤ j ∧ r - j ≤ K)).card : ℝ) := by
        simp [sum_boole]
      rw [hcard]
      have hinj : ((range r).filter (fun j => 1 ≤ j ∧ r - j ≤ K)).card ≤ (range K).card := by
        refine card_le_card_of_injOn (fun j => r - j - 1) ?_ ?_
        · intro j hj; simp only [mem_coe, mem_filter, mem_range] at hj ⊢; omega
        · intro a ha b hb hab
          simp only [mem_coe, mem_filter, mem_range] at ha hb
          dsimp only at hab; omega
      rw [card_range] at hinj
      exact_mod_cast hinj
    linarith
  have hK_le : (K : ℝ) ≤ 2 * t * (r : ℝ) := Nat.floor_le (by positivity)
  calc
    (1 / (r : ℝ)) * ∑ j : Fin r, periodicTriangle t ((j.val : ℝ) / r)
      ≤ (1 / (r : ℝ)) * (2 * (K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hcount) (by positivity)
    _ ≤ (1 / (r : ℝ)) * (2 * (2 * t * (r : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * t + 1 / (r : ℝ) := by field_simp [hr_pos.ne']; ring

end BoundedSumEntropy
