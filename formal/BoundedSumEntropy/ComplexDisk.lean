import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit bounds for the cosine normalization on a small complex disk -/

noncomputable section

open Complex

namespace BoundedSumEntropy

private theorem norm_multiply_half_I (z : ℂ) : ‖z/2*Complex.I‖ = ‖z‖/2 := by
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two, mul_one]

theorem cos_half_difference_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.cos (z/2)-1‖ ≤ ‖z‖^2/4 := by
  let x := z/2*Complex.I
  have hx := norm_multiply_half_I z
  have hx₁ : ‖x‖ ≤ 1 := by change ‖z/2*Complex.I‖ ≤ 1; rw [hx]; linarith
  have hnx : ‖-x‖ ≤ 1 := by simpa only [norm_neg] using hx₁
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hx₁
  have h₂ := Complex.norm_exp_sub_one_sub_id_le hnx
  rw [norm_neg] at h₂
  have he : Complex.cos (z/2)-1 = ((Complex.exp x-1-x)+(Complex.exp (-x)-1-(-x)))/2 := by
    unfold Complex.cos
    change (Complex.exp x+Complex.exp (-(z/2)*Complex.I))/2-1 = _
    rw [neg_mul]
    ring
  rw [he, norm_div, Complex.norm_two]
  have hb := (norm_add_le (Complex.exp x-1-x) (Complex.exp (-x)-1-(-x))).trans (add_le_add h₁ h₂)
  change _ ≤ ‖z/2*Complex.I‖^2+‖z/2*Complex.I‖^2 at hb
  rw [hx] at hb
  linarith

theorem sin_half_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖Complex.sin (z/2)‖ ≤ ‖z‖ := by
  let x := z/2*Complex.I
  have hx := norm_multiply_half_I z
  have hx₁ : ‖x‖ ≤ 1 := by change ‖z/2*Complex.I‖ ≤ 1; rw [hx]; linarith
  have hnx : ‖-x‖ ≤ 1 := by simpa only [norm_neg] using hx₁
  have h₁ := Complex.norm_exp_sub_one_le hx₁
  have h₂ := Complex.norm_exp_sub_one_le hnx
  rw [norm_neg] at h₂
  have he : Complex.sin (z/2) = ((Complex.exp (-x)-1)-(Complex.exp x-1))*Complex.I/2 := by
    unfold Complex.sin
    change (Complex.exp (-(z/2)*Complex.I)-Complex.exp x)*Complex.I/2 = _
    rw [neg_mul]
    ring
  rw [he, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  have hb := (norm_sub_le (Complex.exp (-x)-1) (Complex.exp x-1)).trans (add_le_add h₂ h₁)
  change _ ≤ 2*‖z/2*Complex.I‖+2*‖z/2*Complex.I‖ at hb
  rw [hx] at hb
  linarith

theorem cos_half_norm_bounds {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1/2:ℝ) ≤ ‖Complex.cos (z/2)‖ ∧ ‖Complex.cos (z/2)‖ ≤ 2 := by
  have h := cos_half_difference_bound hz
  have hs : ‖z‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hl := norm_sub_le (Complex.cos (z/2)) (Complex.cos (z/2)-1)
  rw [show Complex.cos (z/2)-(Complex.cos (z/2)-1)=(1:ℂ) by ring, norm_one] at hl
  have hu := norm_add_le (Complex.cos (z/2)-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at hu
  exact ⟨by linarith,by linarith⟩

theorem cos_half_sq_norm_lower {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1/4:ℝ) ≤ ‖Complex.cos (z/2)^2‖ := by
  rw [norm_pow]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (cos_half_norm_bounds hz).1 2
  norm_num at h
  exact h

theorem cos_half_sq_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1/2) : Complex.cos (z/2)^2 ≠ 0 := by
  intro he
  have h := cos_half_sq_norm_lower hz
  norm_num [he] at h

theorem inv_cos_half_sq_difference_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖(Complex.cos (z/2)^2)⁻¹-1‖ ≤ 4*‖z‖^2 := by
  let c := Complex.cos (z/2)
  have hc₂ : c^2 ≠ 0 := cos_half_sq_ne_zero hz
  have hplus : ‖c+(1:ℂ)‖ ≤ 4 := (norm_add_le c 1).trans (by
    rw [norm_one]; linarith [(cos_half_norm_bounds hz).2])
  have hdiff : ‖c^2-1‖ ≤ ‖z‖^2 := by
    rw [show c^2-1=(c-1)*(c+1) by ring,norm_mul]
    exact (mul_le_mul (cos_half_difference_bound hz) hplus (norm_nonneg _) (by positivity)).trans_eq (by ring)
  change ‖(c^2)⁻¹-1‖ ≤ _
  have hC : (c^2)⁻¹-1 = -(c^2-1)/(c^2) := by
    calc
      _ = 1/(c^2)-(c^2)/(c^2) := by rw [one_div, div_self hc₂]
      _ = _ := by rw [← sub_div, neg_sub]
  rw [hC, norm_div, norm_neg]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (cos_half_sq_norm_lower hz) (show 0 ≤ 4*‖z‖^2 by positivity)
  change _ ≤ _ * ‖c^2‖ at h
  linarith

end BoundedSumEntropy
