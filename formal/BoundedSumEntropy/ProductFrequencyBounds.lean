import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A product comparison when a residue Fourier coefficient is small -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def productFrequencyMoment (f a : ι → ℂ) : ℂ := ∑ i, a i*(∏ j ∈ univ.erase i, f j)

private theorem omit_product_le_coordinate (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    {i j : ι} (hij : i ≠ j) : ∏ k ∈ univ.erase j, ‖f k‖ ≤ ‖f i‖ := by
  rw [← mul_prod_erase (univ.erase j) (fun k => ‖f k‖) (mem_erase.mpr ⟨hij,mem_univ _⟩)]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => hf k))

private theorem frequency_moment_partial_bound (f a : ι → ℂ) (s : Finset ι) {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ i ∈ s, ∏ j ∈ univ.erase i, ‖f j‖ ≤ q) :
    ‖∑ i ∈ s, a i*(∏ j ∈ univ.erase i, f j)‖ ≤ (∑ i, ‖a i‖)*q := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i*(∏ j ∈ univ.erase i, f j)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖a i‖*q := by
      simp only [Complex.norm_mul, Complex.norm_prod]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _))
    _ = (∑ i ∈ s, ‖a i‖)*q := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)) hq

/-- The moment of a reflected product differs in norm by a controlled error as
its Fourier coefficient tends to zero. The isolated-coordinate argument also
covers products with zero factors. -/
theorem productFrequencyMoment_le (f g a b : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ ‖f i‖)
    (hb : ∀ i, ‖b i‖ ≤ ‖a i‖+‖f i‖/2) :
    ‖productFrequencyMoment g b‖ ≤ ‖productFrequencyMoment f a‖ +
      ((∑ i, ‖a i‖)+(∑ i, ‖b i‖)+1/2)*Real.sqrt (∏ i, ‖f i‖) := by
  let F := ∏ i, ‖f i‖
  let t := Real.sqrt F
  let A := ∑ i, ‖a i‖
  let B := ∑ i, ‖b i‖
  have hF₀ : 0 ≤ F := prod_nonneg (fun _ _ => norm_nonneg _)
  have hF₁ : F ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hF₁⟩
  have ht₂ : t^2 = F := Real.sq_sqrt hF₀
  have hFt : F ≤ t := by rw [← ht₂,pow_two]; exact mul_le_of_le_one_right ht₀ ht₁
  have hG (i : ι) : (∏ j ∈ univ.erase i, ‖g j‖) ≤ ∏ j ∈ univ.erase i, ‖f j‖ :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hg k)
  have hprod (i : ι) : ‖f i‖*(∏ j ∈ univ.erase i, ‖f j‖) = F :=
    mul_prod_erase univ (fun j => ‖f j‖) (mem_univ i)
  have hSum0 : 0 ≤ A := sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases h : ∃ i, ‖f i‖ ≤ t
  · obtain ⟨i,hi⟩ := h
    let u (j : ι) := a j*(∏ k ∈ univ.erase j, f k)
    let v (j : ι) := b j*(∏ k ∈ univ.erase j, g k)
    have hsmall (j : ι) (hj : j ∈ univ.erase i) : ∏ k ∈ univ.erase j, ‖f k‖ ≤ t :=
      (omit_product_le_coordinate f hf (Ne.symm (mem_erase.mp hj).1)).trans hi
    have hrestA : ‖∑ j ∈ univ.erase i, u j‖ ≤ A*t := frequency_moment_partial_bound f a _ ht₀ hsmall
    have hrestB : ‖∑ j ∈ univ.erase i, v j‖ ≤ B*t :=
      frequency_moment_partial_bound g b _ ht₀ (fun j hj => (hG j).trans (hsmall j hj))
    have hu : u i = productFrequencyMoment f a-(∑ j ∈ univ.erase i, u j) := by
      unfold productFrequencyMoment
      change _ = (∑ j, u j)-(∑ j ∈ univ.erase i, u j)
      rw [← add_sum_erase univ u (mem_univ i)]
      abel
    have hv : productFrequencyMoment g b = v i+(∑ j ∈ univ.erase i, v j) :=
      (add_sum_erase univ v (mem_univ i)).symm
    have hmain : ‖v i‖ ≤ ‖u i‖+F/2 := by
      simp only [u, v, Complex.norm_mul, Complex.norm_prod]
      calc
        _ ≤ (‖a i‖+‖f i‖/2)*(∏ j ∈ univ.erase i, ‖f j‖) :=
          mul_le_mul (hb i) (hG i) (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        _ = _ := by rw [add_mul, div_mul_eq_mul_div, hprod]
    have hpart := norm_sub_le (productFrequencyMoment f a) (∑ j ∈ univ.erase i, u j)
    rw [← hu] at hpart
    rw [hv]
    refine (norm_add_le _ _).trans ?_
    have hh := div_le_div_of_nonneg_right hFt (by norm_num : (0:ℝ) ≤ 2)
    change _ ≤ ‖productFrequencyMoment f a‖+(A+B+1/2)*t
    linarith
  · push Not at h
    have hsmall (i : ι) : ∏ j ∈ univ.erase i, ‖f j‖ ≤ t := by
      have hpos : 0 < ‖f i‖ := ht₀.trans_lt (h i)
      apply le_of_mul_le_mul_left _ hpos
      rw [hprod, ← ht₂, pow_two]
      exact mul_le_mul_of_nonneg_right (h i).le ht₀
    have hfull : ‖productFrequencyMoment g b‖ ≤ B*t :=
      frequency_moment_partial_bound g b univ ht₀ (fun i _ => (hG i).trans (hsmall i))
    change _ ≤ ‖productFrequencyMoment f a‖+(A+B+1/2)*t
    have hA : 0 ≤ A*t := mul_nonneg hSum0 ht₀
    linarith [norm_nonneg (productFrequencyMoment f a)]

end BoundedSumEntropy
