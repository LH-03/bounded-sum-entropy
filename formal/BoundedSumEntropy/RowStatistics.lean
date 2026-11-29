import BoundedSumEntropy.ShannonCandidate
import BoundedSumEntropy.GaussianEntropy

/-! # Residue rows and conditional variance -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

variable {ι κ : Type*} [Fintype κ]

def rowMass (p : ι → κ → ℝ) (i : ι) : ℝ := ∑ k, p i k

def rowConditional (p : ι → κ → ℝ) (i : ι) (k : κ) : ℝ := p i k / rowMass p i

theorem rowMass_nonneg {p : ι → κ → ℝ} (hp : ∀ i k, 0 ≤ p i k) (i : ι) : 0 ≤ rowMass p i :=
  sum_nonneg (fun k _ => hp i k)

theorem rowConditional_nonneg {p : ι → κ → ℝ} (hp : ∀ i k, 0 ≤ p i k) (i : ι) (k : κ) :
    0 ≤ rowConditional p i k := div_nonneg (hp i k) (rowMass_nonneg hp i)

theorem rowConditional_sum {p : ι → κ → ℝ} {i : ι} (hi : rowMass p i ≠ 0) :
    ∑ k, rowConditional p i k = 1 := by
  rw [show (∑ k, rowConditional p i k) = rowMass p i / rowMass p i by simp [rowConditional, ← sum_div, rowMass], div_self hi]

theorem row_zero {p : ι → κ → ℝ} (hp : ∀ i k, 0 ≤ p i k) {i : ι} (hi : rowMass p i = 0) (k : κ) :
    p i k = 0 := by
  have h : p i k ≤ rowMass p i := single_le_sum (fun j _ => hp i j) (mem_univ k)
  exact le_antisymm (hi ▸ h) (hp i k)

theorem row_mass_mul_conditional {p : ι → κ → ℝ} (hp : ∀ i k, 0 ≤ p i k) (i : ι) (k : κ) :
    rowMass p i * rowConditional p i k = p i k := by
  by_cases hi : rowMass p i = 0
  · rw [hi, zero_mul, row_zero hp hi]
  · rw [rowConditional, mul_div_cancel₀ _ hi]

variable [Fintype ι]

theorem entropy_rows {p : ι → κ → ℝ} (hp : ∀ i k, 0 ≤ p i k) :
    ∑ i, entropy (p i) = entropy (rowMass p) + ∑ i, rowMass p i * entropy (rowConditional p i) := by
  rw [entropy, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : rowMass p i = 0
  · simp [hi, entropy, row_zero hp hi]
  · have h := entropy_scale (rowConditional p i) (rowConditional_sum hi) (rowMass p i)
    simp_rw [row_mass_mul_conditional hp i] at h
    rw [h, add_comm]

def massMean (p f : κ → ℝ) : ℝ := ∑ k, p k * f k

def massVariance (p f : κ → ℝ) : ℝ := ∑ k, p k * (f k - massMean p f)^2

def averageConditionalVariance (p f : ι → κ → ℝ) : ℝ :=
  ∑ i, rowMass p i * massVariance (rowConditional p i) (f i)

def rowMean (p f : ι → κ → ℝ) (i : ι) : ℝ := massMean (rowConditional p i) (f i)

def jointMean (p f : ι → κ → ℝ) : ℝ := ∑ i, massMean (p i) (f i)

def jointVariance (p f : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ k, p i k * (f i k - jointMean p f)^2

private theorem massMean_shift (p f : κ → ℝ) (hp : ∑ k, p k = 1) (c : ℝ) :
    massMean p (fun k => f k+c) = massMean p f+c := by
  simp only [massMean, mul_add, sum_add_distrib, ← sum_mul, hp, one_mul]

theorem massVariance_shift (p f : κ → ℝ) (hp : ∑ k, p k = 1) (c : ℝ) :
    massVariance p (fun k => f k+c) = massVariance p f := by
  simp [massVariance, massMean_shift p f hp c, add_sub_add_right_eq_sub]

theorem averageConditionalVariance_shift (p f : ι → κ → ℝ) (c : ι → ℝ) :
    averageConditionalVariance p (fun i k => f i k+c i) = averageConditionalVariance p f := by
  unfold averageConditionalVariance
  apply sum_congr rfl
  intro i _
  by_cases hi : rowMass p i = 0
  · simp [hi]
  · rw [massVariance_shift _ _ (rowConditional_sum hi)]

theorem jointMean_rows (p f : ι → κ → ℝ) (hp : ∀ i k, 0 ≤ p i k) :
    jointMean p f = massMean (rowMass p) (rowMean p f) := by
  unfold jointMean massMean
  apply sum_congr rfl
  intro i _
  unfold rowMean massMean
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc, row_mass_mul_conditional hp]

private theorem centered_mass_mean_zero (q f : κ → ℝ) (hq : ∑ k, q k = 1) :
    ∑ k, q k * (f k-massMean q f) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul, massMean, sub_self]

theorem massVariance_recentering (q f : κ → ℝ) (hq : ∑ k, q k = 1) (c : ℝ) :
    ∑ k, q k * (f k-c)^2 = massVariance q f+(massMean q f-c)^2 := by
  let μ := massMean q f
  have h k : q k*(f k-c)^2 = q k*(f k-μ)^2 + 2*(μ-c)*(q k*(f k-μ)) + q k*(μ-c)^2 := by ring
  simp only [h, sum_add_distrib]
  have hcross : (∑ k, 2*(μ-c)*(q k*(f k-μ))) = 0 := by
    rw [← mul_sum]
    change _ * (∑ k, q k*(f k-massMean q f)) = 0
    rw [centered_mass_mean_zero q f hq, mul_zero]
  rw [hcross, add_zero, ← sum_mul, hq, one_mul]
  rfl

theorem jointVariance_total (p f : ι → κ → ℝ) (hp : ∀ i k, 0 ≤ p i k) :
    jointVariance p f = averageConditionalVariance p f + massVariance (rowMass p) (rowMean p f) := by
  unfold jointVariance averageConditionalVariance massVariance
  rw [← sum_add_distrib, jointMean_rows p f hp]
  apply sum_congr rfl
  intro i _
  by_cases hi : rowMass p i = 0
  · simp [hi, row_zero hp hi]
  · let μ := massMean (rowMass p) (rowMean p f)
    calc
      _ = rowMass p i * (∑ k, rowConditional p i k * (f i k-μ)^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [← mul_assoc, row_mass_mul_conditional hp]
      _ = _ := by
        rw [massVariance_recentering _ _ (rowConditional_sum hi), massVariance, mul_add]
        rfl

/-- Equation (8)'s Gaussian conditional entropy estimate before expressing the
residue entropy and conditional variance as deficits. -/
theorem entropy_rows_gaussian_bound {ι : Type*} [Fintype ι] (n m : ℕ) (hn : 1 ≤ n)
    (p : ι → Fin (m+1) → ℝ) (hp : ∀ i k, 0 ≤ p i k) (ht : ∑ i, rowMass p i = 1) :
    ∑ i, entropy (p i) ≤ entropy (rowMass p) +
      (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) +
      2/(n:ℝ)*averageConditionalVariance p (fun _ k => k.val) + 8/(n:ℝ)^2 := by
  let B := (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2)
  let C := (2:ℝ)/n
  let D := (8:ℝ)/(n:ℝ)^2
  let V (i : ι) := massVariance (rowConditional p i) (fun k => k.val)
  have hv (i : ι) : rowMass p i * entropy (rowConditional p i) ≤ rowMass p i * (B+C*V i+D) := by
    by_cases hi : rowMass p i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_left (entropy_integer_quadratic_bound n m hn _
        (rowConditional_nonneg hp i) (rowConditional_sum hi) (massMean (rowConditional p i) (fun k => k.val)))
        (rowMass_nonneg hp i)
  have hs := sum_le_sum (s := univ) (fun i _ => hv i)
  have he : (∑ i, rowMass p i * (B+C*V i+D)) = B+C*(∑ i, rowMass p i*V i)+D := by
    simp only [mul_add, sum_add_distrib]
    rw [show (∑ i, rowMass p i*(C*V i)) = C*(∑ i, rowMass p i*V i) by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring, ← sum_mul, ← sum_mul, ht, one_mul, one_mul]
  rw [he] at hs
  rw [entropy_rows hp]
  change entropy (rowMass p) + _ ≤ entropy (rowMass p)+B+C*(∑ i, rowMass p i*V i)+D
  linarith

end BoundedSumEntropy
