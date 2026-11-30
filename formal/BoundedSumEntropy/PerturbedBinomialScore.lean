import BoundedSumEntropy.BinomialScoreExpansion
import BoundedSumEntropy.ComparisonModel

/-!
# Section 5, Lemma 5.2: Perturbed binomial score near its center

This file proves equation (18) of the manuscript: for a random variable `D = c + ∑_{i=1}^M B_i`
consisting of `M` independent Bernoulli coins plus a deterministic integer shift `c`, supported
on `{0, …, d}` with `d ∈ {n - 1, n}`, `|E[D] - d/2| ≤ K_μ (1 + √r)`, `|Var(D) - d/4| ≤ K_V`,
and `|β - 1/2| ≤ K_β √r / n`, we have
  `E[-log b_{d,β}(D)] = G_n + (2 / n) * (Var(D) - n/4 + (E[D] - d β)^2) + O((1 + r)^2 / n^2)`
where `G_n = (1/2) * log (π * n / 2) + 1/2`.
-/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-- The Gaussian reference entropy `G_n = (1/2) log(π n / 2) + 1/2`. -/
def gaussianMain (n : ℕ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ) / 2) + 1 / 2

/-! ### 1. Moments of sums of independent Bernoulli coins -/

set_option maxHeartbeats 600000 in
/-- Exact 1st, 2nd, 3rd, 4th, and 6th centered moment bounds for `coinProd b`. -/
theorem coinProd_centered_moments {M : ℕ} (b : Fin M → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    let P := coinProd b
    let μ := ∑ i, b i
    let V := ∑ i, b i * (1 - b i)
    (∑ k ∈ range (M + 1), P.coeff k * ((k : ℝ) - μ)) = 0 ∧
    (∑ k ∈ range (M + 1), P.coeff k * ((k : ℝ) - μ) ^ 2) = V ∧
    |∑ k ∈ range (M + 1), P.coeff k * ((k : ℝ) - μ) ^ 3| ≤ (M : ℝ) ∧
    |(∑ k ∈ range (M + 1), P.coeff k * ((k : ℝ) - μ) ^ 4) - 3 * V ^ 2| ≤ 2 * (M : ℝ) ∧
    (∑ k ∈ range (M + 1), P.coeff k * ((k : ℝ) - μ) ^ 6) ≤ 60 * ((M : ℝ) ^ 3 + 1) := by
  induction M with
  | zero =>
    simp [coinProd]
  | succ M ih =>
    let b' : Fin M → ℝ := fun i => b i.succ
    let a : ℝ := b 0
    have ha : 0 ≤ a ∧ a ≤ 1 := hb 0
    have hb' : ∀ i, 0 ≤ b' i ∧ b' i ≤ 1 := fun i => hb i.succ
    obtain ⟨h1, h2, h3, h4, h6⟩ := ih b' hb'
    let P' := coinProd b'
    have hP'_law : IsLaw M P' := coinProd_isLaw hb'
    let μ' := ∑ i : Fin M, b' i
    let V' := ∑ i : Fin M, b' i * (1 - b' i)
    have hP_eq : coinProd b = coinPoly a * P' := by
      unfold coinProd; rw [Fin.prod_univ_succ]; rfl
    have hμ_eq : (∑ i : Fin (M + 1), b i) = a + μ' := by
      rw [Fin.sum_univ_succ]
    have hV_eq : (∑ i : Fin (M + 1), b i * (1 - b i)) = a * (1 - a) + V' := by
      rw [Fin.sum_univ_succ]
    -- Expectation of any function `f` under `coinPoly a * P'`
    have hexp (f : ℕ → ℝ) :
        (∑ k ∈ range (M + 1 + 1), (coinPoly a * P').coeff k * f k) =
        (1 - a) * (∑ k ∈ range (M + 1), P'.coeff k * f k) +
          a * (∑ k ∈ range (M + 1), P'.coeff k * f (k + 1)) := by
      have hcoeff (k : ℕ) : (coinPoly a * P').coeff k =
          (1 - a) * P'.coeff k + a * (if k = 0 then 0 else P'.coeff (k - 1)) := by
        rw [coinPoly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
        cases k <;> simp
      simp_rw [hcoeff, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      congr 1
      · rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (hP'_law.degree_le.trans_lt (Nat.lt_succ_self M)),
          zero_mul, add_zero]
      · rw [sum_range_succ']
        simp
    -- Single centered Bernoulli variable `Z` taking `-a` w.p. `1-a` and `1-a` w.p. `a`
    have hz1 : (1 - a) * (-a) + a * (1 - a) = 0 := by ring
    have hz2 : (1 - a) * (-a) ^ 2 + a * (1 - a) ^ 2 = a * (1 - a) := by ring
    have hz3_abs : |(1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3| ≤ 1 := by
      have hle : |(1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3| ≤ (1 - a) * |-a| ^ 3 + a * |1 - a| ^ 3 :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [ha.2])])
          (by rw [abs_mul, abs_pow, abs_of_nonneg ha.1]))
      have ha3 : |-a| ^ 3 ≤ 1 := by
        rw [abs_neg, abs_of_nonneg ha.1]
        have := pow_le_pow_left₀ ha.1 ha.2 3; simpa using this
      have hb3 : |1 - a| ^ 3 ≤ 1 := by
        rw [abs_of_nonneg (by linarith [ha.2])]
        have := pow_le_pow_left₀ (by linarith [ha.2]) (by linarith [ha.1] : 1 - a ≤ 1) 3
        simpa using this
      nlinarith [ha.1, ha.2]
    have hz4_nn : 0 ≤ (1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4 :=
      add_nonneg (mul_nonneg (by linarith [ha.2]) (by positivity)) (mul_nonneg ha.1 (by positivity))
    have hz4_le : (1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4 ≤ 1 := by
      have ha4 : (-a) ^ 4 ≤ 1 := by
        rw [show (-a) ^ 4 = a ^ 4 by ring]
        have := pow_le_pow_left₀ ha.1 ha.2 4; simpa using this
      have hb4 : (1 - a) ^ 4 ≤ 1 := by
        have := pow_le_pow_left₀ (by linarith [ha.2]) (by linarith [ha.1] : 1 - a ≤ 1) 4
        simpa using this
      nlinarith [ha.1, ha.2]
    have hz6_le : (1 - a) * (-a) ^ 6 + a * (1 - a) ^ 6 ≤ 1 := by
      have ha6 : (-a) ^ 6 ≤ 1 := by
        rw [show (-a) ^ 6 = a ^ 6 by ring]
        have := pow_le_pow_left₀ ha.1 ha.2 6; simpa using this
      have hb6 : (1 - a) ^ 6 ≤ 1 := by
        have := pow_le_pow_left₀ (by linarith [ha.2]) (by linarith [ha.1] : 1 - a ≤ 1) 6
        simpa using this
      nlinarith [ha.1, ha.2]
    have hva_le : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have hva_nn : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (by linarith [ha.2])
    have hV'_nn : 0 ≤ V' := sum_nonneg fun i _ => mul_nonneg (hb' i).1 (by linarith [(hb' i).2])
    have hV'_le : V' ≤ (M : ℝ) / 4 := by
      calc V' ≤ ∑ _i : Fin M, (1 / 4 : ℝ) :=
             sum_le_sum fun i _ => by nlinarith [sq_nonneg (b' i - 1 / 2)]
           _ = (M : ℝ) / 4 := by simp [div_eq_mul_inv]
    -- Helper: for any `m : ℕ`, expand `E[(Y' + Z)^m]` via binomial expansion in `Z`
    have hstep1 : (∑ k ∈ range (M + 1 + 1), (coinProd b).coeff k * ((k : ℝ) - (a + μ'))) = 0 := by
      rw [hP_eq, hexp]
      have hs0 : (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - (a + μ'))) =
          (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ')) + (-a) * (∑ k ∈ range (M + 1), P'.coeff k) := by
        rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
      have hs1 : (∑ k ∈ range (M + 1), P'.coeff k * (((k + 1 : ℕ) : ℝ) - (a + μ'))) =
          (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ')) + (1 - a) * (∑ k ∈ range (M + 1), P'.coeff k) := by
        rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; push_cast; ring
      rw [hs0, hs1, h1, hP'_law.sum_coeff]; ring
    have hstep2 : (∑ k ∈ range (M + 1 + 1), (coinProd b).coeff k * ((k : ℝ) - (a + μ')) ^ 2) =
        a * (1 - a) + V' := by
      rw [hP_eq, hexp]
      have hs (z : ℝ) : (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + z) ^ 2) =
          V' + 2 * z * 0 + z ^ 2 * 1 := by
        have hpt (k : ℕ) : P'.coeff k * (((k : ℝ) - μ') + z) ^ 2 =
            P'.coeff k * ((k : ℝ) - μ') ^ 2 + (2 * z) * (P'.coeff k * ((k : ℝ) - μ')) +
              z ^ 2 * P'.coeff k := by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [h2, h1, hP'_law.sum_coeff]
      have h0' : (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - (a + μ')) ^ 2) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (-a)) ^ 2) := by
        apply sum_congr rfl; intro k _; ring
      have h1' : (∑ k ∈ range (M + 1), P'.coeff k * (((k + 1 : ℕ) : ℝ) - (a + μ')) ^ 2) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (1 - a)) ^ 2) := by
        apply sum_congr rfl; intro k _; push_cast; ring
      rw [h0', h1', hs (-a), hs (1 - a)]; ring
    have hstep3 : |∑ k ∈ range (M + 1 + 1), (coinProd b).coeff k * ((k : ℝ) - (a + μ')) ^ 3| ≤
        ((M + 1 : ℕ) : ℝ) := by
      rw [hP_eq, hexp]
      let m3 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 3
      have hs (z : ℝ) : (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + z) ^ 3) =
          m3 + 3 * z * V' + 3 * z ^ 2 * 0 + z ^ 3 * 1 := by
        have hpt (k : ℕ) : P'.coeff k * (((k : ℝ) - μ') + z) ^ 3 =
            P'.coeff k * ((k : ℝ) - μ') ^ 3 + (3 * z) * (P'.coeff k * ((k : ℝ) - μ') ^ 2) +
              (3 * z ^ 2) * (P'.coeff k * ((k : ℝ) - μ')) + z ^ 3 * P'.coeff k := by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [h2, h1, hP'_law.sum_coeff]
      have h0' : (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - (a + μ')) ^ 3) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (-a)) ^ 3) := by
        apply sum_congr rfl; intro k _; ring
      have h1' : (∑ k ∈ range (M + 1), P'.coeff k * (((k + 1 : ℕ) : ℝ) - (a + μ')) ^ 3) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (1 - a)) ^ 3) := by
        apply sum_congr rfl; intro k _; push_cast; ring
      rw [h0', h1', hs (-a), hs (1 - a)]
      have hcomb : (1 - a) * (m3 + 3 * -a * V' + 3 * (-a) ^ 2 * 0 + (-a) ^ 3 * 1) +
          a * (m3 + 3 * (1 - a) * V' + 3 * (1 - a) ^ 2 * 0 + (1 - a) ^ 3 * 1) =
          m3 + ((1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3) := by ring
      rw [hcomb]
      calc |m3 + ((1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3)|
          ≤ |m3| + |(1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3| := abs_add_le _ _
        _ ≤ (M : ℝ) + 1 := add_le_add h3 hz3_abs
        _ = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    have hstep4 : |(∑ k ∈ range (M + 1 + 1), (coinProd b).coeff k * ((k : ℝ) - (a + μ')) ^ 4) -
        3 * (a * (1 - a) + V') ^ 2| ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
      rw [hP_eq, hexp]
      let m4 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 4
      let m3 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 3
      have hs (z : ℝ) : (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + z) ^ 4) =
          m4 + 4 * z * m3 + 6 * z ^ 2 * V' + 4 * z ^ 3 * 0 + z ^ 4 * 1 := by
        have hpt (k : ℕ) : P'.coeff k * (((k : ℝ) - μ') + z) ^ 4 =
            P'.coeff k * ((k : ℝ) - μ') ^ 4 + (4 * z) * (P'.coeff k * ((k : ℝ) - μ') ^ 3) +
              (6 * z ^ 2) * (P'.coeff k * ((k : ℝ) - μ') ^ 2) +
              (4 * z ^ 3) * (P'.coeff k * ((k : ℝ) - μ')) + z ^ 4 * P'.coeff k := by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [h2, h1, hP'_law.sum_coeff]
      have h0' : (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - (a + μ')) ^ 4) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (-a)) ^ 4) := by
        apply sum_congr rfl; intro k _; ring
      have h1' : (∑ k ∈ range (M + 1), P'.coeff k * (((k + 1 : ℕ) : ℝ) - (a + μ')) ^ 4) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (1 - a)) ^ 4) := by
        apply sum_congr rfl; intro k _; push_cast; ring
      rw [h0', h1', hs (-a), hs (1 - a)]
      have hcomb : (1 - a) * (m4 + 4 * -a * m3 + 6 * (-a) ^ 2 * V' + 4 * (-a) ^ 3 * 0 + (-a) ^ 4 * 1) +
          a * (m4 + 4 * (1 - a) * m3 + 6 * (1 - a) ^ 2 * V' + 4 * (1 - a) ^ 3 * 0 + (1 - a) ^ 4 * 1) -
          3 * (a * (1 - a) + V') ^ 2 =
          (m4 - 3 * V' ^ 2) + (((1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4) - 3 * (a * (1 - a)) ^ 2) := by ring
      rw [hcomb]
      have hrem : |((1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4) - 3 * (a * (1 - a)) ^ 2| ≤ 2 := by
        rw [abs_le]
        have hsq : (a * (1 - a)) ^ 2 ≤ 1 / 16 := by nlinarith
        exact ⟨by linarith, by linarith⟩
      calc
        _ ≤ |m4 - 3 * V' ^ 2| + |((1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4) - 3 * (a * (1 - a)) ^ 2| :=
          abs_add_le _ _
        _ ≤ 2 * (M : ℝ) + 2 := add_le_add h4 hrem
        _ = 2 * ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    have hstep6 : (∑ k ∈ range (M + 1 + 1), (coinProd b).coeff k * ((k : ℝ) - (a + μ')) ^ 6) ≤
        60 * (((M + 1 : ℕ) : ℝ) ^ 3 + 1) := by
      rw [hP_eq, hexp]
      let m6 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 6
      let m5 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 5
      let m4 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 4
      let m3 := ∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - μ') ^ 3
      have hs (z : ℝ) : (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + z) ^ 6) =
          m6 + 6 * z * m5 + 15 * z ^ 2 * m4 + 20 * z ^ 3 * m3 + 15 * z ^ 4 * V' + 6 * z ^ 5 * 0 + z ^ 6 * 1 := by
        have hpt (k : ℕ) : P'.coeff k * (((k : ℝ) - μ') + z) ^ 6 =
            P'.coeff k * ((k : ℝ) - μ') ^ 6 + (6 * z) * (P'.coeff k * ((k : ℝ) - μ') ^ 5) +
              (15 * z ^ 2) * (P'.coeff k * ((k : ℝ) - μ') ^ 4) +
              (20 * z ^ 3) * (P'.coeff k * ((k : ℝ) - μ') ^ 3) +
              (15 * z ^ 4) * (P'.coeff k * ((k : ℝ) - μ') ^ 2) +
              (6 * z ^ 5) * (P'.coeff k * ((k : ℝ) - μ')) + z ^ 6 * P'.coeff k := by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [h2, h1, hP'_law.sum_coeff]
      have h0' : (∑ k ∈ range (M + 1), P'.coeff k * ((k : ℝ) - (a + μ')) ^ 6) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (-a)) ^ 6) := by
        apply sum_congr rfl; intro k _; ring
      have h1' : (∑ k ∈ range (M + 1), P'.coeff k * (((k + 1 : ℕ) : ℝ) - (a + μ')) ^ 6) =
          (∑ k ∈ range (M + 1), P'.coeff k * (((k : ℝ) - μ') + (1 - a)) ^ 6) := by
        apply sum_congr rfl; intro k _; push_cast; ring
      rw [h0', h1', hs (-a), hs (1 - a)]
      have hcomb :
          (1 - a) * (m6 + 6 * -a * m5 + 15 * (-a) ^ 2 * m4 + 20 * (-a) ^ 3 * m3 +
              15 * (-a) ^ 4 * V' + 6 * (-a) ^ 5 * 0 + (-a) ^ 6 * 1) +
          a * (m6 + 6 * (1 - a) * m5 + 15 * (1 - a) ^ 2 * m4 + 20 * (1 - a) ^ 3 * m3 +
              15 * (1 - a) ^ 4 * V' + 6 * (1 - a) ^ 5 * 0 + (1 - a) ^ 6 * 1) =
          m6 + 15 * (a * (1 - a)) * m4 +
            20 * ((1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3) * m3 +
            15 * ((1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4) * V' +
            ((1 - a) * (-a) ^ 6 + a * (1 - a) ^ 6) := by ring
      rw [hcomb]
      have hm4_le : m4 ≤ 3 * V' ^ 2 + 2 * (M : ℝ) := by linarith [(abs_le.mp h4).2]
      have hm4_nn : 0 ≤ m4 := sum_nonneg fun k _ => mul_nonneg (hP'_law.nonneg k) (by positivity)
      have hV'2_le : V' ^ 2 ≤ (M : ℝ) ^ 2 / 16 := by nlinarith
      have hterm1 : 15 * (a * (1 - a)) * m4 ≤ 15 / 4 * (3 * (M : ℝ) ^ 2 / 16 + 2 * (M : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) hm4_nn (by norm_num)
      have hterm2 : 20 * ((1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3) * m3 ≤ 20 * (M : ℝ) := by
        have hprod : |((1 - a) * (-a) ^ 3 + a * (1 - a) ^ 3) * m3| ≤ 1 * (M : ℝ) := by
          rw [abs_mul]; exact mul_le_mul hz3_abs h3 (abs_nonneg _) (by norm_num)
        linarith [(abs_le.mp hprod).2]
      have hterm3 : 15 * ((1 - a) * (-a) ^ 4 + a * (1 - a) ^ 4) * V' ≤ 15 * ((M : ℝ) / 4) :=
        mul_le_mul (by linarith) hV'_le hV'_nn (by norm_num)
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hcube : 60 * ((M : ℝ) ^ 3 + 1) + 15 / 4 * (3 * (M : ℝ) ^ 2 / 16 + 2 * (M : ℝ)) +
          20 * (M : ℝ) + 15 * ((M : ℝ) / 4) + 1 ≤ 60 * (((M + 1 : ℕ) : ℝ) ^ 3 + 1) := by
        push_cast
        have hdiff : 60 * (((M : ℝ) + 1) ^ 3 + 1) -
            (60 * ((M : ℝ) ^ 3 + 1) + 15 / 4 * (3 * (M : ℝ) ^ 2 / 16 + 2 * (M : ℝ)) +
              20 * (M : ℝ) + 15 * ((M : ℝ) / 4) + 1) =
            (180 - 45 / 64) * (M : ℝ) ^ 2 + (180 - 31.25) * (M : ℝ) + 59 := by ring
        nlinarith [sq_nonneg (M : ℝ)]
      linarith
    exact ⟨by rw [hμ_eq]; exact hstep1, by rw [hμ_eq, hV_eq]; exact hstep2,
      by rw [hμ_eq]; exact hstep3, by rw [hμ_eq, hV_eq]; exact hstep4,
      by rw [hμ_eq]; exact hstep6⟩

/-! ### 2. Elementary log-bias Taylor bounds -/

private theorem log_one_sub_sq_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |-Real.log (1 - u ^ 2) - u ^ 2| ≤ 2 * u ^ 4 := by
  have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 4 := ⟨sq_nonneg u, by nlinarith [(abs_le.mp hu).1, (abs_le.mp hu).2]⟩
  have h := Real.abs_log_sub_add_sum_range_le (x := u ^ 2) (by rw [abs_of_nonneg hu2.1]; linarith) 1
  simp only [sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at h
  -- `|log (1 - u^2) + u^2| ≤ |u^2|^2 / (1 - |u^2|)`
  have hrew : -Real.log (1 - u ^ 2) - u ^ 2 = -(u ^ 2 + Real.log (1 - u ^ 2)) := by ring
  rw [hrew, abs_neg]
  refine h.trans ?_
  rw [abs_of_nonneg hu2.1, show (u ^ 2) ^ 2 = u ^ 4 by ring, div_le_iff₀ (by linarith)]
  nlinarith [show 0 ≤ u ^ 4 by positivity]

private theorem log_ratio_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log ((1 + u) / (1 - u)) - 2 * u| ≤ 4 * |u| ^ 3 := by
  have h1p : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have h1m : 0 < 1 - u := by linarith [(abs_le.mp hu).2]
  rw [Real.log_div h1p.ne' h1m.ne']
  have hp := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  have hm := Real.abs_log_sub_add_sum_range_le (x := u) (by linarith) 2
  have hp' : (∑ i ∈ range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) = -u + u ^ 2 / 2 := by
    norm_num [sum_range_succ]
  have hm' : (∑ i ∈ range 2, u ^ (i + 1) / ((i : ℝ) + 1)) = u + u ^ 2 / 2 := by
    norm_num [sum_range_succ]
  rw [hp', sub_neg_eq_add, abs_neg] at hp
  rw [hm'] at hm
  have hrew : Real.log (1 + u) - Real.log (1 - u) - 2 * u =
      ((-u + u ^ 2 / 2) + Real.log (1 + u)) - ((u + u ^ 2 / 2) + Real.log (1 - u)) := by ring
  rw [hrew]
  calc
    _ ≤ |(-u + u ^ 2 / 2) + Real.log (1 + u)| + |(u + u ^ 2 / 2) + Real.log (1 - u)| := abs_sub _ _
    _ ≤ |u| ^ 3 / (1 - |u|) + |u| ^ 3 / (1 - |u|) := add_le_add hp hm
    _ = 2 * |u| ^ 3 / (1 - |u|) := by ring
    _ ≤ 4 * |u| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (abs_nonneg u) 3]

/-! ### 3. Main Theorem: Lemma 5.2 (equation (18)) -/

private theorem perturbed_score_dn_replace
    {n d r : ℕ} (hn : 16 ≤ n) (hd : d = n ∨ d = n - 1) (hr : 1 ≤ r)
    {V μ β K_μ K_V K_β : ℝ} (hKμ : 0 ≤ K_μ) (hKV : 0 ≤ K_V) (hKβ : 0 ≤ K_β)
    (hβ_bound : |β - 1 / 2| ≤ K_β * Real.sqrt r / (n : ℝ))
    (hμ_bound : |μ - (d : ℝ) / 2| ≤ K_μ * (1 + Real.sqrt r))
    (hV_bound : |V - (d : ℝ) / 4| ≤ K_V) :
    let K_all : ℝ := 1 + K_μ ^ 6 + K_V ^ 2 + K_β ^ 4
    |((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * V / (d : ℝ) +
        2 * (μ - (d : ℝ) * β) ^ 2 / (d : ℝ)) -
      (gaussianMain n + (2 / (n : ℝ)) * (V - (n : ℝ) / 4 + (μ - (d : ℝ) * β) ^ 2))| ≤
      (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  dsimp only
  let K_all : ℝ := 1 + K_μ ^ 6 + K_V ^ 2 + K_β ^ 4
  have hKall_pos : 1 ≤ K_all := by
    dsimp [K_all]; linarith only [show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1r_ge1 : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
  have h1r_le_sq : 1 + (r : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith only [h1r_ge1]
  have h1_le_1r2 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith only [h1r_ge1]
  rcases hd with rfl | rfl
  · unfold gaussianMain
    have hd_posR : (0 : ℝ) < (d : ℝ) := by positivity
    have hzero : (1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * V / (d : ℝ) +
        2 * (μ - (d : ℝ) * β) ^ 2 / (d : ℝ) -
        ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 1 / 2 +
          2 / (d : ℝ) * (V - (d : ℝ) / 4 + (μ - (d : ℝ) * β) ^ 2)) = 0 := by
      field_simp [hd_posR.ne']; ring
    rw [hzero, abs_zero]; positivity
  · have hdn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rfl
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_posR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [hdn_cast]; linarith
    have hd_ge_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by rw [hdn_cast]; linarith
    have hd_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hdn_cast]; linarith
    have hlog_diff : |(1 / 2 : ℝ) * Real.log (Real.pi * ((n - 1 : ℕ) : ℝ) / 2) -
        (1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ) / 2) + 1 / (2 * (n : ℝ))| ≤ 1 / (n : ℝ) ^ 2 := by
      have hsub : Real.log (Real.pi * ((n - 1 : ℕ) : ℝ) / 2) - Real.log (Real.pi * (n : ℝ) / 2) =
          Real.log (1 - 1 / (n : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity), hdn_cast]
        congr 1; field_simp [Real.pi_pos.ne', hn_pos.ne']
      have hrew : (1 / 2 : ℝ) * Real.log (Real.pi * ((n - 1 : ℕ) : ℝ) / 2) -
          (1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ) / 2) + 1 / (2 * (n : ℝ)) =
          (1 / 2 : ℝ) * (1 / (n : ℝ) + Real.log (1 - 1 / (n : ℝ))) := by
        rw [← mul_sub, hsub]; ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1n : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
      have ht := Real.abs_log_sub_add_sum_range_le (x := 1 / (n : ℝ))
        (by rw [abs_of_nonneg (by positivity)]; linarith) 1
      simp only [sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))] at ht
      have hle : (1 / (n : ℝ)) ^ 2 / (1 - 1 / (n : ℝ)) ≤ 2 / (n : ℝ) ^ 2 := by
        rw [div_pow, one_pow, div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
        have h12 : (1 : ℝ) ≤ 2 * (1 - 1 / (n : ℝ)) := by linarith only [h1n]
        calc 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ) ^ 2) * 1 := (mul_one _).symm
          _ ≤ (1 / (n : ℝ) ^ 2) * (2 * (1 - 1 / (n : ℝ))) := mul_le_mul_of_nonneg_left h12 hnn
          _ = 2 / (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) := by ring
      rw [show (1 + 1 : ℕ) = 2 by rfl] at ht
      have h2eq : (2 : ℝ) / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
      linarith only [ht, hle, h2eq]
    have hV_diff : |2 * V / ((n - 1 : ℕ) : ℝ) - (1 / 2 + 2 / (n : ℝ) * (V - (n : ℝ) / 4)) - 1 / (2 * (n : ℝ))| ≤
        (4 * K_V + 1) / (n : ℝ) ^ 2 := by
      have hrew : 2 * V / ((n - 1 : ℕ) : ℝ) - (1 / 2 + 2 / (n : ℝ) * (V - (n : ℝ) / 4)) - 1 / (2 * (n : ℝ)) =
          (2 * (V - ((n - 1 : ℕ) : ℝ) / 4)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
        rw [hdn_cast]; field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hrew, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (mul_pos hn_pos hd_posR)]
      calc 2 * |V - ((n - 1 : ℕ) : ℝ) / 4| / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
          ≤ (2 * K_V) / ((n : ℝ) * ((n : ℝ) / 2)) := by
            apply div_le_div₀ (by positivity) (by linarith only [hV_bound]) (by positivity)
            exact mul_le_mul_of_nonneg_left hd_ge_half hn_pos.le
        _ = (4 * K_V) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
        _ ≤ (4 * K_V + 1) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmean_sq : (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 ≤ 10 * K_all * (1 + (r : ℝ)) := by
      let Δ := μ - ((n - 1 : ℕ) : ℝ) / 2
      let θ := β - 1 / 2
      have hsub : μ - ((n - 1 : ℕ) : ℝ) * β = Δ - ((n - 1 : ℕ) : ℝ) * θ := by dsimp [Δ, θ]; ring
      rw [hsub]
      have hsq2 : (Δ - ((n - 1 : ℕ) : ℝ) * θ) ^ 2 ≤ 2 * Δ ^ 2 + 2 * (((n - 1 : ℕ) : ℝ) * θ) ^ 2 := by
        nlinarith only [sq_nonneg (Δ + ((n - 1 : ℕ) : ℝ) * θ)]
      have hsq_r : 1 + Real.sqrt r ≤ 2 * Real.sqrt (1 + (r : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (r : ℝ)) := Real.one_le_sqrt.mpr h1r_ge1
        have h2 : Real.sqrt r ≤ Real.sqrt (1 + (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        linarith only [h1, h2]
      have hΔ_sq : Δ ^ 2 ≤ 4 * K_μ ^ 2 * (1 + (r : ℝ)) := by
        have h1 : |Δ| ≤ 2 * K_μ * Real.sqrt (1 + (r : ℝ)) := hμ_bound.trans (by nlinarith only [hsq_r, hKμ])
        have h2 := pow_le_pow_left₀ (abs_nonneg Δ) h1 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2; linarith only [h2]
      have hθ_sq : θ ^ 2 ≤ K_β ^ 2 * (1 + (r : ℝ)) / (n : ℝ) ^ 2 := by
        have h1 : |θ| ≤ K_β * Real.sqrt (1 + (r : ℝ)) / (n : ℝ) :=
          hβ_bound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hKβ) hn_pos.le)
        have h2 := pow_le_pow_left₀ (abs_nonneg θ) h1 2
        rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2; exact h2
      have h2 : (((n - 1 : ℕ) : ℝ) * θ) ^ 2 ≤ K_β ^ 2 * (1 + (r : ℝ)) := by
        rw [mul_pow]
        calc ((n - 1 : ℕ) : ℝ) ^ 2 * θ ^ 2 ≤ (n : ℝ) ^ 2 * (K_β ^ 2 * (1 + (r : ℝ)) / (n : ℝ) ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hd_posR.le hd_le_n 2) hθ_sq (sq_nonneg _) (sq_nonneg _)
          _ = K_β ^ 2 * (1 + (r : ℝ)) := by field_simp [hn_pos.ne']
      have hKμ2 : K_μ ^ 2 ≤ K_all := by
        dsimp [K_all]
        by_cases h : K_μ ≤ 1
        · nlinarith only [h, hKμ, show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
        · have h1 : 1 ≤ K_μ ^ 2 := by nlinarith only [h, hKμ]
          have : K_μ ^ 2 ≤ K_μ ^ 6 := by
            calc K_μ ^ 2 = K_μ ^ 2 * 1 := (mul_one _).symm
              _ ≤ K_μ ^ 2 * (K_μ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (sq_nonneg _)
              _ = K_μ ^ 6 := by ring
          linarith only [this, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
      have hKβ2 : K_β ^ 2 ≤ K_all := by
        dsimp [K_all]; nlinarith only [sq_nonneg (K_β ^ 2 - 1), show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V]
      nlinarith only [hsq2, hΔ_sq, h2, hKμ2, hKβ2, h1r_ge1]
    have hM_diff : |2 * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 / ((n - 1 : ℕ) : ℝ) -
        2 / (n : ℝ) * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2| ≤
        (40 * K_all) * ((1 + (r : ℝ)) / (n : ℝ) ^ 2) := by
      have hrew : 2 * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 / ((n - 1 : ℕ) : ℝ) -
          2 / (n : ℝ) * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 =
          2 * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
        rw [hdn_cast]; field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hrew, abs_of_nonneg (by positivity)]
      calc _ ≤ (2 * (10 * K_all * (1 + (r : ℝ)))) / ((n : ℝ) * ((n : ℝ) / 2)) := by
            apply div_le_div₀ (by positivity) (by linarith only [hmean_sq]) (by positivity)
            exact mul_le_mul_of_nonneg_left hd_ge_half hn_pos.le
        _ = (40 * K_all) * ((1 + (r : ℝ)) / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
    unfold gaussianMain
    have hsplit : ((1 / 2 : ℝ) * Real.log (Real.pi * ((n - 1 : ℕ) : ℝ) / 2) + 2 * V / ((n - 1 : ℕ) : ℝ) +
        2 * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 / ((n - 1 : ℕ) : ℝ)) -
        ((1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ) / 2) + 1 / 2 +
          2 / (n : ℝ) * (V - (n : ℝ) / 4 + (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2)) =
        ((1 / 2 : ℝ) * Real.log (Real.pi * ((n - 1 : ℕ) : ℝ) / 2) -
          (1 / 2 : ℝ) * Real.log (Real.pi * (n : ℝ) / 2) + 1 / (2 * (n : ℝ))) +
        (2 * V / ((n - 1 : ℕ) : ℝ) - (1 / 2 + 2 / (n : ℝ) * (V - (n : ℝ) / 4)) - 1 / (2 * (n : ℝ))) +
        (2 * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2 / ((n - 1 : ℕ) : ℝ) -
          2 / (n : ℝ) * (μ - ((n - 1 : ℕ) : ℝ) * β) ^ 2) := by ring
    rw [hsplit]
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hKV_all : K_V ≤ K_all := by
      dsimp [K_all]; nlinarith only [sq_nonneg (K_V - 1), show 0 ≤ K_μ ^ 6 by positivity, show 0 ≤ K_β ^ 4 by positivity]
    have h1_le_n : 1 / (n : ℝ) ^ 2 ≤ K_all * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      calc 1 / (n : ℝ) ^ 2 = 1 * (1 / (n : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ K_all * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul hKall_pos (div_le_div_of_nonneg_right h1_le_1r2 (sq_nonneg _)) (by positivity) (by positivity)
    have h2_le_n : (4 * K_V + 1) / (n : ℝ) ^ 2 ≤ (5 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [show (5 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) =
          (5 * K_all * (1 + (r : ℝ)) ^ 2) / (n : ℝ) ^ 2 by ring]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [hKV_all, hKall_pos, h1_le_1r2]
    have h3_le_n : (40 * K_all) * ((1 + (r : ℝ)) / (n : ℝ) ^ 2) ≤
        (40 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1r_le_sq (sq_nonneg _)) (by positivity)
    calc _ ≤ 1 / (n : ℝ) ^ 2 + (4 * K_V + 1) / (n : ℝ) ^ 2 + (40 * K_all) * ((1 + (r : ℝ)) / (n : ℝ) ^ 2) :=
          (htri _ _ _).trans (add_le_add (add_le_add hlog_diff hV_diff) hM_diff)
      _ ≤ (46 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          have hrew : K_all * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
              (5 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
              (40 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) =
              (46 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
          linarith only [h1_le_n, h2_le_n, h3_le_n, hrew]
      _ ≤ (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hKall_pos]) (by positivity)

set_option maxHeartbeats 800000 in
/-- **Lemma 5.2 (a binomial score near its center)**, equation (18):
Uniformly for a shifted sum `D = c + ∑_{i=1}^M B_i` of independent Bernoulli coins supported on
`{0, …, d}` with `d ∈ {n - 1, n}`, `|E[D] - d/2| ≤ K_μ (1 + √r)`, `|Var(D) - d/4| ≤ K_V`,
and `|β - 1/2| ≤ K_β √r / n`, the expected biased-binomial score `-log b_{d,β}(D)` satisfies (18)
with an explicit `O((1 + r)^2 / n^2)` remainder. -/
theorem perturbed_binomial_score_expansion
    {n d M c : ℕ} (hn : 16 ≤ n) (hd : d = n ∨ d = n - 1) (hcM : c + M ≤ d)
    {r : ℕ} (hr : 1 ≤ r) (hrn : (1 + (r : ℝ)) ≤ (n : ℝ))
    (b : Fin M → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    {β K_μ K_V K_β : ℝ} (hKμ : 0 ≤ K_μ) (hKV : 0 ≤ K_V) (hKβ : 0 ≤ K_β)
    (hβ_range : |β - 1 / 2| ≤ 1 / 4)
    (hβ_bound : |β - 1 / 2| ≤ K_β * Real.sqrt r / (n : ℝ))
    (hμ_bound : |(c : ℝ) + (∑ i, b i) - (d : ℝ) / 2| ≤ K_μ * (1 + Real.sqrt r))
    (hV_bound : |(∑ i, b i * (1 - b i)) - (d : ℝ) / 4| ≤ K_V) :
    let P := X ^ c * coinProd b
    let μ := (c : ℝ) + ∑ i, b i
    let V := ∑ i, b i * (1 - b i)
    |(∑ k ∈ range (d + 1), P.coeff k * (-Real.log (biasedBinMass d β k))) -
      (gaussianMain n + (2 / (n : ℝ)) * (V - (n : ℝ) / 4 + (μ - (d : ℝ) * β) ^ 2))| ≤
    (10000000000 * (1 + K_μ ^ 6 + K_V ^ 2 + K_β ^ 4)) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  dsimp only
  let P := X ^ c * coinProd b
  let μ := (c : ℝ) + ∑ i, b i
  let V := ∑ i, b i * (1 - b i)
  let Δ := μ - (d : ℝ) / 2
  let θ := β - 1 / 2
  have hd_pos : 1 ≤ d := by omega
  have hd_ge_half : (n : ℝ) / 2 ≤ (d : ℝ) := by
    have : (n : ℝ) ≥ 16 := by exact_mod_cast hn
    rcases hd with rfl | rfl
    · linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
    rcases hd with rfl | rfl
    · exact le_rfl
    · rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_posR : (0 : ℝ) < (d : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1r_ge1 : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith
  have hsq_r_le : 1 + Real.sqrt r ≤ 2 * Real.sqrt (1 + (r : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (r : ℝ)) := by
      exact Real.one_le_sqrt.mpr h1r_ge1
    have h2 : Real.sqrt r ≤ Real.sqrt (1 + (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hΔ_sq : Δ ^ 2 ≤ 4 * K_μ ^ 2 * (1 + (r : ℝ)) := by
    have h1 : |Δ| ≤ 2 * K_μ * Real.sqrt (1 + (r : ℝ)) :=
      hμ_bound.trans (by nlinarith only [hsq_r_le, hKμ])
    have h2 := pow_le_pow_left₀ (abs_nonneg Δ) h1 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hΔ_4 : Δ ^ 4 ≤ 16 * K_μ ^ 4 * (1 + (r : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg Δ) hΔ_sq 2
    linarith [show (Δ ^ 2) ^ 2 = Δ ^ 4 by ring,
      show (4 * K_μ ^ 2 * (1 + (r : ℝ))) ^ 2 = 16 * K_μ ^ 4 * (1 + (r : ℝ)) ^ 2 by ring]
  have hΔ_6 : Δ ^ 6 ≤ 64 * K_μ ^ 6 * (1 + (r : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (sq_nonneg Δ) hΔ_sq 3
    linarith [show (Δ ^ 2) ^ 3 = Δ ^ 6 by ring,
      show (4 * K_μ ^ 2 * (1 + (r : ℝ))) ^ 3 = 64 * K_μ ^ 6 * (1 + (r : ℝ)) ^ 3 by ring]
  -- Law of `P = X^c * coinProd b`
  have hP0_law : IsLaw M (coinProd b) := coinProd_isLaw hb
  have hP_law : IsLaw d P := by
    refine ⟨?_, ?_, ?_⟩
    · exact (natDegree_mul_le).trans (by
        have h1 : (X ^ c : ℝ[X]).natDegree ≤ c := natDegree_X_pow_le c
        linarith [hP0_law.degree_le])
    · intro k; rw [coeff_X_pow_mul']
      split_ifs; exact hP0_law.nonneg _; exact le_rfl
    · simp [P, hP0_law.eval_one]
  -- Shift expectations from `P` to `coinProd b`
  have hshift (f : ℕ → ℝ) :
      (∑ k ∈ range (d + 1), P.coeff k * f k) =
      ∑ j ∈ range (M + 1), (coinProd b).coeff j * f (j + c) := by
    trans (∑ k ∈ range (c + M + 1), P.coeff k * f k)
    · symm; rw [sum_subset (range_mono (by omega : c + M + 1 ≤ d + 1))]
      intro k _ hk
      have hgt : c + M < k := by simp only [mem_range] at hk; omega
      have hdeg : P.natDegree ≤ c + M :=
        natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le c) hP0_law.degree_le)
      rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt), zero_mul]
    · -- Split `range (c + M + 1)` at `c`
      have hsplit : ∀ (c' : ℕ) (g : ℕ → ℝ),
          (∑ k ∈ range (c' + (M + 1)), g k) =
            (∑ k ∈ range c', g k) + ∑ j ∈ range (M + 1), g (j + c') := by
        intro c' g
        induction c' generalizing g with
        | zero => simp
        | succ c' ih =>
          rw [show c' + 1 + (M + 1) = (c' + (M + 1)) + 1 by omega, sum_range_succ']
          have ih' := ih (fun k => g (k + 1))
          rw [sum_range_succ']
          have heq : (∑ j ∈ range (M + 1), g (j + c' + 1)) = ∑ j ∈ range (M + 1), g (j + (c' + 1)) := by
            apply sum_congr rfl; intro j _; congr 1
          linarith
      rw [show c + M + 1 = c + (M + 1) by omega, hsplit]
      have hz : ∑ k ∈ range c, P.coeff k * f k = 0 := by
        apply sum_eq_zero; intro k hk
        have hlt : k < c := mem_range.mp hk
        rw [coeff_X_pow_mul', ite_eq_right (by omega : ¬c ≤ k), zero_mul]
      rw [hz, zero_add]
      apply sum_congr rfl; intro j _
      rw [coeff_X_pow_mul', ite_eq_left (by omega : c ≤ j + c), Nat.add_sub_cancel]
  -- Extract centered moments of `Y = D - μ` from `coinProd_centered_moments`
  obtain ⟨hY1, hY2, hY3, hY4, hY6⟩ := coinProd_centered_moments b hb
  have hM_le_d : (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show M ≤ d by omega)
  have hV_nn : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hb i).1 (by linarith [(hb i).2])
  have hV_le : V ≤ (d : ℝ) / 4 := by
    calc V ≤ ∑ _i : Fin M, (1 / 4 : ℝ) := sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i - 1 / 2)]
         _ = (M : ℝ) / 4 := by simp [div_eq_mul_inv]
         _ ≤ (d : ℝ) / 4 := by linarith
  -- Moments of `X = D - d/2 = Y + Δ`
  have hX1 : (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2)) = Δ := by
    rw [hshift]
    have hpt (j : ℕ) : (coinProd b).coeff j * (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) =
        (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) + Δ * (coinProd b).coeff j := by
      dsimp [Δ, μ]; push_cast; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hY1, hP0_law.sum_coeff]; ring
  have hX2 : (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 2) = V + Δ ^ 2 := by
    rw [hshift]
    have hpt (j : ℕ) : (coinProd b).coeff j * (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) ^ 2 =
        (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 2 +
        (2 * Δ) * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i)) + Δ ^ 2 * (coinProd b).coeff j := by
      dsimp [Δ, μ]; push_cast; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hY2, hY1, hP0_law.sum_coeff]; ring
  have hX4_diff : |(∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16| ≤
      (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) := by
    rw [hshift]
    let m4 := ∑ j ∈ range (M + 1), (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 4
    let m3 := ∑ j ∈ range (M + 1), (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 3
    have hpt (j : ℕ) : (coinProd b).coeff j * (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) ^ 4 =
        (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 4 +
        (4 * Δ) * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 3) +
        (6 * Δ ^ 2) * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 2) +
        (4 * Δ ^ 3) * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i)) + Δ ^ 4 * (coinProd b).coeff j := by
      dsimp [Δ, μ]; push_cast; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hY2, hY1, hP0_law.sum_coeff]
    have hrew : m4 + 4 * Δ * m3 + 6 * Δ ^ 2 * V + 4 * Δ ^ 3 * 0 + Δ ^ 4 * 1 - 3 * (d : ℝ) ^ 2 / 16 =
        (m4 - 3 * V ^ 2) + 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2) + 4 * Δ * m3 + 6 * Δ ^ 2 * V + Δ ^ 4 := by ring
    rw [hrew]
    have hb1 : |m4 - 3 * V ^ 2| ≤ 2 * (d : ℝ) := hY4.trans (by linarith)
    have hb2 : |3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2)| ≤ 3 / 2 * K_V * (d : ℝ) := by
      rw [show 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2) = 3 * (V + (d : ℝ) / 4) * (V - (d : ℝ) / 4) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (by positivity : 0 ≤ V + (d : ℝ) / 4)]
      have hsum_le : V + (d : ℝ) / 4 ≤ (d : ℝ) / 2 := by linarith
      calc 3 * (V + (d : ℝ) / 4) * |V - (d : ℝ) / 4|
          ≤ 3 * ((d : ℝ) / 2) * K_V := mul_le_mul (by linarith) hV_bound (abs_nonneg _) (by positivity)
        _ = 3 / 2 * K_V * (d : ℝ) := by ring
    have hb3 : |4 * Δ * m3| ≤ 8 * K_μ * (d : ℝ) * (1 + (r : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have hΔ_le : |Δ| ≤ 2 * K_μ * (1 + (r : ℝ)) := by
        have hsqrt : Real.sqrt (1 + (r : ℝ)) ≤ 1 + (r : ℝ) := by
          nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + (r : ℝ) by positivity), h1r_ge1, Real.sqrt_nonneg (1 + (r : ℝ))]
        have hΔ1 : |Δ| ≤ 2 * K_μ * Real.sqrt (1 + (r : ℝ)) :=
          hμ_bound.trans (by nlinarith only [hsq_r_le, hKμ])
        nlinarith only [hΔ1, hsqrt, hKμ]
      calc 4 * |Δ| * |m3| ≤ 4 * (2 * K_μ * (1 + (r : ℝ))) * (d : ℝ) :=
            mul_le_mul (by linarith) (hY3.trans hM_le_d) (abs_nonneg _) (by positivity)
        _ = 8 * K_μ * (d : ℝ) * (1 + (r : ℝ)) := by ring
    have hb4 : |6 * Δ ^ 2 * V| ≤ 6 * K_μ ^ 2 * (d : ℝ) * (1 + (r : ℝ)) := by
      rw [abs_of_nonneg (by positivity)]
      calc 6 * Δ ^ 2 * V ≤ 6 * (4 * K_μ ^ 2 * (1 + (r : ℝ))) * ((d : ℝ) / 4) :=
            mul_le_mul (by linarith) hV_le hV_nn (by positivity)
        _ = 6 * K_μ ^ 2 * (d : ℝ) * (1 + (r : ℝ)) := by ring
    have hb5 : |Δ ^ 4| ≤ 32 * K_μ ^ 4 * (d : ℝ) * (1 + (r : ℝ)) := by
      rw [abs_of_nonneg (by positivity)]
      have h1r_le_2d : 1 + (r : ℝ) ≤ 2 * (d : ℝ) := by linarith
      calc Δ ^ 4 ≤ 16 * K_μ ^ 4 * (1 + (r : ℝ)) ^ 2 := hΔ_4
        _ = 16 * K_μ ^ 4 * (1 + (r : ℝ)) * (1 + (r : ℝ)) := by ring
        _ ≤ 16 * K_μ ^ 4 * (2 * (d : ℝ)) * (1 + (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r_le_2d (by positivity)) (by positivity)
        _ = 32 * K_μ ^ 4 * (d : ℝ) * (1 + (r : ℝ)) := by ring
    have hKμ_le : K_μ ≤ 1 + K_μ ^ 4 := by
      by_cases h : K_μ ≤ 1
      · linarith [show 0 ≤ K_μ ^ 4 by positivity]
      · have h1 : 1 ≤ K_μ := by linarith
        have h4 : K_μ ≤ K_μ ^ 4 := by
          calc K_μ = K_μ * 1 := (mul_one _).symm
            _ ≤ K_μ * K_μ ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hKμ
            _ = K_μ ^ 4 := by ring
        linarith
    have hKμ2_le : K_μ ^ 2 ≤ 1 + K_μ ^ 4 := by nlinarith only [sq_nonneg (K_μ ^ 2 - 1)]
    have htri : |(m4 - 3 * V ^ 2) + 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2) + 4 * Δ * m3 + 6 * Δ ^ 2 * V + Δ ^ 4| ≤
        |m4 - 3 * V ^ 2| + |3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2)| + |4 * Δ * m3| + |6 * Δ ^ 2 * V| + |Δ ^ 4| := by
      calc _ ≤ |(m4 - 3 * V ^ 2) + 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2) + 4 * Δ * m3 + 6 * Δ ^ 2 * V| + |Δ ^ 4| := abs_add_le _ _
        _ ≤ |(m4 - 3 * V ^ 2) + 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2) + 4 * Δ * m3| + |6 * Δ ^ 2 * V| + |Δ ^ 4| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |(m4 - 3 * V ^ 2) + 3 * (V ^ 2 - ((d : ℝ) / 4) ^ 2)| + |4 * Δ * m3| + |6 * Δ ^ 2 * V| + |Δ ^ 4| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    have hd_le_dr : (d : ℝ) ≤ (d : ℝ) * (1 + (r : ℝ)) := by nlinarith only [hd_posR, h1r_ge1]
    have hK_dr : K_V * (d : ℝ) ≤ K_V * ((d : ℝ) * (1 + (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hd_le_dr hKV
    have hdr_nn : 0 ≤ (d : ℝ) * (1 + (r : ℝ)) := mul_nonneg hd_posR.le (by linarith only [h1r_ge1])
    have hK_all_comb : 2 + 3 / 2 * K_V + 8 * K_μ + 6 * K_μ ^ 2 + 32 * K_μ ^ 4 ≤ 50 * (1 + K_μ ^ 4 + K_V) := by
      linarith only [hKμ_le, hKμ2_le, hKV, show 0 ≤ K_μ ^ 4 by positivity]
    have hsum_all : 2 * (d : ℝ) + 3 / 2 * K_V * (d : ℝ) + 8 * K_μ * (d : ℝ) * (1 + (r : ℝ)) +
        6 * K_μ ^ 2 * (d : ℝ) * (1 + (r : ℝ)) + 32 * K_μ ^ 4 * (d : ℝ) * (1 + (r : ℝ)) ≤
        (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) := by
      have h1 : 2 * (d : ℝ) ≤ 2 * ((d : ℝ) * (1 + (r : ℝ))) := by linarith only [hd_le_dr]
      have h2 : 3 / 2 * K_V * (d : ℝ) ≤ 3 / 2 * K_V * ((d : ℝ) * (1 + (r : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hK_dr (by norm_num : (0 : ℝ) ≤ 3 / 2)
        linarith only [this]
      have h3 : (2 + 3 / 2 * K_V + 8 * K_μ + 6 * K_μ ^ 2 + 32 * K_μ ^ 4) * ((d : ℝ) * (1 + (r : ℝ))) ≤
          (50 * (1 + K_μ ^ 4 + K_V)) * ((d : ℝ) * (1 + (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hK_all_comb hdr_nn
      linarith only [h1, h2, h3]
    linarith only [htri, hb1, hb2, hb3, hb4, hb5, hsum_all]
  have hX6 : (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 6) ≤
      40000 * (1 + K_μ ^ 6) * (d : ℝ) ^ 3 := by
    rw [hshift]
    have hpt (j : ℕ) : (coinProd b).coeff j * (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) ^ 6 ≤
        64 * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 6) + 64 * Δ ^ 6 * (coinProd b).coeff j := by
      have h6 : (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) ^ 6 ≤ 64 * (((j : ℝ) - ∑ i, b i) ^ 6 + Δ ^ 6) := by
        have hadd : ((j + c : ℕ) : ℝ) - (d : ℝ) / 2 = ((j : ℝ) - ∑ i, b i) + Δ := by
          dsimp [Δ, μ]; push_cast; ring
        rw [hadd]
        let u := (j : ℝ) - ∑ i, b i
        have hmax : |u + Δ| ≤ 2 * max |u| |Δ| :=
          (abs_add_le u Δ).trans (by linarith [le_max_left |u| |Δ|, le_max_right |u| |Δ|])
        have hp6 := pow_le_pow_left₀ (abs_nonneg _) hmax 6
        rw [show |u + Δ| ^ 6 = (u + Δ) ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)], mul_pow] at hp6
        have hmax6 : (max |u| |Δ|) ^ 6 ≤ u ^ 6 + Δ ^ 6 := by
          rcases le_total |u| |Δ| with h | h
          · rw [max_eq_right h, show |Δ| ^ 6 = Δ ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
            linarith [show 0 ≤ u ^ 6 by positivity]
          · rw [max_eq_left h, show |u| ^ 6 = u ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
            linarith [show 0 ≤ Δ ^ 6 by positivity]
        norm_num at hp6
        linarith
      calc (coinProd b).coeff j * (((j + c : ℕ) : ℝ) - (d : ℝ) / 2) ^ 6
          ≤ (coinProd b).coeff j * (64 * (((j : ℝ) - ∑ i, b i) ^ 6 + Δ ^ 6)) :=
            mul_le_mul_of_nonneg_left h6 (hP0_law.nonneg j)
        _ = _ := by ring
    calc
      _ ≤ ∑ j ∈ range (M + 1), (64 * ((coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 6) +
            64 * Δ ^ 6 * (coinProd b).coeff j) := sum_le_sum fun j _ => hpt j
      _ = 64 * (∑ j ∈ range (M + 1), (coinProd b).coeff j * ((j : ℝ) - ∑ i, b i) ^ 6) +
            64 * Δ ^ 6 * (∑ j ∈ range (M + 1), (coinProd b).coeff j) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 64 * (60 * ((M : ℝ) ^ 3 + 1)) + 64 * Δ ^ 6 * 1 := by
          rw [hP0_law.sum_coeff]; linarith
      _ ≤ 64 * (60 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 3)) + 64 * (64 * K_μ ^ 6 * (2 * (d : ℝ)) ^ 3) := by
          have h1 : (M : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_d 3
          have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd_pos)
          have h3 : (1 + (r : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
          have h4 : Δ ^ 6 ≤ 64 * K_μ ^ 6 * (2 * (d : ℝ)) ^ 3 :=
            hΔ_6.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          linarith only [h1, h2, h4]
      _ ≤ 40000 * (1 + K_μ ^ 6) * (d : ℝ) ^ 3 := by
          have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
          have hrew : 64 * (60 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 3)) + 64 * (64 * K_μ ^ 6 * (2 * (d : ℝ)) ^ 3) =
              (7680 + 32768 * K_μ ^ 6) * (d : ℝ) ^ 3 := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ K_μ ^ 6 by positivity]) hd3
  -- Handy monotonicity inequalities for constants
  let K_all : ℝ := 1 + K_μ ^ 6 + K_V ^ 2 + K_β ^ 4
  have hKall_pos : 1 ≤ K_all := by dsimp [K_all]; linarith [show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
  have hKμ_le6 : K_μ ≤ 1 + K_μ ^ 6 := by
    by_cases h : K_μ ≤ 1
    · linarith [show 0 ≤ K_μ ^ 6 by positivity]
    · have h1 : 1 ≤ K_μ := by linarith
      have : K_μ ≤ K_μ ^ 6 := by
        calc K_μ = K_μ * 1 := (mul_one _).symm
          _ ≤ K_μ * K_μ ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hKμ
          _ = K_μ ^ 6 := by ring
      linarith
  have hKμ2_le6 : K_μ ^ 2 ≤ 1 + K_μ ^ 6 := by
    by_cases h : K_μ ≤ 1
    · have : K_μ ^ 2 ≤ 1 := by nlinarith only [h, hKμ]
      linarith only [this, show 0 ≤ K_μ ^ 6 by positivity]
    · have h1 : 1 ≤ K_μ ^ 2 := by nlinarith only [h, hKμ]
      have : K_μ ^ 2 ≤ K_μ ^ 6 := by
        calc K_μ ^ 2 = K_μ ^ 2 * 1 := (mul_one _).symm
          _ ≤ K_μ ^ 2 * (K_μ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (sq_nonneg _)
          _ = K_μ ^ 6 := by ring
      linarith
  have hKμ4_le6 : K_μ ^ 4 ≤ 1 + K_μ ^ 6 := by
    by_cases h : K_μ ≤ 1
    · have hsq : K_μ ^ 2 ≤ 1 := by nlinarith only [h, hKμ]
      have : K_μ ^ 4 ≤ 1 := by nlinarith only [hsq, sq_nonneg K_μ]
      linarith only [this, show 0 ≤ K_μ ^ 6 by positivity]
    · have h1 : 1 ≤ K_μ ^ 2 := by nlinarith only [h, hKμ]
      have : K_μ ^ 4 ≤ K_μ ^ 6 := by
        calc K_μ ^ 4 = K_μ ^ 4 * 1 := (mul_one _).symm
          _ ≤ K_μ ^ 4 * K_μ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = K_μ ^ 6 := by ring
      linarith
  have hKV_le2 : K_V ≤ 1 + K_V ^ 2 := by nlinarith only [sq_nonneg (K_V - 1)]
  have hKβ2_le4 : K_β ^ 2 ≤ 1 + K_β ^ 4 := by nlinarith only [sq_nonneg (K_β ^ 2 - 1)]
  have hKβ3_le4 : K_β ^ 3 ≤ 1 + K_β ^ 4 := by
    by_cases h : K_β ≤ 1
    · have hsq : K_β ^ 2 ≤ 1 := by nlinarith only [h, hKβ]
      have : K_β ^ 3 ≤ 1 := by nlinarith only [hsq, h, hKβ, sq_nonneg K_β]
      linarith only [this, show 0 ≤ K_β ^ 4 by positivity]
    · have : K_β ^ 3 ≤ K_β ^ 4 := by
        calc K_β ^ 3 = K_β ^ 3 * 1 := (mul_one _).symm
          _ ≤ K_β ^ 3 * K_β := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K_β ^ 4 := by ring
      linarith
  have hd_inv2 : 1 / (d : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd_posR) (sq_pos_of_pos hn_pos)]
    nlinarith only [hd_ge_half, hn_pos]
  have h1r_le_sq : 1 + (r : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith only [h1r_ge1]
  have h1_le_1r2 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith only [h1r_ge1]
  -- Step A: Fair binomial expansion error
  have hStepA : |(∑ k ∈ range (d + 1), P.coeff k * (-Real.log (binMass d k))) -
      (∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreApprox d k)| ≤
      (6000000000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    rw [← sum_sub_distrib]
    have htri : |∑ k ∈ range (d + 1), (P.coeff k * (-Real.log (binMass d k)) - P.coeff k * fairBinomialScoreApprox d k)| ≤
        512 * ∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreError d k := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hk' : k ≤ d := by simp only [mem_range] at hk; omega
      rw [← mul_sub, abs_mul, abs_of_nonneg (hP_law.nonneg k)]
      calc P.coeff k * |-Real.log (binMass d k) - fairBinomialScoreApprox d k|
          ≤ P.coeff k * (512 * fairBinomialScoreError d k) :=
            mul_le_mul_of_nonneg_left (fairBinomialScore_expansion d k hd_pos hk') (hP_law.nonneg k)
        _ = 512 * (P.coeff k * fairBinomialScoreError d k) := by ring
    -- Express `fairBinomialScoreError d k` in terms of `x = k - d/2`
    have herr_eq : (∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreError d k) =
        (64 / (d : ℝ) ^ 5) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 6) +
        (16 / (d : ℝ) ^ 4) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) +
        (4 / (d : ℝ) ^ 3) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 2) +
        1 / (d : ℝ) ^ 2 := by
      have hpt (k : ℕ) : P.coeff k * fairBinomialScoreError d k =
          (64 / (d : ℝ) ^ 5) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 6) +
          (16 / (d : ℝ) ^ 4) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) +
          (4 / (d : ℝ) ^ 3) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 2) +
          (1 / (d : ℝ) ^ 2) * P.coeff k := by
        unfold fairBinomialScoreError standardizedBinPoint
        have hd_ne : (d : ℝ) ≠ 0 := hd_posR.ne'
        field_simp [hd_ne]; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum, hP_law.sum_coeff, mul_one]
    have hE6 : (64 / (d : ℝ) ^ 5) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 6) ≤
        2560000 * (1 + K_μ ^ 6) * (1 / (d : ℝ) ^ 2) := by
      calc _ ≤ (64 / (d : ℝ) ^ 5) * (40000 * (1 + K_μ ^ 6) * (d : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hX6 (by positivity)
        _ = 2560000 * (1 + K_μ ^ 6) * (1 / (d : ℝ) ^ 2) := by field_simp [hd_posR.ne']; ring
    have hX4_hi : (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) ≤
        3 * (d : ℝ) ^ 2 / 16 + (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) := by
      linarith [(abs_le.mp hX4_diff).2]
    have hE4 : (16 / (d : ℝ) ^ 4) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) ≤
        (3200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by
      have h1r_le_2d : 1 + (r : ℝ) ≤ 2 * (d : ℝ) := by linarith
      have hsum_le : 3 * (d : ℝ) ^ 2 / 16 + (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) ≤
          200 * K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 := by
        have hK1 : 1 + K_μ ^ 4 + K_V ≤ 3 * K_all := by
          dsimp [K_all]; linarith only [hKμ4_le6, hKV_le2, show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
        have h1 : (d : ℝ) * (1 + (r : ℝ)) ≤ (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          calc (d : ℝ) * (1 + (r : ℝ)) = ((d : ℝ) * 1) * (1 + (r : ℝ)) := by ring
            _ ≤ ((d : ℝ) * (d : ℝ)) * (1 + (r : ℝ)) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd1 hd_posR.le) h1r_le_sq (by positivity) (by positivity)
            _ = (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 := by ring
        have h2 : (d : ℝ) ^ 2 ≤ K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 := by
          calc (d : ℝ) ^ 2 = 1 * (d : ℝ) ^ 2 * 1 := by ring
            _ ≤ K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hKall_pos (sq_nonneg _)) h1_le_1r2 (by norm_num) (by positivity)
        have h3 : (50 * (1 + K_μ ^ 4 + K_V)) * ((d : ℝ) * (1 + (r : ℝ))) ≤
            (150 * K_all) * ((d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2) :=
          mul_le_mul (by linarith only [hK1]) h1 (by positivity) (by positivity)
        have hnn : 0 ≤ K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2 := by positivity
        have h3' : (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) ≤
            150 * (K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2) := by
          linarith only [h3, show (50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ)) =
            (50 * (1 + K_μ ^ 4 + K_V)) * ((d : ℝ) * (1 + (r : ℝ))) by ring,
            show (150 * K_all) * ((d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2) =
            150 * (K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2) by ring]
        linarith only [h2, h3', hnn]
      -- Wait: let's adjust coefficient in hE4 cleanly below!
      exact (mul_le_mul_of_nonneg_left (hX4_hi.trans hsum_le) (by positivity)).trans (by
        rw [show (16 / (d : ℝ) ^ 4) * (200 * K_all * (d : ℝ) ^ 2 * (1 + (r : ℝ)) ^ 2) =
            (3200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) by field_simp [hd_posR.ne']; ring])
    have hE2 : (4 / (d : ℝ) ^ 3) * (∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 2) ≤
        (30 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by
      rw [hX2]
      have h1 : V + Δ ^ 2 ≤ (d : ℝ) / 4 + 4 * K_μ ^ 2 * (1 + (r : ℝ)) := by linarith [hV_le, hΔ_sq]
      have h2 : (d : ℝ) / 4 + 4 * K_μ ^ 2 * (1 + (r : ℝ)) ≤ 5 * K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 := by
        have hK2 : K_μ ^ 2 ≤ K_all := by dsimp [K_all]; linarith only [hKμ2_le6, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have ha : (d : ℝ) / 4 ≤ K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 := by
          have : (d : ℝ) ≤ K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 := by
            calc (d : ℝ) = 1 * (d : ℝ) * 1 := by ring
              _ ≤ K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hKall_pos hd_posR.le) h1_le_1r2 (by norm_num) (by positivity)
          linarith
        have hb : 4 * K_μ ^ 2 * (1 + (r : ℝ)) ≤ 4 * K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 := by
          calc 4 * K_μ ^ 2 * (1 + (r : ℝ)) = 4 * K_μ ^ 2 * 1 * (1 + (r : ℝ)) := by ring
            _ ≤ 4 * K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2 := by
              apply mul_le_mul _ h1r_le_sq (by positivity) (by positivity)
              exact mul_le_mul (by linarith) hd1 (by norm_num) (by positivity)
        linarith
      calc (4 / (d : ℝ) ^ 3) * (V + Δ ^ 2)
          ≤ (4 / (d : ℝ) ^ 3) * (5 * K_all * (d : ℝ) * (1 + (r : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (20 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by field_simp [hd_posR.ne']; ring
        _ ≤ (30 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hE6' : 2560000 * (1 + K_μ ^ 6) * (1 / (d : ℝ) ^ 2) ≤
        (2560000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by
      have hK : 1 + K_μ ^ 6 ≤ K_all := by dsimp [K_all]; linarith [sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
      have hdiv : 1 / (d : ℝ) ^ 2 ≤ (1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1_le_1r2 (sq_nonneg _)
      exact mul_le_mul (by linarith) hdiv (by positivity) (by positivity)
    have hE0' : 1 / (d : ℝ) ^ 2 ≤ K_all * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by
      have hdiv : 1 / (d : ℝ) ^ 2 ≤ (1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1_le_1r2 (sq_nonneg _)
      calc 1 / (d : ℝ) ^ 2 = 1 * (1 / (d : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ K_all * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) :=
          mul_le_mul hKall_pos hdiv (by positivity) (by positivity)
    have htot_d : ∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreError d k ≤
        (2600000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by
      rw [herr_eq]
      have hsum_le := add_le_add (add_le_add (add_le_add (hE6.trans hE6') hE4) hE2) hE0'
      have hrew : (2560000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) +
          (3200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) +
          (30 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) +
          K_all * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) =
          (2563231 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2) := by ring
      rw [hrew] at hsum_le
      exact hsum_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hKall_pos]) (by positivity))
    have hdn_sq : (1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2 ≤ 4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      calc (1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2 = (1 + (r : ℝ)) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
        _ ≤ (1 + (r : ℝ)) ^ 2 * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd_inv2 (sq_nonneg _)
        _ = 4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
    calc
      _ ≤ 512 * ((2600000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2)) :=
        htri.trans (mul_le_mul_of_nonneg_left htot_d (by norm_num))
      _ ≤ 512 * ((2600000 * K_all) * (4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn_sq (by positivity)) (by norm_num)
      _ ≤ (6000000000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        rw [show 512 * ((2600000 * K_all) * (4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2))) =
            (5324800000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- Step B: Expectation of `fairBinomialScoreApprox d D`
  have hStepB : |(∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreApprox d k) -
      ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * (V + Δ ^ 2) / (d : ℝ))| ≤
      (1000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have hexp_approx : (∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreApprox d k) =
        (1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * (V + Δ ^ 2) / (d : ℝ) +
        (4 / (3 * (d : ℝ) ^ 3)) * ((∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16) -
        (2 / (d : ℝ) ^ 2) * (V - (d : ℝ) / 4 + Δ ^ 2) := by
      have hpt (k : ℕ) : P.coeff k * fairBinomialScoreApprox d k =
          ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 1 / (4 * (d : ℝ))) * P.coeff k +
          (2 / (d : ℝ) - 2 / (d : ℝ) ^ 2) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 2) +
          (4 / (3 * (d : ℝ) ^ 3)) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) := by
        unfold fairBinomialScoreApprox standardizedBinPoint
        field_simp [hd_posR.ne']; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum, hP_law.sum_coeff, mul_one, hX2]
      field_simp [hd_posR.ne']; ring
    rw [hexp_approx]
    have hdiff : ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * (V + Δ ^ 2) / (d : ℝ) +
        (4 / (3 * (d : ℝ) ^ 3)) * ((∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16) -
        (2 / (d : ℝ) ^ 2) * (V - (d : ℝ) / 4 + Δ ^ 2)) -
        ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * (V + Δ ^ 2) / (d : ℝ)) =
        (4 / (3 * (d : ℝ) ^ 3)) * ((∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16) -
        (2 / (d : ℝ) ^ 2) * (V - (d : ℝ) / 4 + Δ ^ 2) := by ring
    rw [hdiff]
    have ht1 : |(4 / (3 * (d : ℝ) ^ 3)) * ((∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16)| ≤
        (200 * K_all) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hK1 : 1 + K_μ ^ 4 + K_V ≤ 3 * K_all := by
        dsimp [K_all]; linarith only [hKμ4_le6, hKV_le2, show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
      calc _ ≤ (4 / (3 * (d : ℝ) ^ 3)) * ((50 * (1 + K_μ ^ 4 + K_V)) * (d : ℝ) * (1 + (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hX4_diff (by positivity)
        _ = (200 / 3 * (1 + K_μ ^ 4 + K_V)) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) := by field_simp [hd_posR.ne']; ring
        _ ≤ (200 * K_all) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have ht2 : |(2 / (d : ℝ) ^ 2) * (V - (d : ℝ) / 4 + Δ ^ 2)| ≤
        (10 * K_all) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |V - (d : ℝ) / 4 + Δ ^ 2| ≤ 5 * K_all * (1 + (r : ℝ)) := by
        calc |V - (d : ℝ) / 4 + Δ ^ 2| ≤ |V - (d : ℝ) / 4| + |Δ ^ 2| := abs_add_le _ _
          _ ≤ K_V + 4 * K_μ ^ 2 * (1 + (r : ℝ)) := add_le_add hV_bound (by rw [abs_of_nonneg (sq_nonneg _)]; exact hΔ_sq)
          _ ≤ K_all * (1 + (r : ℝ)) + 4 * K_all * (1 + (r : ℝ)) := by
            have hKV_le : K_V ≤ K_all := by dsimp [K_all]; linarith only [hKV_le2, show 0 ≤ K_μ ^ 6 by positivity, show 0 ≤ K_β ^ 4 by positivity]
            have hK2_le : K_μ ^ 2 ≤ K_all := by dsimp [K_all]; linarith only [hKμ2_le6, sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
            nlinarith only [hKV_le, hK2_le, h1r_ge1, hKall_pos]
          _ = 5 * K_all * (1 + (r : ℝ)) := by ring
      calc _ ≤ (2 / (d : ℝ) ^ 2) * (5 * K_all * (1 + (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (10 * K_all) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) := by ring
    have hdn : (1 + (r : ℝ)) / (d : ℝ) ^ 2 ≤ 4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      calc (1 + (r : ℝ)) / (d : ℝ) ^ 2 ≤ (1 + (r : ℝ)) ^ 2 / (d : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h1r_le_sq (sq_nonneg _)
        _ = (1 + (r : ℝ)) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
        _ ≤ (1 + (r : ℝ)) ^ 2 * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd_inv2 (sq_nonneg _)
        _ = 4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
    calc
      _ ≤ |(4 / (3 * (d : ℝ) ^ 3)) * ((∑ k ∈ range (d + 1), P.coeff k * ((k : ℝ) - (d : ℝ) / 2) ^ 4) - 3 * (d : ℝ) ^ 2 / 16)| +
          |(2 / (d : ℝ) ^ 2) * (V - (d : ℝ) / 4 + Δ ^ 2)| := abs_sub _ _
      _ ≤ (210 * K_all) * ((1 + (r : ℝ)) / (d : ℝ) ^ 2) := by linarith
      _ ≤ (210 * K_all) * (4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdn (by positivity)
      _ ≤ (1000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        rw [show (210 * K_all) * (4 * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2)) =
            (840 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- Step C: Bias shift from `binMass d` to `biasedBinMass d β`
  have hStepC : |(∑ k ∈ range (d + 1), P.coeff k * (-Real.log (biasedBinMass d β k))) -
      (∑ k ∈ range (d + 1), P.coeff k * (-Real.log (binMass d k))) -
      (2 * (d : ℝ) * θ ^ 2 - 4 * θ * Δ)| ≤
      (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have h2θ : |2 * θ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hβ_range]
    have hβ_pos : 0 < β := by linarith [(abs_le.mp hβ_range).1]
    have h1β_pos : 0 < 1 - β := by linarith [(abs_le.mp hβ_range).2]
    have hpt_log (k : ℕ) (hk : k ∈ range (d + 1)) :
        (-Real.log (biasedBinMass d β k)) - (-Real.log (binMass d k)) =
        -((d : ℝ) / 2) * Real.log (1 - (2 * θ) ^ 2) -
          ((k : ℝ) - (d : ℝ) / 2) * Real.log ((1 + 2 * θ) / (1 - 2 * θ)) := by
      have hk' : k ≤ d := by simp only [mem_range] at hk; omega
      have h1p : 1 + 2 * θ = 2 * β := by dsimp [θ]; ring
      have h1m : 1 - 2 * θ = 2 * (1 - β) := by dsimp [θ]; ring
      have hprod : 1 - (2 * θ) ^ 2 = (2 * β) * (2 * (1 - β)) := by dsimp [θ]; ring
      have hc_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'
      have hratio : biasedBinMass d β k / binMass d k = (2 * β) ^ k * (2 * (1 - β)) ^ (d - k) := by
        unfold biasedBinMass binMass
        have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ k * (2 : ℝ) ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hk']
        rw [div_div_eq_mul_div, h2d, mul_pow, mul_pow]
        field_simp [hc_pos.ne']
      have hlog : -Real.log (biasedBinMass d β k) - (-Real.log (binMass d k)) =
          -Real.log (biasedBinMass d β k / binMass d k) := by
        rw [Real.log_div (biasedBinMass_pos hk' hβ_pos (by linarith)).ne' (by unfold binMass; positivity)]
        ring
      rw [hlog, hratio,
        Real.log_mul (by positivity : (2 * β) ^ k ≠ 0) (by positivity : (2 * (1 - β)) ^ (d - k) ≠ 0),
        Real.log_pow, Real.log_pow, hprod,
        Real.log_mul (by positivity : 2 * β ≠ 0) (by positivity : 2 * (1 - β) ≠ 0),
        h1p, h1m, Real.log_div (by positivity : 2 * β ≠ 0) (by positivity : 2 * (1 - β) ≠ 0),
        Nat.cast_sub hk']
      ring
    have hsum_diff : (∑ k ∈ range (d + 1), P.coeff k * (-Real.log (biasedBinMass d β k))) -
        (∑ k ∈ range (d + 1), P.coeff k * (-Real.log (binMass d k))) =
        ((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2)) - Δ * Real.log ((1 + 2 * θ) / (1 - 2 * θ)) := by
      rw [← sum_sub_distrib]
      have hcongr : (∑ k ∈ range (d + 1), (P.coeff k * (-Real.log (biasedBinMass d β k)) - P.coeff k * (-Real.log (binMass d k)))) =
          ∑ k ∈ range (d + 1), (((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2)) * P.coeff k -
            Real.log ((1 + 2 * θ) / (1 - 2 * θ)) * (P.coeff k * ((k : ℝ) - (d : ℝ) / 2))) := by
        apply sum_congr rfl; intro k hk
        rw [← mul_sub, hpt_log k hk]; ring
      rw [hcongr, sum_sub_distrib, ← mul_sum, ← mul_sum, hP_law.sum_coeff, mul_one, hX1]
      ring
    rw [hsum_diff]
    have hrew : ((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2)) - Δ * Real.log ((1 + 2 * θ) / (1 - 2 * θ)) -
        (2 * (d : ℝ) * θ ^ 2 - 4 * θ * Δ) =
        ((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2) - (2 * θ) ^ 2) -
          Δ * (Real.log ((1 + 2 * θ) / (1 - 2 * θ)) - 2 * (2 * θ)) := by ring
    rw [hrew]
    have hθ_sq : θ ^ 2 ≤ K_β ^ 2 * (1 + (r : ℝ)) / (n : ℝ) ^ 2 := by
      have h1 : |θ| ≤ K_β * Real.sqrt (1 + (r : ℝ)) / (n : ℝ) :=
        hβ_bound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hKβ) hn_pos.le)
      have h2 := pow_le_pow_left₀ (abs_nonneg θ) h1 2
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hθ_4 : θ ^ 4 ≤ K_β ^ 4 * (1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
      have h := pow_le_pow_left₀ (sq_nonneg θ) hθ_sq 2
      rw [show (θ ^ 2) ^ 2 = θ ^ 4 by ring, div_pow, mul_pow, show ((K_β ^ 2) ^ 2) = K_β ^ 4 by ring,
        show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring] at h
      exact h
    have hpart1 : |((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2) - (2 * θ) ^ 2)| ≤
        (16 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ ((d : ℝ) / 2) * (2 * (2 * θ) ^ 4) := mul_le_mul_of_nonneg_left (log_one_sub_sq_bound h2θ) (by positivity)
        _ = 16 * (d : ℝ) * θ ^ 4 := by ring
        _ ≤ 16 * (n : ℝ) * (K_β ^ 4 * (1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 4) :=
          mul_le_mul (by linarith) hθ_4 (by positivity) (by positivity)
        _ = (16 * K_β ^ 4 / (n : ℝ)) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
        _ ≤ (16 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : K_β ^ 4 / (n : ℝ) ≤ K_β ^ 4 := div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))
          have h2 : K_β ^ 4 ≤ K_all := by dsimp [K_all]; linarith only [show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V]
          rw [mul_div_assoc]; linarith only [h1, h2]
    have hpart2 : |Δ * (Real.log ((1 + 2 * θ) / (1 - 2 * θ)) - 2 * (2 * θ))| ≤
        (128 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [abs_mul]
      have hΔ_le : |Δ| ≤ 2 * K_μ * Real.sqrt (1 + (r : ℝ)) := hμ_bound.trans (by nlinarith only [hsq_r_le, hKμ])
      have hθ3 : |θ| ^ 3 ≤ K_β ^ 3 * (Real.sqrt (1 + (r : ℝ))) ^ 3 / (n : ℝ) ^ 3 := by
        have h1 : |θ| ≤ K_β * Real.sqrt (1 + (r : ℝ)) / (n : ℝ) :=
          hβ_bound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hKβ) hn_pos.le)
        have h2 := pow_le_pow_left₀ (abs_nonneg θ) h1 3
        rw [div_pow, mul_pow] at h2; exact h2
      have hsr4 : Real.sqrt (1 + (r : ℝ)) * (Real.sqrt (1 + (r : ℝ))) ^ 3 = (1 + (r : ℝ)) ^ 2 := by
        rw [show Real.sqrt (1 + (r : ℝ)) * (Real.sqrt (1 + (r : ℝ))) ^ 3 = (Real.sqrt (1 + (r : ℝ)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
      calc |Δ| * |Real.log ((1 + 2 * θ) / (1 - 2 * θ)) - 2 * (2 * θ)|
          ≤ |Δ| * (4 * |2 * θ| ^ 3) := mul_le_mul_of_nonneg_left (log_ratio_bound h2θ) (abs_nonneg _)
        _ = 32 * |Δ| * |θ| ^ 3 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
        _ ≤ 32 * (2 * K_μ * Real.sqrt (1 + (r : ℝ))) * (K_β ^ 3 * (Real.sqrt (1 + (r : ℝ))) ^ 3 / (n : ℝ) ^ 3) :=
          mul_le_mul (by linarith) hθ3 (by positivity) (by positivity)
        _ = (64 * K_μ * K_β ^ 3 / (n : ℝ)) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          rw [show 32 * (2 * K_μ * Real.sqrt (1 + (r : ℝ))) * (K_β ^ 3 * (Real.sqrt (1 + (r : ℝ))) ^ 3 / (n : ℝ) ^ 3) =
              64 * K_μ * K_β ^ 3 * (Real.sqrt (1 + (r : ℝ)) * (Real.sqrt (1 + (r : ℝ))) ^ 3) / (n : ℝ) ^ 3 by ring, hsr4]
          field_simp [hn_pos.ne']
        _ ≤ (128 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hprod : K_μ * K_β ^ 3 ≤ K_all := by
            -- `K_μ * K_β^3 ≤ (1 + K_μ^6) + (1 + K_β^4)`? Even simpler: AM-GM / Young `a * b ≤ a^2 + b^2`?
            -- Better: `K_μ ≤ 1 + K_μ^6` doesn't directly bound product unless we use `2 * K_μ * K_β^3 ≤ K_μ^2 + K_β^6` (no, K_β^6 > K_β^4!).
            -- Use `K_μ * K_β^3 ≤ (K_μ^4 + 3 * K_β^4) / 4`? Wait: `K_μ^4 ≤ 1 + K_μ^6`!
            -- YES! `4 * K_μ * K_β^3 ≤ K_μ^4 + 3 * K_β^4` by AM-GM! Or even simpler: `K_μ ≤ max K_μ K_β` so `K_μ * K_β^3 ≤ (max K_μ K_β)^4 ≤ K_μ^4 + K_β^4 ≤ 1 + K_μ^6 + K_β^4 ≤ 2 * K_all`!
            rcases le_total K_μ K_β with h | h
            · have h1 : K_μ * K_β ^ 3 ≤ K_β ^ 4 := by
                calc K_μ * K_β ^ 3 ≤ K_β * K_β ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
                  _ = K_β ^ 4 := by ring
              dsimp [K_all]; linarith [show 0 ≤ K_μ ^ 6 by positivity, sq_nonneg K_V]
            · have h1 : K_μ * K_β ^ 3 ≤ K_μ ^ 4 := by
                calc K_μ * K_β ^ 3 ≤ K_μ * K_μ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKβ h 3) hKμ
                  _ = K_μ ^ 4 := by ring
              dsimp [K_all]; linarith [sq_nonneg K_V, show 0 ≤ K_β ^ 4 by positivity]
          have hdiv : 64 * K_μ * K_β ^ 3 / (n : ℝ) ≤ 64 * K_μ * K_β ^ 3 :=
            div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))
          linarith
    calc _ ≤ |((d : ℝ) / 2) * (-Real.log (1 - (2 * θ) ^ 2) - (2 * θ) ^ 2)| +
            |Δ * (Real.log ((1 + 2 * θ) / (1 - 2 * θ)) - 2 * (2 * θ))| := abs_sub _ _
      _ ≤ (16 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (128 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
        add_le_add hpart1 hpart2
      _ ≤ (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- Complete the square: `2 (V + Δ^2) / d + 2 d θ^2 - 4 θ Δ = 2 V / d + 2 (μ - d β)^2 / d`
  have hsq_complete : 2 * (V + Δ ^ 2) / (d : ℝ) + (2 * (d : ℝ) * θ ^ 2 - 4 * θ * Δ) =
      2 * V / (d : ℝ) + 2 * (μ - (d : ℝ) * β) ^ 2 / (d : ℝ) := by
    have hμ_sub : μ - (d : ℝ) * β = Δ - (d : ℝ) * θ := by dsimp [Δ, θ]; ring
    rw [hμ_sub]; field_simp [hd_posR.ne']; ring
  -- Step D: Replace `d ∈ {n - 1, n}` by `n`
  have hStepD := perturbed_score_dn_replace hn hd hr hKμ hKV hKβ hβ_bound hμ_bound hV_bound
  -- Final assembly: combine Steps A, B, C, D
  have hfinal_split :
      (∑ k ∈ range (d + 1), P.coeff k * (-Real.log (biasedBinMass d β k))) -
        (gaussianMain n + (2 / (n : ℝ)) * (V - (n : ℝ) / 4 + (μ - (d : ℝ) * β) ^ 2)) =
      ((∑ k ∈ range (d + 1), P.coeff k * (-Real.log (biasedBinMass d β k))) -
        (∑ k ∈ range (d + 1), P.coeff k * (-Real.log (binMass d k))) -
        (2 * (d : ℝ) * θ ^ 2 - 4 * θ * Δ)) +
      ((∑ k ∈ range (d + 1), P.coeff k * (-Real.log (binMass d k))) -
        (∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreApprox d k)) +
      ((∑ k ∈ range (d + 1), P.coeff k * fairBinomialScoreApprox d k) -
        ((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * (V + Δ ^ 2) / (d : ℝ))) +
      (((1 / 2 : ℝ) * Real.log (Real.pi * (d : ℝ) / 2) + 2 * V / (d : ℝ) +
          2 * (μ - (d : ℝ) * β) ^ 2 / (d : ℝ)) -
        (gaussianMain n + (2 / (n : ℝ)) * (V - (n : ℝ) / 4 + (μ - (d : ℝ) * β) ^ 2))) := by
    linear_combination hsq_complete
  rw [hfinal_split]
  have htri4 : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc
    _ ≤ (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        (6000000000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        (1000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        (200 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
      (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hStepC hStepA) hStepB) hStepD)
    _ ≤ (10000000000 * K_all) * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
      have hnn : 0 ≤ K_all * ((1 + (r : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by positivity
      linarith

end BoundedSumEntropy
