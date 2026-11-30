import BoundedSumEntropy.ImprovedEstimates
import BoundedSumEntropy.ShannonCandidate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Section 5, Lemma 5.1: The endpoint comparison model and fair-binomial maximum

This file proves:
1. Discrete strict convexity of `k ↦ -log b_{d,β}(k)` for `0 < β < 1`.
2. Pairwise-averaging / Schur-convexity bound: among sums of `d` independent Bernoulli coins
   with fixed total mean `d * β`, any strictly convex test function on `{0, …, d}` has maximum
   expectation uniquely at the constant-bias binomial `Bin(d, β)`.
3. The Shepp–Olkin fair-binomial entropy maximum: for `1 ≤ d` and `β ∈ [0, 1]`,
   `H(Bin(d, β)) ≤ H(Bin(d, 1/2))`, with equality iff `β = 1/2`.
4. **Lemma 5.1**: In the endpoint comparison model, the expectation of `-log Q` is at most
   `log Z_{n,r}`, and when all ordinary inputs are endpoint coins, `H(S) ≤ log Z_{n,r}` with
   equality iff all ordinary inputs are fair endpoint coins and the distinguished input is
   `shannonInput m r`.
-/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-! ### 1. Biased binomial distribution and Poisson-binomial coin products -/

/-- The `Bin(d, β)` probability mass at `k`. -/
def biasedBinMass (d : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  (d.choose k : ℝ) * β ^ k * (1 - β) ^ (d - k)

/-- Shannon entropy of `Bin(d, β)`. -/
def biasedBinEntropy (d : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ range (d + 1), Real.negMulLog (biasedBinMass d β k)

/-- Generating polynomial of a single Bernoulli(`a`) coin on `{0, 1}`. -/
def coinPoly (a : ℝ) : ℝ[X] := C (1 - a) + C a * X

/-- Generating polynomial of a sum of `d` independent Bernoulli coins. -/
def coinProd {d : ℕ} (a : Fin d → ℝ) : ℝ[X] := ∏ i : Fin d, coinPoly (a i)

theorem biasedBinMass_nonneg {d k : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    0 ≤ biasedBinMass d β k := by
  unfold biasedBinMass
  have h1' : 0 ≤ 1 - β := sub_nonneg.mpr h1
  positivity

theorem biasedBinMass_pos {d k : ℕ} (hk : k ≤ d) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    0 < biasedBinMass d β k := by
  unfold biasedBinMass
  have hc : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h1' : 0 < 1 - β := sub_pos.mpr h1
  positivity

theorem biasedBinMass_sum (d : ℕ) (β : ℝ) :
    ∑ k ∈ range (d + 1), biasedBinMass d β k = 1 := by
  have h := add_pow β (1 - β) d
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply sum_congr rfl; intro k _
  unfold biasedBinMass; ring

theorem biasedBinMass_half (d k : ℕ) (hk : k ≤ d) :
    biasedBinMass d (1 / 2) k = binMass d k := by
  unfold biasedBinMass binMass
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, one_div, inv_pow, div_eq_mul_inv]

theorem biasedBinMass_symm {d k : ℕ} (hk : k ≤ d) (β : ℝ) :
    biasedBinMass d (1 - β) k = biasedBinMass d β (d - k) := by
  unfold biasedBinMass
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk, sub_sub_cancel]
  ring

theorem biasedBinEntropy_half (d : ℕ) : biasedBinEntropy d (1 / 2) = binEntropy d := by
  unfold biasedBinEntropy binEntropy
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro k _
  rw [biasedBinMass_half d k.val (Nat.le_of_lt_succ k.isLt)]

theorem biasedBinEntropy_symm (d : ℕ) (β : ℝ) :
    biasedBinEntropy d (1 - β) = biasedBinEntropy d β := by
  unfold biasedBinEntropy
  rw [← sum_range_reflect (fun k => Real.negMulLog (biasedBinMass d β k)) (d + 1)]
  apply sum_congr rfl; intro k hk
  have hk' : k ≤ d := by simp only [mem_range] at hk; omega
  rw [Nat.add_sub_cancel, biasedBinMass_symm hk' β]

theorem coinPoly_isLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : IsLaw 1 (coinPoly a) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coinPoly
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · intro k
    unfold coinPoly
    rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rcases k with _ | _ | k
    · simp; linarith
    · simp; linarith
    · simp
  · simp [coinPoly]

theorem coinProd_isLaw {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    IsLaw d (coinProd a) := by
  simpa [coinProd] using IsLaw.prod (s := univ) (fun i _ => coinPoly_isLaw (ha i).1 (ha i).2)

theorem coinProd_const_coeff (d : ℕ) (β : ℝ) (k : ℕ) :
    (coinProd (fun _ : Fin d => β)).coeff k = biasedBinMass d β k := by
  have hprod : coinProd (fun _ : Fin d => β) = (C β * X + C (1 - β)) ^ d := by
    unfold coinProd coinPoly
    rw [prod_const, card_univ, Fintype.card_fin]
    congr 1; ring
  rw [hprod, add_pow, finsetSum_coeff]
  by_cases hk : k ≤ d
  · rw [sum_eq_single k]
    · rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast C,
        show C (β ^ k) * X ^ k * C ((1 - β) ^ (d - k)) * C (d.choose k : ℝ) =
          C ((d.choose k : ℝ) * β ^ k * (1 - β) ^ (d - k)) * X ^ k by
          simp only [map_mul]; ring,
        coeff_C_mul_X_pow, ite_eq_left rfl]
      rfl
    · intro i hi hne
      rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast C,
        show C (β ^ i) * X ^ i * C ((1 - β) ^ (d - i)) * C (d.choose i : ℝ) =
          C ((d.choose i : ℝ) * β ^ i * (1 - β) ^ (d - i)) * X ^ i by
          simp only [map_mul]; ring,
        coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
    · intro hm; exact (hm (mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [sum_eq_zero]
    · unfold biasedBinMass
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    · intro i hi
      have hne : k ≠ i := by simp only [mem_range] at hi; omega
      rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast C,
        show C (β ^ i) * X ^ i * C ((1 - β) ^ (d - i)) * C (d.choose i : ℝ) =
          C ((d.choose i : ℝ) * β ^ i * (1 - β) ^ (d - i)) * X ^ i by
          simp only [map_mul]; ring,
        coeff_C_mul_X_pow, ite_eq_right hne]

/-! ### 2. Discrete strict convexity and pairwise averaging for Bernoulli sums -/

theorem negLog_biasedBinMass_strict_convex {d k : ℕ} (hk : k + 2 ≤ d)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    2 * (-Real.log (biasedBinMass d β (k + 1))) <
      (-Real.log (biasedBinMass d β k)) + (-Real.log (biasedBinMass d β (k + 2))) := by
  have hb0 := biasedBinMass_pos (show k ≤ d by omega) h0 h1
  have hb1 := biasedBinMass_pos (show k + 1 ≤ d by omega) h0 h1
  have hb2 := biasedBinMass_pos hk h0 h1
  have h1' : 0 < 1 - β := sub_pos.mpr h1
  -- Show `b(k) * b(k + 2) < b(k + 1) ^ 2`
  have hmul : biasedBinMass d β k * biasedBinMass d β (k + 2) < biasedBinMass d β (k + 1) ^ 2 := by
    unfold biasedBinMass
    have hpow : β ^ k * (1 - β) ^ (d - k) * (β ^ (k + 2) * (1 - β) ^ (d - (k + 2))) =
        (β ^ (k + 1) * (1 - β) ^ (d - (k + 1))) ^ 2 := by
      have hd1 : d - k = (d - (k + 1)) + 1 := by omega
      have hd2 : d - (k + 1) = (d - (k + 2)) + 1 := by omega
      rw [hd1, hd2]
      ring
    have hch : (d.choose k : ℝ) * (d.choose (k + 2) : ℝ) < (d.choose (k + 1) : ℝ) ^ 2 := by
      have h1_id : (d.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (d.choose k : ℝ) * ((d - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq d k
      have h2_id : (d.choose (k + 2) : ℝ) * (k + 2 : ℝ) =
          (d.choose (k + 1) : ℝ) * ((d - (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq d (k + 1)
      have hc1 : (0 : ℝ) < (d.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (show k + 1 ≤ d by omega)
      have hdk : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - k by omega)
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hlt : ((d - (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) < ((d - k : ℕ) : ℝ) * (k + 2 : ℝ) := by
        have hsub1 : ((d - (k + 1) : ℕ) : ℝ) = (d : ℝ) - k - 1 := by
          rw [Nat.cast_sub (show k + 1 ≤ d by omega)]; push_cast; ring
        have hsub0 : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := Nat.cast_sub (show k ≤ d by omega)
        rw [hsub1, hsub0]
        nlinarith [show (k : ℝ) + 2 ≤ (d : ℝ) by exact_mod_cast hk]
      have hmul_id : (d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * (((d - k : ℕ) : ℝ) * (k + 2 : ℝ)) =
          (d.choose (k + 1) : ℝ) ^ 2 * (((d - (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ)) := by
        calc
          (d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * (((d - k : ℕ) : ℝ) * (k + 2 : ℝ))
              = ((d.choose k : ℝ) * ((d - k : ℕ) : ℝ)) * ((d.choose (k + 2) : ℝ) * (k + 2 : ℝ)) := by ring
          _ = ((d.choose (k + 1) : ℝ) * (k + 1 : ℝ)) *
                ((d.choose (k + 1) : ℝ) * ((d - (k + 1) : ℕ) : ℝ)) := by rw [← h1_id, h2_id]
          _ = (d.choose (k + 1) : ℝ) ^ 2 * (((d - (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ)) := by ring
      have hpos : (0 : ℝ) < ((d - k : ℕ) : ℝ) * (k + 2 : ℝ) := mul_pos hdk hk2
      have hlt2 := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hc1)
      nlinarith
    have hpos_pow : 0 < (β ^ (k + 1) * (1 - β) ^ (d - (k + 1))) ^ 2 := by positivity
    calc
      (d.choose k : ℝ) * β ^ k * (1 - β) ^ (d - k) *
          ((d.choose (k + 2) : ℝ) * β ^ (k + 2) * (1 - β) ^ (d - (k + 2)))
          = ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) *
              (β ^ k * (1 - β) ^ (d - k) * (β ^ (k + 2) * (1 - β) ^ (d - (k + 2)))) := by ring
      _ = ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) * (β ^ (k + 1) * (1 - β) ^ (d - (k + 1))) ^ 2 := by
        rw [hpow]
      _ < (d.choose (k + 1) : ℝ) ^ 2 * (β ^ (k + 1) * (1 - β) ^ (d - (k + 1))) ^ 2 :=
        mul_lt_mul_of_pos_right hch hpos_pow
      _ = ((d.choose (k + 1) : ℝ) * β ^ (k + 1) * (1 - β) ^ (d - (k + 1))) ^ 2 := by ring
  have hlog := Real.log_lt_log (mul_pos hb0 hb2) hmul
  rw [Real.log_mul hb0.ne' hb2.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Pairwise averaging identity for a product of two Bernoulli coins multiplied by a law `R`. -/
private theorem coin_pair_average_diff {d : ℕ} {R : ℝ[X]} (hR : IsLaw d R)
    (x y : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ range (d + 3), (coinPoly ((x + y) / 2) * coinPoly ((x + y) / 2) * R).coeff k * f k) -
      (∑ k ∈ range (d + 3), (coinPoly x * coinPoly y * R).coeff k * f k) =
      ((x - y) / 2) ^ 2 * ∑ k ∈ range (d + 1), R.coeff k * (f (k + 2) - 2 * f (k + 1) + f k) := by
  have hpoly : coinPoly ((x + y) / 2) * coinPoly ((x + y) / 2) - coinPoly x * coinPoly y =
      C (((x - y) / 2) ^ 2) * (1 - C 2 * X + X ^ 2) := by
    ext n
    unfold coinPoly
    rw [coeff_sub, coeff_mul, coeff_mul, coeff_C_mul]
    rcases n with _ | _ | _ | n
    · simp; ring
    · simp [Finset.Nat.sum_antidiagonal_succ, coeff_one, coeff_X]; ring
    · simp [Finset.Nat.sum_antidiagonal_succ, coeff_one, coeff_X, coeff_X_pow]; ring
    · have h0 (a b : ℝ) :
          ∑ p ∈ Finset.antidiagonal (n + 3), (C (1 - a) + C a * X).coeff p.1 * (C (1 - b) + C b * X).coeff p.2 = 0 := by
        apply sum_eq_zero; intro p hp
        have hsum : p.1 + p.2 = n + 3 := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 ≤ 1
        · have h2 : 2 ≤ p.2 := by omega
          have hz : (C (1 - b) + C b * X).coeff p.2 = 0 := by
            rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]; simp [show p.2 ≠ 0 by omega, show 1 ≠ p.2 by omega]
          rw [hz, mul_zero]
        · have hz : (C (1 - a) + C a * X).coeff p.1 = 0 := by
            rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]; simp [show p.1 ≠ 0 by omega, show 1 ≠ p.1 by omega]
          rw [hz, zero_mul]
      rw [h0, h0, sub_self, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
      simp
  rw [← sum_sub_distrib]
  have hsub (k : ℕ) :
      (coinPoly ((x + y) / 2) * coinPoly ((x + y) / 2) * R).coeff k * f k -
        (coinPoly x * coinPoly y * R).coeff k * f k =
      ((x - y) / 2) ^ 2 * ((1 - C 2 * X + X ^ 2) * R).coeff k * f k := by
    rw [← sub_mul, ← coeff_sub, ← sub_mul, hpoly, mul_assoc, coeff_C_mul]
  simp_rw [hsub, mul_assoc, ← mul_sum]
  congr 1
  have h1 : (∑ k ∈ range (d + 3), ((1 - C 2 * X + X ^ 2) * R).coeff k * f k) =
      (∑ k ∈ range (d + 3), R.coeff k * f k) -
      2 * (∑ k ∈ range (d + 3), (X * R).coeff k * f k) +
      (∑ k ∈ range (d + 3), (X ^ 2 * R).coeff k * f k) := by
    have hpt (k : ℕ) : ((1 - C 2 * X + X ^ 2) * R).coeff k * f k =
        R.coeff k * f k - 2 * ((X * R).coeff k * f k) + (X ^ 2 * R).coeff k * f k := by
      rw [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul]
      ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h1]
  have hs0 : (∑ k ∈ range (d + 3), R.coeff k * f k) = ∑ k ∈ range (d + 1), R.coeff k * f k := by
    symm; rw [sum_subset (range_mono (show d + 1 ≤ d + 3 by omega))]
    intro k _ hk
    have hgt : d < k := by simp only [mem_range] at hk; omega
    rw [coeff_eq_zero_of_natDegree_lt (hR.degree_le.trans_lt hgt), zero_mul]
  have hs1 : (∑ k ∈ range (d + 3), (X * R).coeff k * f k) =
      ∑ k ∈ range (d + 1), R.coeff k * f (k + 1) := by
    rw [sum_range_succ']
    simp only [coeff_X_mul_zero, zero_mul, add_zero, coeff_X_mul]
    symm; rw [sum_subset (range_mono (show d + 1 ≤ d + 2 by omega))]
    intro k _ hk
    have hgt : d < k := by simp only [mem_range] at hk; omega
    rw [coeff_eq_zero_of_natDegree_lt (hR.degree_le.trans_lt hgt), zero_mul]
  have hs2 : (∑ k ∈ range (d + 3), (X ^ 2 * R).coeff k * f k) =
      ∑ k ∈ range (d + 1), R.coeff k * f (k + 2) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [coeff_X_pow_mul', show ¬2 ≤ 0 by omega, show ¬2 ≤ 1 by omega, ite_false,
      zero_mul, add_zero, show ∀ k, 2 ≤ k + 1 + 1 by intro; omega, ite_true,
      show ∀ k, k + 1 + 1 - 2 = k by intro; omega]
  rw [hs0, hs1, hs2, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro k _; ring

/-- For any strictly convex test function `f` on `{0, …, d}`, among all `d`-coin Bernoulli sums
with fixed total mean `d * β` (`0 < β < 1`), the expectation of `f` is maximized uniquely at
the constant-bias binomial `Bin(d, β)`. -/
theorem coinProd_strict_convex_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (f : ℕ → ℝ) (hf : ∀ k, k + 2 ≤ d → 2 * f (k + 1) < f k + f (k + 2))
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hsum : ∑ i, a i = (d : ℝ) * β) :
    (∑ k ∈ range (d + 1), (coinProd a).coeff k * f k) ≤
      (∑ k ∈ range (d + 1), biasedBinMass d β k * f k) ∧
    ((∑ k ∈ range (d + 1), (coinProd a).coeff k * f k) =
      (∑ k ∈ range (d + 1), biasedBinMass d β k * f k) ↔ ∀ i, a i = β) := by
  classical
  -- Helper: single pairwise averaging step strictly increases `Φ` whenever `a i ≠ a j`
  let Φ (b : Fin d → ℝ) : ℝ := ∑ k ∈ range (d + 1), (coinProd b).coeff k * f k
  have hstep (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (i j : Fin d) (hij : i ≠ j)
      (hneq : b i ≠ b j) :
      let m := (b i + b j) / 2
      let b' : Fin d → ℝ := fun l => if l = i ∨ l = j then m else b l
      (∀ l, 0 ≤ b' l ∧ b' l ≤ 1) ∧ (∑ l, b' l = ∑ l, b l) ∧ Φ b < Φ b' := by
    dsimp only
    let m := (b i + b j) / 2
    let b' : Fin d → ℝ := fun l => if l = i ∨ l = j then m else b l
    have hm0 : 0 ≤ m := by dsimp [m]; linarith [(hb i).1, (hb j).1]
    have hm1 : m ≤ 1 := by dsimp [m]; linarith [(hb i).2, (hb j).2]
    refine ⟨fun l => by change 0 ≤ (if l = i ∨ l = j then m else b l) ∧ (if l = i ∨ l = j then m else b l) ≤ 1; split_ifs; exact ⟨hm0, hm1⟩; exact hb l, ?_, ?_⟩
    · have h1 : (∑ l, b' l) = b' i + b' j + ∑ l ∈ (univ.erase i).erase j, b' l := by
        rw [← add_sum_erase univ b' (mem_univ i),
          ← add_sum_erase (univ.erase i) b' (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
        ring
      have h2 : (∑ l, b l) = b i + b j + ∑ l ∈ (univ.erase i).erase j, b l := by
        rw [← add_sum_erase univ b (mem_univ i),
          ← add_sum_erase (univ.erase i) b (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
        ring
      rw [h1, h2]
      have hbi : b' i = m := by simp [b']
      have hbj : b' j = m := by simp [b']
      have hrest : ∑ l ∈ (univ.erase i).erase j, b' l = ∑ l ∈ (univ.erase i).erase j, b l := by
        apply sum_congr rfl; intro l hl
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [b', hli, hlj]
      rw [hbi, hbj, hrest]; dsimp [m]; ring
    · -- Factor out `{i, j}` from `coinProd`
      have hd2 : 2 ≤ d := by
        have := Fintype.card_le_of_injective (fun t : Bool => if t then i else j) (by
          intro t1 t2 h; cases t1 <;> cases t2 <;> simp_all [hij.symm])
        simpa using this
      let Srest : Finset (Fin d) := (univ.erase i).erase j
      have hcard : Srest.card = d - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      let R : ℝ[X] := ∏ l ∈ Srest, coinPoly (b l)
      have hR : IsLaw (d - 2) R := by
        have h := IsLaw.prod (s := Srest) (fun l _ => coinPoly_isLaw (hb l).1 (hb l).2)
        simpa [hcard, R] using h
      have hP : coinProd b = coinPoly (b i) * coinPoly (b j) * R := by
        unfold coinProd
        rw [← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), mul_assoc]
      have hP' : coinProd b' = coinPoly m * coinPoly m * R := by
        unfold coinProd
        rw [← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), mul_assoc]
        have hbi : b' i = m := by simp [b']
        have hbj : b' j = m := by simp [b']
        rw [hbi, hbj]
        congr 2; apply prod_congr rfl; intro l hl
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [b', hli, hlj]
      have hd_eq : d - 2 + 3 = d + 1 := by omega
      have hdiff := coin_pair_average_diff hR (b i) (b j) f
      rw [hd_eq] at hdiff
      have hΦ : Φ b' - Φ b = ((b i - b j) / 2) ^ 2 *
          ∑ k ∈ range (d - 2 + 1), R.coeff k * (f (k + 2) - 2 * f (k + 1) + f k) := by
        dsimp [Φ]; rw [hP', hP]; exact hdiff
      have hsq_pos : 0 < ((b i - b j) / 2) ^ 2 := by
        apply sq_pos_of_ne_zero; intro h; exact hneq (by linarith)
      have hsum_pos : 0 < ∑ k ∈ range (d - 2 + 1), R.coeff k * (f (k + 2) - 2 * f (k + 1) + f k) := by
        have hex : ∃ k ∈ range (d - 2 + 1), 0 < R.coeff k := by
          by_contra h
          push Not at h
          have hz : ∑ k ∈ range (d - 2 + 1), R.coeff k = 0 :=
            sum_eq_zero fun k hk => le_antisymm (h k hk) (hR.nonneg k)
          linarith [hR.sum_coeff]
        obtain ⟨k0, hk0, hk0_pos⟩ := hex
        apply sum_pos'
        · intro k hk
          have hk' : k + 2 ≤ d := by simp only [mem_range] at hk; omega
          exact mul_nonneg (hR.nonneg k) (by linarith [hf k hk'])
        · refine ⟨k0, hk0, mul_pos hk0_pos ?_⟩
          have hk' : k0 + 2 ≤ d := by simp only [mem_range] at hk0; omega
          linarith [hf k0 hk']
      linarith [mul_pos hsq_pos hsum_pos]
  -- Continuity of `Φ` on the compact simplex slice `S`
  let S : Set (Fin d → ℝ) := { b | (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧ ∑ i, b i = (d : ℝ) * β }
  have hS_ne : Set.Nonempty S := ⟨fun _ => β, fun _ => ⟨h0.le, h1.le⟩, by simp⟩
  have hS_compact : IsCompact S := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed { b : Fin d → ℝ | ∑ i, b i = (d : ℝ) * β } :=
      isClosed_eq (continuous_finsetSum univ fun i _ => continuous_apply i) continuous_const
    have hS_eq : S = (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) ∩
        { b : Fin d → ℝ | ∑ i, b i = (d : ℝ) * β } := by
      ext b; simp [S, Set.mem_Icc, Pi.le_def, forall_and]
    rw [hS_eq]; exact hcube.inter_right hclosed
  have hΦ_cont : Continuous Φ := by
    -- Show `b ↦ (coinProd b).coeff k` is continuous for every `k` by induction on `Finset`
    have hcoeff_cont : ∀ (s : Finset (Fin d)) (k : ℕ),
        Continuous (fun b : Fin d → ℝ => (∏ i ∈ s, coinPoly (b i)).coeff k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro k; simp only [prod_empty]; exact continuous_const
      | insert i s hi ih =>
        intro k
        have hrew (b : Fin d → ℝ) :
            (∏ l ∈ insert i s, coinPoly (b l)).coeff k =
              (1 - b i) * (∏ l ∈ s, coinPoly (b l)).coeff k +
                b i * (if k = 0 then 0 else (∏ l ∈ s, coinPoly (b l)).coeff (k - 1)) := by
          rw [prod_insert hi, coinPoly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
          cases k with
          | zero => simp
          | succ k => simp
        simp_rw [hrew]
        refine ((continuous_const.sub (continuous_apply i)).mul (ih k)).add
          ((continuous_apply i).mul ?_)
        split_ifs
        · exact continuous_const
        · exact ih (k - 1)
    exact continuous_finsetSum _ fun k _ => (hcoeff_cont univ k).mul continuous_const
  obtain ⟨bStar, hbStar_mem, hbStar_max⟩ := hS_compact.exists_isMaxOn hS_ne hΦ_cont.continuousOn
  have hbStar_const : ∀ i, bStar i = β := by
    have hall_eq : ∀ i j : Fin d, bStar i = bStar j := by
      intro i j
      by_contra hneq
      have hij : i ≠ j := fun h => hneq (congrArg bStar h)
      obtain ⟨hb', hsum', hlt⟩ := hstep bStar hbStar_mem.1 i j hij hneq
      have hmem' : (fun l => if l = i ∨ l = j then (bStar i + bStar j) / 2 else bStar l) ∈ S :=
        ⟨hb', hsum'.trans hbStar_mem.2⟩
      have hle : Φ (fun l => if l = i ∨ l = j then (bStar i + bStar j) / 2 else bStar l) ≤ Φ bStar :=
        hbStar_max hmem'
      linarith
    intro i
    have hsum_eq : ∑ j : Fin d, bStar j = (d : ℝ) * bStar i := by
      rw [sum_congr rfl fun j _ => hall_eq j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact mul_left_cancel₀ hd_ne (hsum_eq.symm.trans hbStar_mem.2)
  have hΦ_const : Φ (fun _ => β) = ∑ k ∈ range (d + 1), biasedBinMass d β k * f k := by
    dsimp [Φ]; apply sum_congr rfl; intro k _; rw [coinProd_const_coeff]
  have hΦ_star : Φ bStar = ∑ k ∈ range (d + 1), biasedBinMass d β k * f k := by
    rw [show bStar = (fun _ => β) from funext hbStar_const, hΦ_const]
  have ha_mem : a ∈ S := ⟨ha, hsum⟩
  refine ⟨?_, ?_⟩
  · rw [← hΦ_star]; exact hbStar_max ha_mem
  · constructor
    · intro heq
      by_contra hnot
      push Not at hnot
      -- Not all equal to `β`, so two entries differ
      have hex : ∃ i j : Fin d, a i ≠ a j := by
        by_contra hall
        push Not at hall
        obtain ⟨i0, hi0⟩ := hnot
        have hsum_eq : ∑ j : Fin d, a j = (d : ℝ) * a i0 := by
          rw [sum_congr rfl fun j _ => hall j i0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        exact hi0 (mul_left_cancel₀ hd_ne (hsum_eq.symm.trans hsum))
      obtain ⟨i, j, hneq⟩ := hex
      obtain ⟨hb', hsum', hlt⟩ := hstep a ha i j (fun h => hneq (congrArg a h)) hneq
      have hmem' : (fun l => if l = i ∨ l = j then (a i + a j) / 2 else a l) ∈ S :=
        ⟨hb', hsum'.trans hsum⟩
      have hle' : Φ (fun l => if l = i ∨ l = j then (a i + a j) / 2 else a l) ≤ Φ bStar :=
        hbStar_max hmem'
      rw [hΦ_star] at hle'
      linarith [show Φ a = ∑ k ∈ range (d + 1), biasedBinMass d β k * f k from heq]
    · intro hconst
      rw [show a = (fun _ => β) from funext hconst]
      exact hΦ_const

/-! ### 3. Shepp–Olkin fair-binomial entropy maximum -/

private theorem hasDerivAt_biasedBinMass (d k : ℕ) (β : ℝ) :
    HasDerivAt (fun x => biasedBinMass d x k)
      ((d : ℝ) * ((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) -
        biasedBinMass (d - 1) β k)) β := by
  unfold biasedBinMass
  have h1 : HasDerivAt (fun x => (d.choose k : ℝ) * x ^ k * (1 - x) ^ (d - k))
      ((d.choose k : ℝ) * ((k : ℝ) * β ^ (k - 1)) * (1 - β) ^ (d - k) +
        (d.choose k : ℝ) * β ^ k * (((d - k : ℕ) : ℝ) * (1 - β) ^ (d - k - 1) * (-1))) β := by
    have hp1 : HasDerivAt (fun x : ℝ => (d.choose k : ℝ) * x ^ k)
        ((d.choose k : ℝ) * ((k : ℝ) * β ^ (k - 1))) β :=
      (hasDerivAt_pow k β).const_mul _
    have hp2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (d - k))
        (((d - k : ℕ) : ℝ) * (1 - β) ^ (d - k - 1) * (-1)) β := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) β := by
        simpa using (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id β)
      exact (hasDerivAt_pow (d - k) (1 - β)).comp β hsub
    exact hp1.mul hp2
  convert h1 using 1
  rcases d with _ | d
  · rcases k with _ | k <;> simp [Nat.choose_zero_succ]
  · simp only [Nat.add_sub_cancel]
    have hterm1 : (d + 1).choose k * k = if 1 ≤ k then (d + 1) * d.choose (k - 1) else 0 := by
      rcases k with _ | k
      · simp
      · simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
        have := Nat.add_one_mul_choose_eq d k
        linarith
    have hterm2 : (d + 1).choose k * (d + 1 - k) = (d + 1) * d.choose k := by
      by_cases hk : k ≤ d
      · have h := Nat.choose_succ_right_eq (d + 1) k
        have h2 := Nat.add_one_mul_choose_eq d k
        -- `(d+1).choose k * (d + 1 - k) = (d+1).choose (k+1) * (k+1) = (d+1) * d.choose k`
        linarith
      · have hlt : d < k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
        by_cases hk1 : k = d + 1
        · subst hk1; simp
        · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    have hterm1R : (((d + 1).choose k : ℝ) * (k : ℝ)) =
        if 1 ≤ k then ((d + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ) else 0 := by
      split_ifs with hk
      · exact_mod_cast (by simpa [hk] using hterm1)
      · exact_mod_cast (by simpa [hk] using hterm1)
    have hterm2R : (((d + 1).choose k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) =
        ((d + 1 : ℕ) : ℝ) * (d.choose k : ℝ) := by
      exact_mod_cast hterm2
    have heq1 : ((d + 1).choose k : ℝ) * ((k : ℝ) * β ^ (k - 1)) * (1 - β) ^ (d + 1 - k) =
        ((d + 1 : ℕ) : ℝ) * (if 1 ≤ k then (d.choose (k - 1) : ℝ) * β ^ (k - 1) * (1 - β) ^ (d - (k - 1)) else 0) := by
      rw [show ((d + 1).choose k : ℝ) * ((k : ℝ) * β ^ (k - 1)) * (1 - β) ^ (d + 1 - k) =
          (((d + 1).choose k : ℝ) * (k : ℝ)) * β ^ (k - 1) * (1 - β) ^ (d + 1 - k) by ring, hterm1R]
      split_ifs with hk
      · have hsub : d + 1 - k = d - (k - 1) := by omega
        rw [hsub]; ring
      · simp
    have heq2 : ((d + 1).choose k : ℝ) * β ^ k * (((d + 1 - k : ℕ) : ℝ) * (1 - β) ^ (d + 1 - k - 1) * -1) =
        -(((d + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * β ^ k * (1 - β) ^ (d - k))) := by
      have hsub : d + 1 - k - 1 = d - k := by omega
      rw [hsub,
        show ((d + 1).choose k : ℝ) * β ^ k * (((d + 1 - k : ℕ) : ℝ) * (1 - β) ^ (d - k) * -1) =
          -((((d + 1).choose k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) * β ^ k * (1 - β) ^ (d - k)) by ring,
        hterm2R]
      ring
    rw [heq1, heq2]; ring

/-- First derivative of `β ↦ biasedBinEntropy d β` on `(0, 1)` for `1 ≤ d`. -/
private theorem hasDerivAt_biasedBinEntropy {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    HasDerivAt (fun x => biasedBinEntropy d x)
      (-(d : ℝ) * Real.log (β / (1 - β)) -
        (d : ℝ) * ∑ k ∈ range d, biasedBinMass (d - 1) β k *
          Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) β := by
  have h1' : 0 < 1 - β := sub_pos.mpr h1
  -- Differentiate term by term: `(negMulLog (b_k x))' = -b_k'(x) * (log (b_k x) + 1)`
  have hterm (k : ℕ) (hk : k ∈ range (d + 1)) :
      HasDerivAt (fun x => Real.negMulLog (biasedBinMass d x k))
        (-((d : ℝ) * ((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) -
            biasedBinMass (d - 1) β k)) * (Real.log (biasedBinMass d β k) + 1)) β := by
    have hk' : k ≤ d := by simp only [mem_range] at hk; omega
    have hb_pos := biasedBinMass_pos hk' h0 h1
    have hlog : HasDerivAt (fun x => -x * Real.log x) (-(Real.log (biasedBinMass d β k) + 1))
        (biasedBinMass d β k) := by
      have h := (hasDerivAt_id (biasedBinMass d β k)).fun_neg.fun_mul (Real.hasDerivAt_log hb_pos.ne')
      convert h using 1
      · funext x; rfl
      · simp only [id_eq]; field_simp [hb_pos.ne']; ring
    have hcomp := HasDerivAt.comp β hlog (hasDerivAt_biasedBinMass d k β)
    have hfun : (fun x => Real.negMulLog (biasedBinMass d x k)) =
        (fun x => -x * Real.log x) ∘ (fun x => biasedBinMass d x k) := by
      funext x; simp [Real.negMulLog_def]
    rw [hfun]
    convert hcomp using 1; ring
  have hsum := HasDerivAt.fun_sum (u := range (d + 1)) hterm
  change HasDerivAt (fun x => ∑ k ∈ range (d + 1), Real.negMulLog (biasedBinMass d x k)) _ β
  convert hsum using 1
  -- Simplify the telescoping sum by summation by parts
  have htelescope (f : ℕ → ℝ) :
      (∑ k ∈ range (d + 1),
        ((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) - biasedBinMass (d - 1) β k) * f k) =
      ∑ k ∈ range d, biasedBinMass (d - 1) β k * (f (k + 1) - f k) := by
    simp_rw [sub_mul, sum_sub_distrib]
    have h1 : (∑ k ∈ range (d + 1), (if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) * f k) =
        ∑ k ∈ range d, biasedBinMass (d - 1) β k * f (k + 1) := by
      rw [sum_range_succ']
      simp
    have h2 : (∑ k ∈ range (d + 1), biasedBinMass (d - 1) β k * f k) =
        ∑ k ∈ range d, biasedBinMass (d - 1) β k * f k := by
      rw [sum_range_succ]
      have hzero : biasedBinMass (d - 1) β d = 0 := by
        unfold biasedBinMass
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
      rw [hzero, zero_mul, add_zero]
    rw [h1, h2, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hrhs : (∑ k ∈ range (d + 1),
      -((d : ℝ) * ((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) - biasedBinMass (d - 1) β k)) *
        (Real.log (biasedBinMass d β k) + 1)) =
      -(d : ℝ) * ∑ k ∈ range d, biasedBinMass (d - 1) β k *
        (Real.log (biasedBinMass d β (k + 1)) - Real.log (biasedBinMass d β k)) := by
    have hpull : ∀ k, -((d : ℝ) * ((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) -
        biasedBinMass (d - 1) β k)) * (Real.log (biasedBinMass d β k) + 1) =
        -(d : ℝ) * (((if 1 ≤ k then biasedBinMass (d - 1) β (k - 1) else 0) -
          biasedBinMass (d - 1) β k) * (Real.log (biasedBinMass d β k) + 1)) := fun _ => by ring
    simp_rw [hpull, ← mul_sum, htelescope]
    congr 1; apply sum_congr rfl; intro k _; ring
  rw [hrhs]
  have hlog_ratio (k : ℕ) (hk : k ∈ range d) :
      Real.log (biasedBinMass d β (k + 1)) - Real.log (biasedBinMass d β k) =
        Real.log (β / (1 - β)) + Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have hk' : k < d := mem_range.mp hk
    have hb0 := biasedBinMass_pos (show k ≤ d by omega) h0 h1
    have hb1 := biasedBinMass_pos (show k + 1 ≤ d by omega) h0 h1
    have hch : (d.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (d.choose k : ℝ) * ((d - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq d k
    have hratio : biasedBinMass d β (k + 1) / biasedBinMass d β k =
        (β / (1 - β)) * (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      unfold biasedBinMass
      have hc0 : (d.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show k ≤ d by omega)).ne'
      have hdsub : d - k = (d - (k + 1)) + 1 := by omega
      rw [hdsub, pow_succ, pow_succ]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hch' : (d.choose (k + 1) : ℝ) = (d.choose k : ℝ) * (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff hk1_ne]; push_cast; exact hch
      rw [hch']
      have hdk_eq : ((d - k : ℕ) : ℝ) = ((d - (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hdsub
      field_simp [hc0, h0.ne', h1'.ne']
      exact hdk_eq
    rw [← Real.log_div hb1.ne' hb0.ne', hratio,
      Real.log_mul (div_pos h0 h1').ne' (div_pos (by exact_mod_cast (show 0 < d - k by omega)) (by positivity)).ne']
  conv_rhs => rw [sum_congr rfl fun k hk => by rw [hlog_ratio k hk, mul_add], sum_add_distrib, ← sum_mul]
  have hsum_mass : ∑ k ∈ range d, biasedBinMass (d - 1) β k = 1 := by
    simpa [Nat.sub_add_cancel hd] using biasedBinMass_sum (d - 1) β
  rw [hsum_mass, one_mul]; ring

/-- Second derivative of `β ↦ biasedBinEntropy d β` is strictly negative on `(0, 1)` for `1 ≤ d`. -/
private theorem biasedBinEntropy_deriv_strictAnti {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun β => -(d : ℝ) * Real.log (β / (1 - β)) -
        (d : ℝ) * ∑ k ∈ range d, biasedBinMass (d - 1) β k *
          Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) (Set.Ioo 0 1) := by
  let g' (β : ℝ) : ℝ := -(d : ℝ) * Real.log (β / (1 - β)) -
      (d : ℝ) * ∑ k ∈ range d, biasedBinMass (d - 1) β k *
        Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hderiv (β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
      ∃ v, HasDerivAt g' v β ∧ v < 0 := by
    obtain ⟨h0, h1⟩ := hβ
    have h1' : 0 < 1 - β := sub_pos.mpr h1
    have hlog_d : HasDerivAt (fun x => -(d : ℝ) * Real.log (x / (1 - x)))
        (-(d : ℝ) / (β * (1 - β))) β := by
      have hdiv : HasDerivAt (fun x => x / (1 - x)) (1 / (1 - β) ^ 2) β := by
        have h := (hasDerivAt_id β).fun_div ((hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id β)) h1'.ne'
        convert h using 1
        · funext x; rfl
        · simp only [id_eq]; ring
      have hcomp := HasDerivAt.comp β (Real.hasDerivAt_log (div_pos h0 h1').ne') hdiv
      have hmul := hcomp.const_mul (-(d : ℝ))
      change HasDerivAt (fun x => -(d : ℝ) * (Real.log ∘ fun y => y / (1 - y)) x) _ β
      convert hmul using 1
      field_simp [h0.ne', h1'.ne']
    rcases eq_or_lt_of_le hd with rfl | hd2
    · -- `d = 1`: the sum is constant `0`
      refine ⟨-(1 : ℝ) / (β * (1 - β)), ?_, by exact div_neg_of_neg_of_pos (by norm_num) (mul_pos h0 h1')⟩
      have hfun : g' = fun x => -(1 : ℝ) * Real.log (x / (1 - x)) := by
        funext x; simp [g']
      rw [hfun]; simpa using hlog_d
    · -- `d ≥ 2`: differentiate the sum and apply `log(1 + x) < x`
      have hsum_d : HasDerivAt
          (fun x => ∑ k ∈ range d, biasedBinMass (d - 1) x k *
            Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
          (∑ k ∈ range d, ((d - 1 : ℕ) : ℝ) *
            ((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) - biasedBinMass (d - 2) β k) *
            Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) β := by
        apply HasDerivAt.fun_sum; intro k _
        have h := (hasDerivAt_biasedBinMass (d - 1) k β).mul_const
          (Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
        simpa [show d - 1 - 1 = d - 2 by omega] using h
      refine ⟨-(d : ℝ) / (β * (1 - β)) - (d : ℝ) *
          (∑ k ∈ range d, ((d - 1 : ℕ) : ℝ) *
            ((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) - biasedBinMass (d - 2) β k) *
            Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))),
        hlog_d.sub (hsum_d.const_mul (d : ℝ)), ?_⟩
      -- Rewrite the second sum by summation by parts
      let c (k : ℕ) : ℝ := Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
      have htelescope :
          (∑ k ∈ range d, ((d - 1 : ℕ) : ℝ) *
            ((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) - biasedBinMass (d - 2) β k) * c k) =
          -((d - 1 : ℕ) : ℝ) * ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1)) := by
        have hpull : ∀ k, ((d - 1 : ℕ) : ℝ) *
            ((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) - biasedBinMass (d - 2) β k) * c k =
            ((d - 1 : ℕ) : ℝ) * (((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) -
              biasedBinMass (d - 2) β k) * c k) := fun _ => by ring
        simp_rw [hpull, ← mul_sum, sub_mul, sum_sub_distrib]
        have hA : (∑ k ∈ range d, (if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) * c k) =
            ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * c (k + 1) := by
          rw [show d = (d - 1) + 1 by omega, sum_range_succ']
          simp
        have hB : (∑ k ∈ range d, biasedBinMass (d - 2) β k * c k) =
            ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * c k := by
          have hz : biasedBinMass (d - 2) β (d - 1) = 0 := by
            unfold biasedBinMass
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
          have hrange : range d = range ((d - 1) + 1) := congrArg range (by omega)
          rw [hrange, sum_range_succ, hz, zero_mul, add_zero]
        rw [hA, hB, ← sum_sub_distrib]
        have hneg : ∑ k ∈ range (d - 1), (biasedBinMass (d - 2) β k * c (k + 1) - biasedBinMass (d - 2) β k * c k) =
            -(∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1))) := by
          rw [← sum_neg_distrib]; apply sum_congr rfl; intro k _; ring
        rw [hneg]; ring
      change -(d : ℝ) / (β * (1 - β)) - (d : ℝ) *
        (∑ k ∈ range d, ((d - 1 : ℕ) : ℝ) *
          ((if 1 ≤ k then biasedBinMass (d - 2) β (k - 1) else 0) - biasedBinMass (d - 2) β k) * c k) < 0
      rw [htelescope]
      -- Bound `c k - c (k + 1) < 1 / (k + 1) + 1 / (d - 1 - k)` strictly for every `k < d - 1`
      have hcdiff (k : ℕ) (hk : k ∈ range (d - 1)) :
          c k - c (k + 1) < 1 / ((k + 1 : ℕ) : ℝ) + 1 / (((d - 1 - k : ℕ) : ℝ)) := by
        have hk' : k < d - 1 := mem_range.mp hk
        have ha1 : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - k by omega)
        have ha2 : (0 : ℝ) < ((d - (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - (k + 1) by omega)
        have hb1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hb2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlog1 : c k - c (k + 1) =
            Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) +
            Real.log (((d - k : ℕ) : ℝ) / ((d - (k + 1) : ℕ) : ℝ)) := by
          dsimp [c]
          rw [Real.log_div ha1.ne' hb1.ne', Real.log_div ha2.ne' hb2.ne',
            Real.log_div hb2.ne' hb1.ne', Real.log_div ha1.ne' ha2.ne']
          ring
        rw [hlog1]
        have hlt1 : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_lt_sub_one_of_pos (div_pos hb2 hb1) (by
            rw [ne_eq, div_eq_one_iff_eq hb1.ne']; exact_mod_cast (show k + 2 ≠ k + 1 by omega))
          have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hb1.ne']; ring
          linarith
        have hlt2 : Real.log (((d - k : ℕ) : ℝ) / ((d - (k + 1) : ℕ) : ℝ)) <
            1 / ((d - 1 - k : ℕ) : ℝ) := by
          have hsub_eq : d - (k + 1) = d - 1 - k := by omega
          rw [hsub_eq]
          have hpos : (0 : ℝ) < ((d - 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 - k by omega)
          have h1 := Real.log_lt_sub_one_of_pos (div_pos ha1 hpos) (by
            rw [ne_eq, div_eq_one_iff_eq hpos.ne']; exact_mod_cast (show d - k ≠ d - 1 - k by omega))
          have hsub : ((d - k : ℕ) : ℝ) / ((d - 1 - k : ℕ) : ℝ) - 1 = 1 / ((d - 1 - k : ℕ) : ℝ) := by
            have hdk : ((d - k : ℕ) : ℝ) = ((d - 1 - k : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show d - k = (d - 1 - k) + 1 by omega)
            rw [hdk]; field_simp [hpos.ne']; ring
          linarith
        linarith
      have hsum_lt :
          (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1))) <
          ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k *
            (1 / ((k + 1 : ℕ) : ℝ) + 1 / ((d - 1 - k : ℕ) : ℝ)) := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
        intro k hk
        have hk' : k ≤ d - 2 := by simp only [mem_range] at hk; omega
        exact mul_lt_mul_of_pos_left (hcdiff k hk) (biasedBinMass_pos hk' h0 h1)
      -- Exact evaluation of the two reciprocal-moment sums
      have hrec1 : ((d - 1 : ℕ) : ℝ) *
          (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (1 / ((k + 1 : ℕ) : ℝ))) ≤ 1 / β := by
        rw [mul_sum]
        have hpt (k : ℕ) (hk : k ∈ range (d - 1)) :
            ((d - 1 : ℕ) : ℝ) * (biasedBinMass (d - 2) β k * (1 / ((k + 1 : ℕ) : ℝ))) =
              biasedBinMass (d - 1) β (k + 1) / β := by
          unfold biasedBinMass
          have hch : ((d - 1 : ℕ) : ℝ) * ((d - 2).choose k : ℝ) =
              ((d - 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            have := Nat.add_one_mul_choose_eq (d - 2) k
            have hsub : d - 2 + 1 = d - 1 := by omega
            rw [hsub] at this
            exact_mod_cast this
          have hdsub : d - 1 - (k + 1) = d - 2 - k := by omega
          rw [hdsub, pow_succ]
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h0.ne', hk1_ne]
          linear_combination hch
        rw [sum_congr rfl hpt, ← sum_div]
        apply div_le_div_of_nonneg_right _ h0.le
        have htot := biasedBinMass_sum (d - 1) β
        rw [show d - 1 + 1 = (d - 1) + 1 from rfl, sum_range_succ'] at htot
        linarith [biasedBinMass_nonneg (d := d - 1) (k := 0) h0.le h1.le]
      have hrec2 : ((d - 1 : ℕ) : ℝ) *
          (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (1 / ((d - 1 - k : ℕ) : ℝ))) ≤ 1 / (1 - β) := by
        rw [mul_sum]
        have hpt (k : ℕ) (hk : k ∈ range (d - 1)) :
            ((d - 1 : ℕ) : ℝ) * (biasedBinMass (d - 2) β k * (1 / ((d - 1 - k : ℕ) : ℝ))) =
              biasedBinMass (d - 1) β k / (1 - β) := by
          have hk' : k ≤ d - 2 := by simp only [mem_range] at hk; omega
          unfold biasedBinMass
          have hch : ((d - 1 : ℕ) : ℝ) * ((d - 2).choose k : ℝ) =
              ((d - 1).choose k : ℝ) * ((d - 1 - k : ℕ) : ℝ) := by
            have h1 := Nat.choose_succ_right_eq (d - 1) k
            have h2 := Nat.add_one_mul_choose_eq (d - 2) k
            have hsub : d - 2 + 1 = d - 1 := by omega
            rw [hsub] at h2
            exact_mod_cast (by linarith : (d - 1) * (d - 2).choose k = (d - 1).choose k * (d - 1 - k))
          have hdsub : d - 1 - k = (d - 2 - k) + 1 := by omega
          rw [hdsub, pow_succ]
          have hdk_ne : ((d - 2 - k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1'.ne', hdk_ne]
          have hch' : ((d - 1 : ℕ) : ℝ) * ((d - 2).choose k : ℝ) =
              ((d - 1).choose k : ℝ) * ((d - 2 - k + 1 : ℕ) : ℝ) := by
            simpa [hdsub] using hch
          linear_combination hch'
        rw [sum_congr rfl hpt, ← sum_div]
        apply div_le_div_of_nonneg_right _ h1'.le
        have htot := biasedBinMass_sum (d - 1) β
        rw [sum_range_succ] at htot
        linarith [biasedBinMass_nonneg (d := d - 1) (k := d - 1) h0.le h1.le]
      have hcomb : ((d - 1 : ℕ) : ℝ) *
          (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1))) <
          1 / (β * (1 - β)) := by
        have hdm1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
        have hlt := mul_lt_mul_of_pos_left hsum_lt hdm1
        have hsplit : ((d - 1 : ℕ) : ℝ) *
            (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k *
              (1 / ((k + 1 : ℕ) : ℝ) + 1 / ((d - 1 - k : ℕ) : ℝ))) =
            ((d - 1 : ℕ) : ℝ) * (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (1 / ((k + 1 : ℕ) : ℝ))) +
            ((d - 1 : ℕ) : ℝ) * (∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (1 / ((d - 1 - k : ℕ) : ℝ))) := by
          simp_rw [mul_add, sum_add_distrib]; ring
        have hfrac : 1 / β + 1 / (1 - β) = 1 / (β * (1 - β)) := by
          field_simp [h0.ne', h1'.ne']; ring
        linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlt_final := mul_lt_mul_of_pos_left hcomb hd_pos
      have hrew : (d : ℝ) * (1 / (β * (1 - β))) = (d : ℝ) / (β * (1 - β)) := by ring
      have hsign : -(d : ℝ) / (β * (1 - β)) - (d : ℝ) * (-((d - 1 : ℕ) : ℝ) *
          ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1))) =
          (d : ℝ) * (((d - 1 : ℕ) : ℝ) *
          ∑ k ∈ range (d - 1), biasedBinMass (d - 2) β k * (c k - c (k + 1))) - (d : ℝ) / (β * (1 - β)) := by ring
      linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · -- Continuous on `(0, 1)` since differentiable on `(0, 1)`
    intro β hβ
    obtain ⟨v, hv, _⟩ := hderiv β hβ
    exact hv.continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Ioo] at hβ
    obtain ⟨v, hv, hv_neg⟩ := hderiv β hβ
    rw [hv.deriv]
    exact hv_neg

/-- **Shepp–Olkin fair-binomial entropy maximum**: for `1 ≤ d` and `β ∈ [0, 1]`,
`H(Bin(d, β)) ≤ H(Bin(d, 1/2))`, with equality iff `β = 1/2`. -/
theorem biasedBinEntropy_le_binEntropy {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    biasedBinEntropy d β ≤ binEntropy d ∧ (biasedBinEntropy d β = binEntropy d ↔ β = 1 / 2) := by
  let g' (x : ℝ) : ℝ := -(d : ℝ) * Real.log (x / (1 - x)) -
      (d : ℝ) * ∑ k ∈ range d, biasedBinMass (d - 1) x k *
        Real.log (((d - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hcont : Continuous (fun x => biasedBinEntropy d x) := by
    unfold biasedBinEntropy biasedBinMass
    refine continuous_finsetSum _ fun k _ => Real.continuous_negMulLog.comp ?_
    exact (continuous_const.mul (continuous_pow k)).mul ((continuous_const.sub continuous_id).pow (d - k))
  have hderiv_half : g' (1 / 2) = 0 := by
    have h1 := hasDerivAt_biasedBinEntropy hd (β := 1 / 2) (by norm_num) (by norm_num)
    have h2 : HasDerivAt (fun x => biasedBinEntropy d (1 - x)) (-g' (1 / 2)) (1 / 2) := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
        simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
      have hc := HasDerivAt.comp (1 / 2 : ℝ)
        (hasDerivAt_biasedBinEntropy hd (β := 1 - 1 / 2) (by norm_num) (by norm_num)) hsub
      change HasDerivAt ((fun y => biasedBinEntropy d y) ∘ (fun x => 1 - x)) _ (1 / 2)
      convert hc using 1
      norm_num [g']
    have heq_fun : (fun x => biasedBinEntropy d (1 - x)) = (fun x => biasedBinEntropy d x) :=
      funext (biasedBinEntropy_symm d)
    rw [heq_fun] at h2
    have huniq : g' (1 / 2) = -g' (1 / 2) := h1.unique h2
    linarith
  have hanti := biasedBinEntropy_deriv_strictAnti hd
  have hmono_left : StrictMonoOn (fun x => biasedBinEntropy d x) (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_biasedBinEntropy hd hx.1 (by linarith [hx.2])
    rw [hdx.deriv, ← hderiv_half]
    exact hanti ⟨hx.1, by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2
  have hanti_right : StrictAntiOn (fun x => biasedBinEntropy d x) (Set.Icc (1 / 2) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_biasedBinEntropy hd (by linarith [hx.1]) hx.2
    rw [hdx.deriv, ← hderiv_half]
    exact hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1
  rw [← biasedBinEntropy_half d]
  rcases lt_trichotomy β (1 / 2) with hlt | rfl | hgt
  · have hstrict := hmono_left ⟨h0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    exact ⟨hstrict.le, ⟨fun he => (hstrict.ne he).elim, fun h => (hlt.ne h).elim⟩⟩
  · exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hstrict := hanti_right ⟨le_rfl, by norm_num⟩ ⟨hgt.le, h1⟩ hgt
    exact ⟨hstrict.le, ⟨fun he => (hstrict.ne he).elim, fun h => (hgt.ne' h).elim⟩⟩

/-! ### 4. Lemma 5.1: The endpoint comparison model -/

/-- The reference distribution `Q(k * r + j) = ρ_j * b_{d_j, β_j}(k)` of equation (17),
indexed by residue `j : Fin r` and quotient `k : ℕ`. -/
def comparisonRefQ {m r : ℕ} [NeZero r] (ρ β : Fin r → ℝ) (j : Fin r) (k : ℕ) : ℝ :=
  ρ j * biasedBinMass (rowDegree m j) (β j) k

/-- **Lemma 5.1 (the comparison model)**:
In the endpoint comparison model (distinguished input `pStar`, ordinary inputs endpoint coins
with biases `a_ord`), the expected score `E[-log Q]` is at most `log Z_{n,r}`. -/
theorem comparison_model_score_le {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (a_ord : Fin m → ℝ) (ha_ord : ∀ k, 0 ≤ a_ord k ∧ a_ord k ≤ 1)
    (hρ_pos : ∀ j : Fin r, 0 < singleResidueMass r pStar j)
    (hβ0 : 0 < ((∑ k, a_ord k) + endpointBias r pStar) / ((m + 1 : ℕ) : ℝ) ∧
           ((∑ k, a_ord k) + endpointBias r pStar) / ((m + 1 : ℕ) : ℝ) < 1)
    (hβ1 : 0 < (∑ k, a_ord k) / (m : ℝ) ∧ (∑ k, a_ord k) / (m : ℝ) < 1) :
    let ρ := singleResidueMass r pStar
    let a := endpointBias r pStar
    let β : Fin r → ℝ := fun j =>
      if j = 0 then ((∑ k, a_ord k) + a) / ((m + 1 : ℕ) : ℝ) else (∑ k, a_ord k) / (m : ℝ)
    let Q := comparisonRefQ (m := m) ρ β
    let compRows (j : Fin r) (k : ℕ) : ℝ :=
      ρ j * (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)
    (∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), compRows j k * (-Real.log (Q j k))) ≤
      Real.log (shannonZ (m + 1) r) := by
  dsimp only
  have hr' : 0 < r := by omega
  let ρ := singleResidueMass r pStar
  let a := endpointBias r pStar
  let β : Fin r → ℝ := fun j =>
    if j = 0 then ((∑ k, a_ord k) + a) / ((m + 1 : ℕ) : ℝ) else (∑ k, a_ord k) / (m : ℝ)
  let Q := comparisonRefQ (m := m) ρ β
  have ha := endpointBias_in_unit hpStar
  have hβ_in (j : Fin r) : 0 < β j ∧ β j < 1 := by
    dsimp [β]; split_ifs; exact hβ0; exact hβ1
  have hrow_le (j : Fin r) :
      (∑ k ∈ range (rowDegree m j + 1),
        ρ j * (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) *
          (-Real.log (Q j k))) ≤
      Real.negMulLog (ρ j) + ρ j * binEntropy (rowDegree m j) := by
    have hQ_log (k : ℕ) (hk : k ∈ range (rowDegree m j + 1)) :
        -Real.log (Q j k) = -Real.log (ρ j) + (-Real.log (biasedBinMass (rowDegree m j) (β j) k)) := by
      have hk' : k ≤ rowDegree m j := by simp only [mem_range] at hk; omega
      have hb_pos := biasedBinMass_pos hk' (hβ_in j).1 (hβ_in j).2
      dsimp [Q, comparisonRefQ]
      rw [Real.log_mul (hρ_pos j).ne' hb_pos.ne']
      ring
    rw [sum_congr rfl fun k hk => by rw [hQ_log k hk, mul_add]]
    rw [sum_add_distrib]
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true, rowDegree]
      have hlaw := coinProd_isLaw (a := Fin.cons a a_ord) (Fin.cases ha ha_ord)
      have h1 : (∑ k ∈ range (m + 1 + 1), ρ 0 * (coinProd (Fin.cons a a_ord)).coeff k * -Real.log (ρ 0)) =
          Real.negMulLog (ρ 0) := by
        simp_rw [show ∀ k, ρ 0 * (coinProd (Fin.cons a a_ord)).coeff k * -Real.log (ρ 0) =
            Real.negMulLog (ρ 0) * (coinProd (Fin.cons a a_ord)).coeff k by
          intro k; rw [Real.negMulLog_def]; ring]
        rw [← mul_sum, hlaw.sum_coeff, mul_one]
      have h2 : (∑ k ∈ range (m + 1 + 1), ρ 0 * (coinProd (Fin.cons a a_ord)).coeff k *
            -Real.log (biasedBinMass (m + 1) (β 0) k)) ≤ ρ 0 * binEntropy (m + 1) := by
        simp_rw [mul_assoc, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hρ_pos 0).le
        have hsum_a : ∑ i : Fin (m + 1), Fin.cons a a_ord i = ((m + 1 : ℕ) : ℝ) * β 0 := by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          dsimp [β]
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm1_ne]; ring
        have hconv := (coinProd_strict_convex_le (show 1 ≤ m + 1 by omega) (hβ_in 0).1 (hβ_in 0).2
          (fun k => -Real.log (biasedBinMass (m + 1) (β 0) k))
          (fun k hk => negLog_biasedBinMass_strict_convex hk (hβ_in 0).1 (hβ_in 0).2)
          (Fin.cons a a_ord) (Fin.cases ha ha_ord) hsum_a).1
        have hbin : (∑ k ∈ range (m + 1 + 1),
            biasedBinMass (m + 1) (β 0) k * -Real.log (biasedBinMass (m + 1) (β 0) k)) =
            biasedBinEntropy (m + 1) (β 0) := by
          unfold biasedBinEntropy; apply sum_congr rfl; intro k _; rw [Real.negMulLog_def]; ring
        rw [hbin] at hconv
        exact hconv.trans (biasedBinEntropy_le_binEntropy (show 1 ≤ m + 1 by omega)
          (hβ_in 0).1.le (hβ_in 0).2.le).1
      linarith
    · simp only [hj, ite_false, rowDegree]
      have hlaw := coinProd_isLaw ha_ord
      have h1 : (∑ k ∈ range (m + 1), ρ j * (coinProd a_ord).coeff k * -Real.log (ρ j)) =
          Real.negMulLog (ρ j) := by
        simp_rw [show ∀ k, ρ j * (coinProd a_ord).coeff k * -Real.log (ρ j) =
            Real.negMulLog (ρ j) * (coinProd a_ord).coeff k by
          intro k; rw [Real.negMulLog_def]; ring]
        rw [← mul_sum, hlaw.sum_coeff, mul_one]
      have h2 : (∑ k ∈ range (m + 1), ρ j * (coinProd a_ord).coeff k *
            -Real.log (biasedBinMass m (β j) k)) ≤ ρ j * binEntropy m := by
        simp_rw [mul_assoc, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hρ_pos j).le
        have hsum_a : ∑ i : Fin m, a_ord i = (m : ℝ) * β j := by
          dsimp [β]; rw [ite_eq_right hj]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]
        have hconv := (coinProd_strict_convex_le hm (hβ_in j).1 (hβ_in j).2
          (fun k => -Real.log (biasedBinMass m (β j) k))
          (fun k hk => negLog_biasedBinMass_strict_convex hk (hβ_in j).1 (hβ_in j).2)
          a_ord ha_ord hsum_a).1
        have hbin : (∑ k ∈ range (m + 1),
            biasedBinMass m (β j) k * -Real.log (biasedBinMass m (β j) k)) =
            biasedBinEntropy m (β j) := by
          unfold biasedBinEntropy; apply sum_congr rfl; intro k _; rw [Real.negMulLog_def]; ring
        rw [hbin] at hconv
        exact hconv.trans (biasedBinEntropy_le_binEntropy hm (hβ_in j).1.le (hβ_in j).2.le).1
      linarith
  calc
    _ ≤ ∑ j : Fin r, (Real.negMulLog (ρ j) + ρ j * binEntropy (rowDegree m j)) :=
      sum_le_sum fun j _ => hrow_le j
    _ = entropy ρ + ∑ j : Fin r, ρ j * binEntropy (rowDegree m j) := by
      rw [sum_add_distrib]; rfl
    _ ≤ Real.log (partition (fun j : Fin r => binEntropy (rowDegree m j))) :=
      entropy_score_le ρ _ (fun j => (hρ_pos j).le) (singleResidueMass_sum hr' hpStar)
    _ = Real.log (shannonZ (m + 1) r) := by rw [shannon_partition_formula]

/-- Equality characterization when all `m` ordinary inputs are endpoint coins:
`H(S) ≤ log Z_{n,r}`, with equality iff every ordinary input is `endpointPoly r` and the
distinguished input is `shannonInput m r`. -/
theorem endpoint_ordinary_optimality {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (q : Fin m → ℝ[X]) (hq : ∀ k, IsLaw r (q k))
    (hzero : ∀ k, interiorMass r (q k) = 0) :
    gridEntropy (m + 1) r (pStar * ∏ k, q k) ≤ Real.log (shannonZ (m + 1) r) ∧
    (gridEntropy (m + 1) r (pStar * ∏ k, q k) = Real.log (shannonZ (m + 1) r) ↔
      pStar = shannonInput m r ∧ ∀ k, q k = endpointPoly r) := by
  have hr' : 0 < r := by omega
  let a_ord (k : Fin m) : ℝ := endpointBias r (q k)
  let a : ℝ := endpointBias r pStar
  let ρ : Fin r → ℝ := singleResidueMass r pStar
  have ha := endpointBias_in_unit hpStar
  have ha_ord (k : Fin m) := endpointBias_in_unit (hq k)
  have hq_end (k : Fin m) : q k = C (1 - a_ord k) + C (a_ord k) * X ^ r := by
    apply law_ext (hq k)
    · refine ⟨?_, ?_, ?_⟩
      · exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      · intro t; rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
        split_ifs <;> linarith [(ha_ord k).1, (ha_ord k).2]
      · simp
    · intro t ht
      rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
      rcases eq_or_ne t 0 with rfl | ht0
      · have hm0 := (endpointBias_matches_endpoints hr' (hq k)).1
        rw [hzero k] at hm0
        simp [hr'.ne, hm0, a_ord]
      · rcases eq_or_lt_of_le ht with rfl | htr
        · have hmr := (endpointBias_matches_endpoints hr' (hq k)).2
          rw [hzero k] at hmr
          simp [hr'.ne', hmr, a_ord]
        · have hint : (q k).coeff t = 0 := by
            have hle : (q k).coeff t ≤ interiorMass r (q k) := by
              unfold interiorMass
              have hsing := single_le_sum
                (f := fun i => if 0 < i ∧ i < r then (q k).coeff i else 0)
                (fun i _ => by split_ifs; exact (hq k).nonneg i; exact le_rfl)
                (mem_range.mpr (show t < r + 1 by omega))
              simpa [show 0 < t by omega, htr] using hsing
            linarith [hzero k, (hq k).nonneg t]
          simp [ht0, htr.ne, hint]
  -- Express `gridRows (m+1) r (pStar * ∏ k, q k) j k` via `coinProd`
  have hQ_comp : (∏ k : Fin m, q k) = (coinProd a_ord).comp (X ^ r) := by
    unfold coinProd
    rw [Polynomial.prod_comp]
    apply prod_congr rfl; intro k _
    rw [hq_end k, coinPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.C_comp, Polynomial.X_comp]
  have hgrid (j : Fin r) (k : Fin (m + 2)) :
      gridRows (m + 1) r (pStar * ∏ i, q i) j k =
        ρ j * (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k.val
               else (coinProd a_ord).coeff k.val) := by
    unfold gridRows
    rw [hQ_comp]
    -- Expand `pStar * (coinProd a_ord).comp (X^r)` coefficient at `k*r + j`
    have hcomp_coeff (s : ℕ) : ((coinProd a_ord).comp (X ^ r)).coeff s =
        if s % r = 0 then (coinProd a_ord).coeff (s / r) else 0 := by
      have hlaw := coinProd_isLaw ha_ord
      have heq : (coinProd a_ord).comp (X ^ r) =
          ∑ t ∈ range (m + 1), C ((coinProd a_ord).coeff t) * X ^ (t * r) := by
        conv_lhs => rw [as_sum_range' (coinProd a_ord) (m + 1) (Nat.lt_succ_of_le hlaw.degree_le)]
        have hsum_comp : ∀ (s : Finset ℕ) (g : ℕ → ℝ[X]),
            (∑ t ∈ s, g t).comp (X ^ r) = ∑ t ∈ s, (g t).comp (X ^ r) := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [sum_insert ha, Polynomial.add_comp, ih, sum_insert ha]
        rw [hsum_comp]
        apply sum_congr rfl; intro t _
        rw [Polynomial.monomial_comp, ← pow_mul, mul_comm r t]
      rw [heq, finsetSum_coeff]
      by_cases hmod : s % r = 0
      · rw [ite_eq_left hmod]
        by_cases hdiv : s / r ≤ m
        · rw [sum_eq_single (s / r)]
          · have heq_sr : s = s / r * r := by
              have hdm := Nat.div_add_mod s r; rw [hmod, add_zero, mul_comm] at hdm; exact hdm.symm
            rw [coeff_C_mul_X_pow, ite_eq_left heq_sr]
          · intro t _ ht
            rw [coeff_C_mul_X_pow, ite_eq_right]
            intro he; apply ht
            have h1 : s / r = t := by rw [he, Nat.mul_div_cancel _ hr']
            exact h1.symm
          · intro hm'; exact (hm' (mem_range.mpr (Nat.lt_succ_of_le hdiv))).elim
        · rw [sum_eq_zero]
          · exact (coeff_eq_zero_of_natDegree_lt (hlaw.degree_le.trans_lt (by omega))).symm
          · intro t ht
            have ht' : t ≤ m := by simp only [mem_range] at ht; omega
            rw [coeff_C_mul_X_pow, ite_eq_right]
            intro he; have : s / r = t := by rw [he, Nat.mul_div_cancel _ hr']
            omega
      · rw [ite_eq_right hmod]
        apply sum_eq_zero; intro t _
        rw [coeff_C_mul_X_pow, ite_eq_right]
        intro he; exact hmod (by rw [he, Nat.mul_mod_left])
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => pStar.coeff u * ((coinProd a_ord).comp (X ^ r)).coeff v)]
    simp_rw [hcomp_coeff]
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true, Fin.val_zero, add_zero]
      have h0r : (∑ u ∈ range (k.val * r + 1),
          pStar.coeff u * (if (k.val * r - u) % r = 0 then (coinProd a_ord).coeff ((k.val * r - u) / r) else 0)) =
          pStar.coeff 0 * (coinProd a_ord).coeff k.val +
          (if 1 ≤ k.val then pStar.coeff r * (coinProd a_ord).coeff (k.val - 1) else 0) := by
        have hfilter (u : ℕ) (hu : u ∈ range (k.val * r + 1)) :
            pStar.coeff u * (if (k.val * r - u) % r = 0 then (coinProd a_ord).coeff ((k.val * r - u) / r) else 0) =
              if u = 0 then pStar.coeff 0 * (coinProd a_ord).coeff k.val
              else if u = r then pStar.coeff r * (coinProd a_ord).coeff (k.val - 1)
              else 0 := by
          have hu' : u ≤ k.val * r := by simp only [mem_range] at hu; omega
          by_cases hu0 : u = 0
          · subst hu0; simp [Nat.mul_mod_left, Nat.mul_div_cancel _ hr']
          · by_cases hur : u = r
            · rw [hur] at hu' ⊢
              have hdiv : (k.val * r - r) / r = k.val - 1 := by
                have h1 : 1 ≤ k.val := by nlinarith
                rw [show k.val * r - r = (k.val - 1) * r by rw [Nat.sub_mul, one_mul], Nat.mul_div_cancel _ hr']
              have hmod : (k.val * r - r) % r = 0 := by
                have h1 : 1 ≤ k.val := by nlinarith
                rw [show k.val * r - r = (k.val - 1) * r by rw [Nat.sub_mul, one_mul], Nat.mul_mod_left]
              simp [hr'.ne', hmod, hdiv]
            · rw [ite_eq_right hu0, ite_eq_right hur]
              by_cases hgt : r < u
              · rw [coeff_eq_zero_of_natDegree_lt (hpStar.degree_le.trans_lt hgt), zero_mul]
              · have hmod : (k.val * r - u) % r ≠ 0 := by
                  intro h
                  have hdvd : r ∣ k.val * r - u := Nat.dvd_of_mod_eq_zero h
                  have hdvd2 : r ∣ u := (Nat.dvd_sub_iff_right hu' (dvd_mul_left r k.val)).mp hdvd
                  obtain ⟨c, hc⟩ := hdvd2
                  rcases c with _ | _ | c
                  · omega
                  · omega
                  · nlinarith
                simp [hmod]
        rw [sum_congr rfl hfilter]
        have hsplit (u : ℕ) : (if u = 0 then pStar.coeff 0 * (coinProd a_ord).coeff k.val
            else if u = r then pStar.coeff r * (coinProd a_ord).coeff (k.val - 1) else 0) =
            (if u = 0 then pStar.coeff 0 * (coinProd a_ord).coeff k.val else 0) +
            (if u = r then pStar.coeff r * (coinProd a_ord).coeff (k.val - 1) else 0) := by
          split_ifs <;> first | omega | ring
        simp_rw [hsplit, sum_add_distrib]
        congr 1
        · rw [sum_eq_single 0]
          · simp
          · intro u _ hu; simp [hu]
          · simp
        · by_cases hk1 : 1 ≤ k.val
          · rw [ite_eq_left hk1, sum_eq_single r]
            · simp
            · intro u _ hu; rw [ite_eq_right hu]
            · intro hm'; exact (hm' (mem_range.mpr (by nlinarith))).elim
          · rw [ite_eq_right hk1, sum_eq_zero]
            intro u hu; have hk0 : k.val = 0 := by omega
            simp only [hk0, zero_mul, mem_range] at hu
            rw [ite_eq_right (by omega)]
      rw [h0r]
      have hcons : coinProd (Fin.cons a a_ord) = coinPoly a * coinProd a_ord := by
        unfold coinProd; rw [Fin.prod_univ_succ]; rfl
      rw [hcons, coinPoly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
      have hρ0 : pStar.coeff 0 = ρ 0 * (1 - a) ∧ pStar.coeff r = ρ 0 * a := by
        have hm := endpointBias_matches_endpoints hr' hpStar
        have hsum : 1 - interiorMass r pStar = ρ 0 := by
          unfold ρ singleResidueMass interiorMass
          have htot := hpStar.sum_coeff
          have hsplit : (∑ k ∈ range (r + 1), pStar.coeff k) =
              pStar.coeff 0 + pStar.coeff r + ∑ k ∈ range (r + 1), if 0 < k ∧ k < r then pStar.coeff k else 0 := by
            rw [sum_range_succ]
            have hmid : (∑ k ∈ range (r + 1), if 0 < k ∧ k < r then pStar.coeff k else 0) =
                ∑ k ∈ range (r - 1), pStar.coeff (k + 1) := by
              rw [sum_range_succ]
              simp only [lt_self_iff_false, and_false, ite_false, add_zero]
              have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
              rw [hrange, sum_range_succ']
              simp only [lt_self_iff_false, false_and, ite_false, add_zero]
              apply sum_congr rfl; intro k hk
              have hk' : k < r - 1 := mem_range.mp hk
              simp [show 0 < k + 1 by omega, show k + 1 < r by omega]
            have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
            rw [hmid]; conv_lhs => rw [hrange, sum_range_succ']
            ring
          simp only [Fin.val_zero, ite_true]; linarith
        rw [hsum] at hm; exact hm
      rw [hρ0.1, hρ0.2]
      cases hk : k.val with
      | zero => simp; ring
      | succ k' => simp; ring
    · simp only [hj, ite_false]
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [sum_eq_single j.val]
      · have hsub : k.val * r + j.val - j.val = k.val * r := Nat.add_sub_cancel _ _
        rw [hsub, Nat.mul_mod_left, ite_eq_left rfl, Nat.mul_div_cancel _ hr']
        unfold ρ singleResidueMass; rw [ite_eq_right hj0]
      · intro u hu hne
        have hu' : u ≤ k.val * r + j.val := by simp only [mem_range] at hu; omega
        by_cases hgt : r < u
        · rw [coeff_eq_zero_of_natDegree_lt (hpStar.degree_le.trans_lt hgt), zero_mul]
        · have hmod : (k.val * r + j.val - u) % r ≠ 0 := by
            intro h
            have hdvd : r ∣ k.val * r + j.val - u := Nat.dvd_of_mod_eq_zero h
            have hmod_eq : u % r = j.val := by
              have h1 := Nat.add_sub_of_le hu'
              have := congrArg (· % r) h1
              rw [Nat.add_mod, h, add_zero, Nat.mod_mod, Nat.add_mod, Nat.mul_mod_left, zero_add,
                Nat.mod_mod, Nat.mod_eq_of_lt j.isLt] at this
              exact this
            rcases eq_or_lt_of_le (show u ≤ r by omega) with rfl | hur
            · rw [Nat.mod_self] at hmod_eq; exact hj0 hmod_eq.symm
            · rw [Nat.mod_eq_of_lt hur] at hmod_eq; exact hne hmod_eq
          simp [hmod]
      · intro hm'; exact (hm' (mem_range.mpr (by omega))).elim
  -- Decompose `gridEntropy` by residue `j` using `negMulLog_mul`
  have hH_decomp : gridEntropy (m + 1) r (pStar * ∏ k, q k) =
      entropy ρ + ∑ j : Fin r, ρ j *
        (∑ k ∈ range (rowDegree m j + 1), Real.negMulLog
          (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)) := by
    unfold gridEntropy entropy
    have hrow_H (j : Fin r) :
        (∑ k : Fin (m + 2), Real.negMulLog (gridRows (m + 1) r (pStar * ∏ i, q i) j k)) =
        Real.negMulLog (ρ j) + ρ j * (∑ k ∈ range (rowDegree m j + 1), Real.negMulLog
          (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)) := by
      simp_rw [hgrid j, Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul]
      by_cases hj : j = 0
      · subst hj
        simp only [ite_true, rowDegree]
        have hlaw := coinProd_isLaw (a := Fin.cons a a_ord) (Fin.cases ha ha_ord)
        rw [Fin.sum_univ_eq_sum_range (fun k => (coinProd (Fin.cons a a_ord)).coeff k), hlaw.sum_coeff,
          one_mul, Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog ((coinProd (Fin.cons a a_ord)).coeff k))]
      · simp only [hj, ite_false, rowDegree]
        have hlaw := coinProd_isLaw ha_ord
        have htop : (coinProd a_ord).coeff (m + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (hlaw.degree_le.trans_lt (Nat.lt_succ_self m))
        rw [Fin.sum_univ_eq_sum_range (fun k => (coinProd a_ord).coeff k), sum_range_succ, htop,
          add_zero, hlaw.sum_coeff, one_mul,
          Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog ((coinProd a_ord).coeff k)),
          sum_range_succ, htop, Real.negMulLog_zero, add_zero]
    change (∑ j : Fin r, ∑ k : Fin (m + 2), Real.negMulLog (gridRows (m + 1) r (pStar * ∏ i, q i) j k)) = _
    simp_rw [hrow_H, sum_add_distrib]
  -- Bound each row's coin-sum entropy by `binEntropy (rowDegree m j)` with strict equality iff all coins are 1/2
  have hcoin_H {d : ℕ} (hd : 1 ≤ d) (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
      (∑ k ∈ range (d + 1), Real.negMulLog ((coinProd b).coeff k)) ≤ binEntropy d ∧
      ((∑ k ∈ range (d + 1), Real.negMulLog ((coinProd b).coeff k)) = binEntropy d ↔ ∀ i, b i = 1 / 2) := by
    let β := (∑ i, b i) / (d : ℝ)
    have hlaw := coinProd_isLaw hb
    have hβ0 : 0 ≤ β := div_nonneg (sum_nonneg fun i _ => (hb i).1) (by positivity)
    have hβ1 : β ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc ∑ i : Fin d, b i ≤ ∑ _i : Fin d, (1 : ℝ) := sum_le_sum fun i _ => (hb i).2
           _ = (d : ℝ) := by simp
    -- Case split on whether `β = 0`, `β = 1`, or `β ∈ (0, 1)`
    by_cases h0 : β = 0
    · have hb0 (i : Fin d) : b i = 0 := by
        have hs : ∑ j : Fin d, b j = 0 := by
          have := (div_eq_zero_iff.mp h0).resolve_right (by positivity : (d : ℝ) ≠ 0)
          exact this
        exact (sum_eq_zero_iff_of_nonneg fun j _ => (hb j).1).mp hs i (mem_univ i)
      have hH0 : (∑ k ∈ range (d + 1), Real.negMulLog ((coinProd b).coeff k)) = 0 := by
        rw [show b = (fun _ => 0) from funext hb0]
        simp_rw [coinProd_const_coeff]
        apply sum_eq_zero; intro k _
        rcases k with _ | k
        · simp [biasedBinMass, Real.negMulLog_one]
        · simp [biasedBinMass, zero_pow (Nat.succ_ne_zero k)]
      have hbin_pos : 0 < binEntropy d := by
        have hstrict := (biasedBinEntropy_le_binEntropy hd (β := 0) le_rfl (by norm_num)).2
        have hle := (biasedBinEntropy_le_binEntropy hd (β := 0) le_rfl (by norm_num)).1
        have h0' : biasedBinEntropy d 0 = 0 := by
          unfold biasedBinEntropy; apply sum_eq_zero; intro k _
          rcases k with _ | k <;> simp [biasedBinMass]
        rw [h0'] at hle hstrict
        exact lt_of_le_of_ne hle (fun h => by norm_num at hstrict; exact hstrict h)
      rw [hH0]
      refine ⟨hbin_pos.le, ⟨fun he => (hbin_pos.ne he).elim, fun hall => ?_⟩⟩
      have := hb0 ⟨0, hd⟩; have := hall ⟨0, hd⟩; linarith
    · by_cases h1 : β = 1
      · have hb1 (i : Fin d) : b i = 1 := by
          have hs : ∑ j : Fin d, (1 - b j) = 0 := by
            have hsum : ∑ j : Fin d, b j = (d : ℝ) := by
              have := (div_eq_one_iff_eq (by positivity : (d : ℝ) ≠ 0)).mp h1; exact this
            rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum, sub_self]
          have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hb j).2).mp hs i (mem_univ i)
          linarith
        have hH1 : (∑ k ∈ range (d + 1), Real.negMulLog ((coinProd b).coeff k)) = 0 := by
          rw [show b = (fun _ => 1) from funext hb1]
          simp_rw [coinProd_const_coeff]
          apply sum_eq_zero; intro k hk
          have hk' : k ≤ d := by simp only [mem_range] at hk; omega
          rcases eq_or_lt_of_le hk' with rfl | hlt
          · simp [biasedBinMass]
          · simp [biasedBinMass, zero_pow (show d - k ≠ 0 by omega)]
        have hbin_pos : 0 < binEntropy d := by
          have hstrict := (biasedBinEntropy_le_binEntropy hd (β := 0) le_rfl (by norm_num)).2
          have hle := (biasedBinEntropy_le_binEntropy hd (β := 0) le_rfl (by norm_num)).1
          have h0' : biasedBinEntropy d 0 = 0 := by
            unfold biasedBinEntropy; apply sum_eq_zero; intro k _
            rcases k with _ | k <;> simp [biasedBinMass]
          rw [h0'] at hle hstrict
          exact lt_of_le_of_ne hle (fun h => by norm_num at hstrict; exact hstrict h)
        rw [hH1]
        refine ⟨hbin_pos.le, ⟨fun he => (hbin_pos.ne he).elim, fun hall => ?_⟩⟩
        have := hb1 ⟨0, hd⟩; have := hall ⟨0, hd⟩; linarith
      · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm h0)
        have hβ_lt1 : β < 1 := lt_of_le_of_ne hβ1 h1
        have hsum_b : ∑ i : Fin d, b i = (d : ℝ) * β := by
          dsimp [β]; field_simp [(by positivity : (d : ℝ) ≠ 0)]
        -- Gibbs inequality: `H(coinProd b) ≤ E_{coinProd b}[-log b_{d,β}]`
        have hgibbs : (∑ k ∈ range (d + 1), Real.negMulLog ((coinProd b).coeff k)) ≤
            ∑ k ∈ range (d + 1), (coinProd b).coeff k * (-Real.log (biasedBinMass d β k)) := by
          have hsum := sum_le_sum fun k (hk : k ∈ range (d + 1)) =>
            tangent_le (x := (coinProd b).coeff k) (y := biasedBinMass d β k)
              (hlaw.nonneg k) (biasedBinMass_pos (by simp only [mem_range] at hk; omega) hβ_pos hβ_lt1)
          rw [sum_add_distrib, sum_sub_distrib, biasedBinMass_sum, hlaw.sum_coeff, sub_self] at hsum
          simp_rw [mul_neg, sum_neg_distrib]; linarith
        have hconv := coinProd_strict_convex_le hd hβ_pos hβ_lt1
          (fun k => -Real.log (biasedBinMass d β k))
          (fun k hk => negLog_biasedBinMass_strict_convex hk hβ_pos hβ_lt1) b hb hsum_b
        have hbin_eq : (∑ k ∈ range (d + 1), biasedBinMass d β k * -Real.log (biasedBinMass d β k)) =
            biasedBinEntropy d β := by
          unfold biasedBinEntropy; apply sum_congr rfl; intro k _; rw [Real.negMulLog_def]; ring
        have hso := biasedBinEntropy_le_binEntropy hd hβ0 hβ1
        rw [hbin_eq] at hconv
        refine ⟨hgibbs.trans (hconv.1.trans hso.1), ⟨fun he => ?_, fun hall => ?_⟩⟩
        · have he1 : biasedBinEntropy d β = binEntropy d := le_antisymm hso.1 (by linarith [hgibbs, hconv.1])
          have hβ_half : β = 1 / 2 := hso.2.mp he1
          have he2 : (∑ k ∈ range (d + 1), (coinProd b).coeff k * -Real.log (biasedBinMass d β k)) =
              biasedBinEntropy d β := le_antisymm hconv.1 (by linarith [hgibbs, he1])
          intro i; rw [hconv.2.mp he2 i, hβ_half]
        · rw [show b = (fun _ => 1 / 2) from funext hall]
          simp_rw [coinProd_const_coeff]
          exact biasedBinEntropy_half d
  -- Combine with `entropy_score_le` and `entropy_score_eq_iff`
  have hrow_bd (j : Fin r) :
      ρ j * (∑ k ∈ range (rowDegree m j + 1), Real.negMulLog
        (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)) ≤
      ρ j * binEntropy (rowDegree m j) := by
    apply mul_le_mul_of_nonneg_left _ (singleResidueMass_nonneg hpStar j)
    by_cases hj : j = 0
    · subst hj; simp only [ite_true, rowDegree]
      exact (hcoin_H (show 1 ≤ m + 1 by omega) (Fin.cons a a_ord) (Fin.cases ha ha_ord)).1
    · simp only [hj, ite_false, rowDegree]
      exact (hcoin_H hm a_ord ha_ord).1
  have hle_total : gridEntropy (m + 1) r (pStar * ∏ k, q k) ≤ Real.log (shannonZ (m + 1) r) := by
    rw [hH_decomp, ← shannon_partition_formula m r]
    calc
      entropy ρ + _ ≤ entropy ρ + ∑ j : Fin r, ρ j * binEntropy (rowDegree m j) :=
        add_le_add le_rfl (sum_le_sum fun j _ => hrow_bd j)
      _ ≤ Real.log (partition (fun j : Fin r => binEntropy (rowDegree m j))) :=
        entropy_score_le ρ _ (singleResidueMass_nonneg hpStar) (singleResidueMass_sum hr' hpStar)
  refine ⟨hle_total, ⟨fun heq => ?_, ?_⟩⟩
  · have hgibbs_eq : entropy ρ + ∑ j : Fin r, ρ j * binEntropy (rowDegree m j) =
        Real.log (partition (fun j : Fin r => binEntropy (rowDegree m j))) := by
      have h1 := entropy_score_le ρ (fun j : Fin r => binEntropy (rowDegree m j))
        (singleResidueMass_nonneg hpStar) (singleResidueMass_sum hr' hpStar)
      have h2 : gridEntropy (m + 1) r (pStar * ∏ k, q k) ≤
          entropy ρ + ∑ j : Fin r, ρ j * binEntropy (rowDegree m j) := by
        rw [hH_decomp]; exact add_le_add le_rfl (sum_le_sum fun j _ => hrow_bd j)
      rw [shannon_partition_formula m r] at h1 ⊢
      linarith
    have hρ_eq : ρ = shannonWeight m :=
      (entropy_score_eq_iff ρ _ (singleResidueMass_nonneg hpStar) (singleResidueMass_sum hr' hpStar)).mp hgibbs_eq
    have hρ_pos (j : Fin r) : 0 < ρ j := by rw [hρ_eq]; exact gibbs_pos _ j
    have hrow_eq (j : Fin r) :
        ρ j * (∑ k ∈ range (rowDegree m j + 1), Real.negMulLog
          (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)) =
        ρ j * binEntropy (rowDegree m j) := by
      by_contra hne
      have hlt : ρ j * (∑ k ∈ range (rowDegree m j + 1), Real.negMulLog
          (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k)) <
          ρ j * binEntropy (rowDegree m j) := lt_of_le_of_ne (hrow_bd j) hne
      have hsum_lt := sum_lt_sum (fun l _ => hrow_bd l) ⟨j, mem_univ j, hlt⟩
      rw [hH_decomp, ← shannon_partition_formula m r] at heq
      linarith
    have h0_eq := mul_left_cancel₀ (hρ_pos 0).ne' (hrow_eq 0)
    simp only [ite_true, rowDegree] at h0_eq
    have hall := (hcoin_H (show 1 ≤ m + 1 by omega) (Fin.cons a a_ord) (Fin.cases ha ha_ord)).2.mp h0_eq
    have ha_half : a = 1 / 2 := by simpa using hall 0
    have ha_ord_half (k : Fin m) : a_ord k = 1 / 2 := by simpa using hall k.succ
    refine ⟨?_, ?_⟩
    · apply law_ext hpStar (shannonInput_isLaw m r)
      intro k hk
      rw [shannonInput_coeff m r k hk]
      have hw (j : Fin r) : ρ j = Real.exp (binEntropy (rowDegree m j)) / shannonZ (m + 1) r := by
        rw [hρ_eq]; simp [shannonWeight, gibbs, shannon_partition_formula]
      have hρ0 : pStar.coeff 0 = ρ 0 * (1 - a) ∧ pStar.coeff r = ρ 0 * a := by
        have hm := endpointBias_matches_endpoints hr' hpStar
        have hsum : 1 - interiorMass r pStar = ρ 0 := by
          unfold ρ singleResidueMass interiorMass
          have htot := hpStar.sum_coeff
          have hsplit : (∑ k ∈ range (r + 1), pStar.coeff k) =
              pStar.coeff 0 + pStar.coeff r + ∑ k ∈ range (r + 1), if 0 < k ∧ k < r then pStar.coeff k else 0 := by
            rw [sum_range_succ]
            have hmid : (∑ k ∈ range (r + 1), if 0 < k ∧ k < r then pStar.coeff k else 0) =
                ∑ k ∈ range (r - 1), pStar.coeff (k + 1) := by
              rw [sum_range_succ]
              simp only [lt_self_iff_false, and_false, ite_false, add_zero]
              have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
              rw [hrange, sum_range_succ']
              simp only [lt_self_iff_false, false_and, ite_false, add_zero]
              apply sum_congr rfl; intro k hk
              have hk' : k < r - 1 := mem_range.mp hk
              simp [show 0 < k + 1 by omega, show k + 1 < r by omega]
            have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
            rw [hmid]; conv_lhs => rw [hrange, sum_range_succ']
            ring
          simp only [Fin.val_zero, ite_true]; linarith
        rw [hsum] at hm; exact hm
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [true_or, ite_true]
        rw [hρ0.1, hw 0, ha_half]; simp [rowDegree]; ring
      · rcases eq_or_lt_of_le hk with rfl | hkr
        · simp only [or_true, ite_true]
          rw [hρ0.2, hw 0, ha_half]; simp [rowDegree]; ring
        · simp only [hk0, hkr.ne, or_self, ite_false]
          let j : Fin r := ⟨k, hkr⟩
          have hj0 : j ≠ 0 := fun h => hk0 (congrArg Fin.val h)
          have hcoeff : pStar.coeff k = ρ j := by
            unfold ρ singleResidueMass; simp [j, hk0]
          rw [hcoeff, hw j]; simp [rowDegree, hj0]
    · intro k
      rw [hq_end k, ha_ord_half k]
      unfold endpointPoly; norm_num; ring
  · rintro ⟨rfl, hq_eq⟩
    simp_rw [hq_eq]
    rw [prod_const, card_univ, Fintype.card_fin, mul_comm]
    simpa only [shannonInput, shannonWeight, shannon_partition_formula] using
      (candidate_attains (r := r) m)

end BoundedSumEntropy
