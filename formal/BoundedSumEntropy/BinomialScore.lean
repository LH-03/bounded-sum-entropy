import BoundedSumEntropy.CollisionCandidate
import BoundedSumEntropy.SignExpectation

/-! # Binomial scores under the rounded sign comparison -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

theorem signMean_unit (m : ℕ) (f : ℝ → ℝ) :
    signMean (List.replicate m (1 : ℝ)) f =
      ∑ k ∈ range (m+1), binMass m k * f (2*(k:ℝ)-m) := by
  induction m generalizing f with
  | zero => simp [signMean, signValues, binMass]
  | succ m ih =>
    simp only [List.replicate_succ, signMean_cons, ih]
    let g (k : ℕ) := f (2*(k:ℝ)-((m+1:ℕ):ℝ))
    have hplus (k : ℕ) : f (2*(k:ℝ)-m+1) = g (k+1) := by dsimp [g]; congr 1; push_cast; ring
    have hminus (k : ℕ) : f (2*(k:ℝ)-m-1) = g k := by dsimp [g]; congr 1; push_cast; ring
    simp_rw [hplus, hminus]
    change _ = ∑ k ∈ range (m+2), binMass (m+1) k * g k
    have hshift : (∑ k ∈ range (m+1), (m.choose (k+1):ℝ) * g (k+1)) =
        (∑ k ∈ range (m+1), (m.choose k:ℝ) * g k) - g 0 := by
      have h := sum_range_succ' (fun k => (m.choose k:ℝ) * g k) (m+1)
      rw [sum_range_succ] at h
      simp at h
      linarith
    have hrec : (∑ k ∈ range (m+2), ((m+1).choose k:ℝ) * g k) =
        (∑ k ∈ range (m+1), (m.choose k:ℝ) * g (k+1)) +
          ∑ k ∈ range (m+1), (m.choose k:ℝ) * g k := by
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, one_mul, add_mul,
        sum_add_distrib, hshift]
      ring
    simp only [binMass, div_mul_eq_mul_div, ← sum_div, pow_succ, hrec, add_div, div_div]

theorem binScore_symm (m k : ℕ) (hk : k ≤ m) : binScore m (m-k) = binScore m k := by
  simp [binScore, binMass, Nat.choose_symm hk]

theorem binScore_le_succ (m k : ℕ) (hk : k < m/2) : binScore m k ≤ binScore m (k+1) := by
  unfold binScore binMass
  apply div_le_div_of_nonneg_right _ (binCollision_pos m).le
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_succ_of_lt_half_left hk) (by positivity)

theorem unit_binScore (m : ℕ) :
    signMean (List.replicate m (1 : ℝ)) (binScore m ∘ roundedBin m) = 1 := by
  rw [signMean_unit]
  simp only [Function.comp_apply, roundedBin_unit, binScore, mul_div_assoc', ← pow_two, ← sum_div,
    ← Fin.sum_univ_eq_sum_range]
  exact div_self (binCollision_pos m).ne'

theorem rounded_binScore_at_least_one (m : ℕ) (w : List ℝ) (hw : w.length = m+1)
    (hb : ∀ a ∈ w, 0 ≤ a ∧ a ≤ 1)
    (hno : ∀ z ∈ signValues w, ∀ k : ℕ, (z+((m+1:ℕ):ℝ))/2 ≠ (k:ℝ)) :
    1 ≤ signMean w (binScore m ∘ roundedBin m) := by
  rw [← unit_binScore m]
  exact signMean_rounded_score_le m w hw hb hno _ (binScore_symm m) (binScore_le_succ m)

theorem binMass_nonneg (m k : ℕ) : 0 ≤ binMass m k := by unfold binMass; positivity

theorem binScore_integer_boundary (m k : ℕ) :
    (binScore m k + binScore m (k+1))/2 ≤ binScore (m+1) (k+1) := by
  have hb : binMass (m+1) (k+1) = (binMass m k + binMass m (k+1))/2 := by
    simp [binMass, Nat.choose_succ_succ', pow_succ, add_div, div_div]
  have hc : binCollision (m+1) ≤ binCollision m := by
    rw [binCollision_succ]
    apply mul_le_of_le_one_left (binCollision_pos _).le
    exact (div_le_one (by positivity)).mpr (by linarith)
  unfold binScore
  rw [hb, ← add_div]
  have h (a b : ℝ) : a/b/2 = a/2/b := by ring
  rw [h]
  exact div_le_div_of_nonneg_left (div_nonneg (add_nonneg (binMass_nonneg _ _) (binMass_nonneg _ _))
    (by norm_num)) (binCollision_pos _) hc

end BoundedSumEntropy
