import BoundedSumEntropy.Probability
import Mathlib.Tactic.LinearCombination

/-! # Collision probability of the candidate and the quadratic comparison -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def binCollision (m : ℕ) : ℝ := ∑ k : Fin (m+1), binMass m k ^ 2

theorem binCollision_formula (m : ℕ) :
    binCollision m = ((2*m).choose m : ℝ) / 4^m := by
  simp only [binCollision, binMass, div_pow, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (m.choose k : ℝ)^2)]
  have hsum : (∑ k ∈ range (m+1), (m.choose k : ℝ)^2) = ((2*m).choose m : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq m
  rw [hsum]
  congr 1
  calc
    ((2:ℝ)^m)^2 = ((2:ℝ)^2)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by norm_num

theorem binCollision_pos (m : ℕ) : 0 < binCollision m := by
  rw [binCollision_formula]
  have h : 0 < (2*m).choose m := Nat.choose_pos (by omega)
  positivity

theorem binCollision_succ (m : ℕ) :
    binCollision (m+1) = ((2*(m:ℝ)+1)/(2*(m:ℝ)+2)) * binCollision m := by
  have h₁ := Nat.add_one_mul_choose_eq (2*m+1) m
  have h₂ := Nat.choose_mul_succ_eq (2*m) m
  have hm : 2*m+1-m = m+1 := by omega
  rw [hm] at h₂
  have h₁' : (2*(m:ℝ)+2) * ((2*m+1).choose m : ℝ) =
      ((2*(m+1)).choose (m+1) : ℝ) * ((m:ℝ)+1) := by
    have h₁'' : (2*m+2) * (2*m+1).choose m = (2*(m+1)).choose (m+1) * (m+1) := by
      convert h₁ using 2
    exact_mod_cast h₁''
  have h₂' : ((2*m).choose m : ℝ) * (2*(m:ℝ)+1) =
      ((2*m+1).choose m : ℝ) * ((m:ℝ)+1) := by exact_mod_cast h₂
  rw [binCollision_formula, binCollision_formula, pow_succ]
  have hpos : (m:ℝ)+1 ≠ 0 := by positivity
  have hcoef : (2*(m:ℝ)+2) * ((2*(m+1)).choose (m+1) : ℝ) =
      4*((2*m).choose m : ℝ) * (2*(m:ℝ)+1) := by
    have ha : ((2*(m+1)).choose (m+1) : ℝ) = 2*((2*m+1).choose m : ℝ) := by
      apply (mul_right_cancel₀ hpos)
      linear_combination -h₁'
    rw [ha]
    linear_combination -4*h₂'
  field_simp
  linear_combination hcoef

def collisionPartition (m : ℕ) (r : ℕ) [NeZero r] : ℝ :=
  ∑ j : Fin r, (binCollision (rowDegree m j))⁻¹

def collisionWeight (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) : ℝ :=
  (binCollision (rowDegree m j))⁻¹ / collisionPartition m r

theorem collisionPartition_pos (m : ℕ) (r : ℕ) [NeZero r] :
    0 < collisionPartition m r := by
  unfold collisionPartition
  apply sum_pos' (fun j _ => (inv_pos.mpr (binCollision_pos (rowDegree m j))).le)
  exact ⟨0, mem_univ _, inv_pos.mpr (binCollision_pos _)⟩

theorem collisionWeight_pos (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) :
    0 < collisionWeight m j := div_pos (inv_pos.mpr (binCollision_pos _)) (collisionPartition_pos _ _)

theorem collisionWeight_sum (m : ℕ) (r : ℕ) [NeZero r] :
    ∑ j : Fin r, collisionWeight m j = 1 := by
  rw [show (∑ j : Fin r, collisionWeight m j) = collisionPartition m r / collisionPartition m r by
    simp only [collisionWeight, ← sum_div, collisionPartition],
    div_self (collisionPartition_pos m r).ne']

theorem collisionPartition_inv_formula (m r : ℕ) [NeZero r] :
    (collisionPartition m r)⁻¹ = binCollision m * ((2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1)) := by
  have hs : collisionPartition m r = (binCollision (m+1))⁻¹ + ((r:ℝ)-1)*(binCollision m)⁻¹ := by
    have h (j : Fin r) : (binCollision (rowDegree m j))⁻¹ = (binCollision m)⁻¹ +
        if j=0 then (binCollision (m+1))⁻¹ - (binCollision m)⁻¹ else 0 := by
      by_cases hj : j=0 <;> simp [rowDegree, hj]
    unfold collisionPartition
    simp_rw [h, sum_add_distrib]
    simp [nsmul_eq_mul]
    ring
  apply inv_eq_of_mul_eq_one_right
  rw [hs, binCollision_succ]
  have hm : binCollision m ≠ 0 := (binCollision_pos m).ne'
  have h₁ : (2*(m:ℝ)+1) ≠ 0 := by positivity
  have h₂ : (2*(m:ℝ)+2) ≠ 0 := by positivity
  have h₃ : (r:ℝ)*(2*(m:ℝ)+1)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem collisionWeight_formula (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) :
    collisionWeight m j = (if j=0 then 2*(m:ℝ)+2 else 2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1) := by
  rw [collisionWeight, div_eq_mul_inv, collisionPartition_inv_formula]
  have hm : binCollision m ≠ 0 := (binCollision_pos m).ne'
  have h₁ : (2*(m:ℝ)+1) ≠ 0 := by positivity
  have h₂ : (2*(m:ℝ)+2) ≠ 0 := by positivity
  by_cases hj : j=0
  · simp only [hj, rowDegree, ite_true, binCollision_succ]
    field_simp
  · simp only [hj, rowDegree, ite_false]
    field_simp

def collisionInput (m : ℕ) (r : ℕ) [NeZero r] : ℝ[X] :=
  freePoly (collisionWeight m : Fin r → ℝ)

def collisionOutput (m : ℕ) (r : ℕ) [NeZero r] : ℝ[X] :=
  endpointPoly r ^ m * collisionInput m r

def binScore (m k : ℕ) : ℝ := binMass m k / binCollision m

theorem collisionOutput_row (m : ℕ) (r : ℕ) [NeZero r] (k : ℕ) (j : Fin r) :
    (collisionOutput m r).coeff (k*r+j.val) = binScore (rowDegree m j) k / collisionPartition m r := by
  rw [collisionOutput, collisionInput, coeff_candidate]
  simp only [collisionWeight, binScore, div_eq_mul_inv]
  ring

theorem collisionOutput_isLaw (m r : ℕ) [NeZero r] :
    IsLaw ((m+1)*r) (collisionOutput m r) :=
  candidate_isLaw m _ (fun j => (collisionWeight_pos m j).le) (collisionWeight_sum m r)

theorem collisionInput_isLaw (m r : ℕ) [NeZero r] : IsLaw r (collisionInput m r) :=
  free_isLaw _ (fun j => (collisionWeight_pos m j).le) (collisionWeight_sum m r)

theorem collisionInput_coeff (m r : ℕ) [NeZero r] (k : ℕ) (hk : k ≤ r) :
    (collisionInput m r).coeff k =
      (if k=0 ∨ k=r then (m:ℝ)+1 else 2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1) := by
  let D := (r:ℝ)*(2*(m:ℝ)+1)+1
  have hhalf : ((2*(m:ℝ)+2)/D)/2 = ((m:ℝ)+1)/D := by ring
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rcases eq_or_lt_of_le hk with rfl | hk'
  · simp only [collisionInput, free_coeff_top, collisionWeight_formula, ite_true, or_true]
    exact hhalf
  · let j : Fin r := ⟨k,hk'⟩
    change (freePoly (collisionWeight m : Fin r → ℝ)).coeff j.val = _
    rw [free_coeff, collisionWeight_formula, collisionWeight_formula]
    by_cases hj : j=0
    · have h0 : k = 0 := congrArg Fin.val hj
      simp [hj, h0]
      exact hhalf
    · have h0 : k ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, h0, hk'.ne]

private theorem paddedCollision (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) :
    (∑ k : Fin (m+2), binMass (rowDegree m j) k ^ 2) = binCollision (rowDegree m j) := by
  by_cases hj : j = 0
  · rw [show rowDegree m j = m+1 by simp [rowDegree, hj]]
    rfl
  · rw [show rowDegree m j = m by simp [rowDegree, hj]]
    rw [binCollision, Fin.sum_univ_castSucc]
    simp [binMass]

theorem collisionOutput_energy (m r : ℕ) [NeZero r] :
    energy ((m+1)*r) (collisionOutput m r) = (collisionPartition m r)⁻¹ := by
  have hdeg := (collisionOutput_isLaw m r).degree_le
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  unfold energy
  rw [← rowSum_eq_range hr _ (fun k hk => by rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]; norm_num)]
  simp_rw [collisionOutput, collisionInput, coeff_candidate, mul_pow, ← mul_sum, paddedCollision]
  have hterm (j : Fin r) : collisionWeight m j ^ 2 * binCollision (rowDegree m j) =
      (binCollision (rowDegree m j))⁻¹ / collisionPartition m r ^ 2 := by
    unfold collisionWeight
    field_simp [(binCollision_pos (rowDegree m j)).ne', (collisionPartition_pos m r).ne']
  simp_rw [hterm]
  rw [← sum_div]
  change collisionPartition m r / collisionPartition m r ^ 2 = _
  field_simp [(collisionPartition_pos m r).ne']

/-- The collision objective is the squared Euclidean norm of the output law. -/
def coeffPairing (N : ℕ) (p q : ℝ[X]) : ℝ := ∑ k ∈ range (N+1), p.coeff k * q.coeff k

theorem energy_comparison_identity (N : ℕ) (p q : ℝ[X]) :
    energy N p = energy N q + 2*(coeffPairing N p q - energy N q) + energy N (p-q) := by
  simp only [energy, coeffPairing, coeff_sub, ← sum_sub_distrib]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem energy_min_of_pairing {N : ℕ} {p q : ℝ[X]}
    (h : energy N q ≤ coeffPairing N p q) : energy N q ≤ energy N p := by
  linarith [energy_comparison_identity N p q, energy_nonneg N (p-q)]

theorem energy_min_eq_iff {N : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (h : energy N q ≤ coeffPairing N p q) : energy N p = energy N q ↔ p = q := by
  constructor
  · intro he
    have hz : energy N (p-q) = 0 := by
      linarith [energy_comparison_identity N p q, energy_nonneg N (p-q)]
    exact sub_eq_zero.mp ((energy_eq_zero_iff ((natDegree_sub_le _ _).trans (max_le hp hq))).mp hz)
  · rintro rfl
    rfl

end BoundedSumEntropy
