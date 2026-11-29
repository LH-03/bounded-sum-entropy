import BoundedSumEntropy.CollisionOrbits
import BoundedSumEntropy.FactorRecovery
import BoundedSumEntropy.Independent

/-! # Minimum collision probability and every equality case -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

private theorem collisionOutput_coeff_score (m r s : ℕ) [NeZero r] :
    (collisionOutput m r).coeff s = gridBinScore m r s / collisionPartition m r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  let j : Fin r := ⟨s%r,Nat.mod_lt s hr⟩
  have hj : j=0 ↔ s%r=0 := Fin.ext_iff
  have h := collisionOutput_row m r (s/r) j
  rw [show s/r*r+j.val=s by change s/r*r+s%r=s; rw [mul_comm,add_comm,Nat.mod_add_div]] at h
  by_cases h0 : s%r=0 <;> simpa [rowDegree, gridBinScore, hj, h0] using h

private theorem symmetric_collision_bound (m r : ℕ) [NeZero r] (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hs : ∀ i, (p i).reflect r = p i) :
    let N := (m+1)*r
    let P := ∏ i, p i
    let Q := collisionOutput m r
    energy N Q ≤ energy N P ∧ (energy N P = energy N Q ↔ P = Q) := by
  dsimp only
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hP : IsLaw ((m+1)*r) (∏ i, p i) := by
    simpa using (IsLaw.prod (s := univ) (fun i _ => hp i))
  have hs' := symmetric_gridBinScore_ge hr p hp hs
  have hpair : energy ((m+1)*r) (collisionOutput m r) ≤
      coeffPairing ((m+1)*r) (∏ i, p i) (collisionOutput m r) := by
    rw [collisionOutput_energy, coeffPairing]
    simp_rw [collisionOutput_coeff_score, mul_div_assoc', ← sum_div,
      ← polynomialScore_range _ hP.degree_le, ← one_div]
    exact div_le_div_of_nonneg_right hs' (collisionPartition_pos m r).le
  exact ⟨energy_min_of_pairing hpair,
    energy_min_eq_iff hP.degree_le (collisionOutput_isLaw _ _).degree_le hpair⟩

theorem collision_optimality (m r : ℕ) [NeZero r] (hr : 2 ≤ r) (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) :
    let N := (m+1)*r
    let v := binCollision m * ((2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1))
    v ≤ energy N (∏ i, p i) ∧
      (energy N (∏ i, p i) = v ↔ ∃ i, p i = collisionInput m r ∧ ∀ j ≠ i, p j = endpointPoly r) := by
  dsimp only
  have hr' : 0 < r := by omega
  have h1 : IsLaw 0 (1 : ℝ[X]) := ⟨by simp, fun k => by rw [coeff_one]; split <;> norm_num, by simp⟩
  have hrefl := product_reflection univ p (fun i _ => hp i) 1 h1
  simp only [card_univ, Fintype.card_fin, Nat.add_zero, mul_one, mem_univ, forall_const] at hrefl
  let q := collisionOutput m r
  let N := (m+1)*r
  have henergy : energy N q = binCollision m * ((2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1)) :=
    (collisionOutput_energy m r).trans (collisionPartition_inv_formula m r)
  rw [← henergy]
  have hsym := symmetric_collision_bound m r (fun i => reflectMean r (p i))
    (fun i => (hp i).reflectMean) (fun i => reflectMean_symmetric r (p i))
  dsimp only at hsym
  exact ⟨hsym.1.trans hrefl.1, by
    constructor
    · intro he
      have he' : energy N (∏ i, reflectMean r (p i)) = energy N (∏ i, p i) := by
        apply le_antisymm hrefl.1
        rw [he]
        exact hsym.1
      have hs := hrefl.2.mp he'
      have hout := (symmetric_collision_bound m r p hp (fun i => (hs i).symm)).2.mp he
      have hneq : collisionInput m r ≠ endpointPoly r := by
        intro hf
        have ht : 0 < (collisionInput m r).coeff 1 := by
          rw [collisionInput_coeff m r 1 (by omega), ite_eq_right (by omega)]
          positivity
        simp [hf, endpoint_coeff hr', show (1:ℕ) ≠ r by omega] at ht
      exact recover_inputs hr' p hp (collisionInput_isLaw m r) hneq hout
    · rintro ⟨i,hi,hrest⟩
      rw [prod_distinguished i hi hrest]
      rfl⟩

theorem collision_attained (m r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    ∃ p : Fin (m+1) → ℝ[X], (∀ i, IsLaw r (p i)) ∧
      energy ((m+1)*r) (∏ i, p i) = binCollision m * ((2*(m:ℝ)+1)/((r:ℝ)*(2*(m:ℝ)+1)+1)) := by
  let p (i : Fin (m+1)) := if i=0 then collisionInput m r else endpointPoly r
  have hp (i : Fin (m+1)) : IsLaw r (p i) := by
    unfold p
    split
    · exact collisionInput_isLaw m r
    · exact endpoint_isLaw (by omega)
  refine ⟨p, hp, (collision_optimality m r hr p hp).2.mpr ⟨0, by simp [p], ?_⟩⟩
  intro j hj
  simp [p, hj]

theorem collision_minimum_polynomial (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    let v := (((2*(n-1)).choose (n-1) : ℝ)/4^(n-1)) *
      ((2*(n:ℝ)-1)/((r:ℝ)*(2*(n:ℝ)-1)+1))
    let D := (r:ℝ)*(2*(n:ℝ)-1)+1
    (∃ p : Fin n → ℝ[X], (∀ i, IsLaw r (p i)) ∧ energy (n*r) (∏ i, p i) = v) ∧
      ∀ p : Fin n → ℝ[X], (∀ i, IsLaw r (p i)) →
        v ≤ energy (n*r) (∏ i, p i) ∧ (energy (n*r) (∏ i, p i) = v ↔
          ∃ i, (∀ k ≤ r, (p i).coeff k = (if k=0 ∨ k=r then (n:ℝ) else 2*(n:ℝ)-1)/D) ∧
            ∀ j ≠ i, p j = endpointPoly r) := by
  let : NeZero r := ⟨by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  dsimp only
  have hc : 2*((m+1:ℕ):ℝ)-1 = 2*(m:ℝ)+1 := by push_cast; ring
  simp only [Nat.add_sub_cancel, hc, ← binCollision_formula]
  refine ⟨collision_attained m r hr, fun p hp => ?_⟩
  obtain ⟨hmin, heq⟩ := collision_optimality m r hr p hp
  refine ⟨hmin, heq.trans ?_⟩
  constructor
  · rintro ⟨i,hi,hrest⟩
    exact ⟨i, fun k hk => by rw [hi]; simpa only [Nat.cast_add, Nat.cast_one] using collisionInput_coeff m r k hk, hrest⟩
  · rintro ⟨i,hi,hrest⟩
    refine ⟨i, law_ext (hp i) (collisionInput_isLaw m r) (fun k hk => ?_), hrest⟩
    simpa only [collisionInput_coeff m r k hk, Nat.cast_add, Nat.cast_one] using hi k hk

/-- Theorem 1.3. For the full product simplex, the probability that independent
copies of the ordinary sum agree attains the stated minimum. Equality holds
exactly for the specified distinguished law and `n−1` fair endpoint laws. -/
theorem theorem_1_3 (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    let v := (((2*(n-1)).choose (n-1) : ℝ)/4^(n-1)) *
      ((2*(n:ℝ)-1)/((r:ℝ)*(2*(n:ℝ)-1)+1))
    let D := (r:ℝ)*(2*(n:ℝ)-1)+1
    (∃ p ∈ inputSimplex n r, independentCollision p = v) ∧
      ∀ p ∈ inputSimplex n r, v ≤ independentCollision p ∧ (independentCollision p = v ↔
        ∃ i, (∀ k : Fin (r+1), p i k = (if k.val=0 ∨ k.val=r then (n:ℝ) else 2*(n:ℝ)-1)/D) ∧
          ∀ j ≠ i, ∀ k : Fin (r+1), p j k = if k.val=0 ∨ k.val=r then 1/2 else 0) := by
  dsimp only
  obtain ⟨⟨p,hp,he⟩,hopt⟩ := collision_minimum_polynomial n r hn hr
  have hr' : 0 < r := by omega
  refine ⟨⟨fun i k => (p i).coeff k.val, ?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨fun k => (hp i).nonneg k.val, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => (p i).coeff k), (hp i).sum_coeff]
  · have hmass (i : Fin n) : massPoly (fun k : Fin (r+1) => (p i).coeff k.val) = p i := massPoly_of_law (hp i)
    simp_rw [independentCollision_eq_energy, hmass]
    exact he
  · intro u hu
    let P (i : Fin n) := massPoly (u i)
    have hP (i : Fin n) : IsLaw r (P i) := massPoly_isLaw (hu i).1 (hu i).2
    rw [independentCollision_eq_energy]
    obtain ⟨hle,heq⟩ := hopt P hP
    refine ⟨hle, heq.trans ?_⟩
    constructor
    · rintro ⟨i,hi,hrest⟩
      refine ⟨i, fun k => (massPoly_coeff (u i) k).symm.trans (hi k.val (Nat.le_of_lt_succ k.isLt)), ?_⟩
      intro j hj k
      rw [← massPoly_coeff (u j) k]
      change (P j).coeff k.val = _
      rw [hrest j hj, endpoint_coeff hr']
    · rintro ⟨i,hi,hrest⟩
      refine ⟨i, fun k hk => ?_, fun j hj => ?_⟩
      · let a : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
        exact (massPoly_coeff (u i) a).trans (hi a)
      · apply law_ext (hP j) (endpoint_isLaw hr')
        intro k hk
        let a : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
        exact (massPoly_coeff (u j) a).trans ((hrest j hj a).trans (endpoint_coeff hr' k).symm)

end BoundedSumEntropy
