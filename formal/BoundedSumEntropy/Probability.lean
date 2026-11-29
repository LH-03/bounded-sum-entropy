import BoundedSumEntropy.Candidate
import BoundedSumEntropy.CollisionReflection
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Finite laws and convolution of independent inputs -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-- Coefficients are the masses of the outcomes, including outcomes of mass zero. -/
structure IsLaw (r : ℕ) (p : ℝ[X]) : Prop where
  degree_le : p.natDegree ≤ r
  nonneg : ∀ k, 0 ≤ p.coeff k
  eval_one : p.eval 1 = 1

theorem IsLaw.ne_zero {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) : p ≠ 0 := by
  rintro rfl
  have h := hp.eval_one
  simp at h

theorem IsLaw.sum_coeff {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    ∑ k ∈ range (r+1), p.coeff k = 1 := by
  have hd := hp.degree_le
  rw [← hp.eval_one, eval_eq_sum_range' (by omega : p.natDegree < r+1)]
  simp

theorem law_ext {r : ℕ} {p q : ℝ[X]} (hp : IsLaw r p) (hq : IsLaw r q)
    (h : ∀ k ≤ r, p.coeff k = q.coeff k) : p = q := by
  ext k
  by_cases hk : k ≤ r
  · exact h k hk
  · have hp' := hp.degree_le
    have hq' := hq.degree_le
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]

theorem endpoint_coeff {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (endpointPoly r).coeff k = if k = 0 ∨ k = r then 1/2 else 0 := by
  by_cases hk : k = 0 <;> by_cases hkr : k = r <;>
    simp_all [endpointPoly, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one]

theorem endpoint_isLaw {r : ℕ} (hr : 0 < r) : IsLaw r (endpointPoly r) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_), ?_, endpoint_eval_one _⟩
  · simp [endpoint_coeff hr, show k ≠ 0 by omega, show k ≠ r by omega]
  · intro k
    rw [endpoint_coeff hr]
    split <;> norm_num

theorem IsLaw.mul {r s : ℕ} {p q : ℝ[X]} (hp : IsLaw r p) (hq : IsLaw s q) :
    IsLaw (r+s) (p*q) := by
  refine ⟨natDegree_mul_le_of_le hp.degree_le hq.degree_le, fun k => ?_, by simp [hp.eval_one,hq.eval_one]⟩
  rw [coeff_mul]
  exact sum_nonneg (fun _ _ => mul_nonneg (hp.nonneg _) (hq.nonneg _))

theorem IsLaw.prod {ι : Type*} {s : Finset ι} {r : ℕ} {p : ι → ℝ[X]}
    (hp : ∀ i ∈ s, IsLaw r (p i)) : IsLaw (s.card*r) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, zero_mul, prod_empty]
    exact ⟨by simp, fun k => by rw [coeff_one]; split <;> norm_num, by simp⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, Nat.add_mul, one_mul, add_comm, prod_insert ha]
    exact (hp a (mem_insert_self _ _)).mul (ih (fun i hi => hp i (mem_insert_of_mem hi)))

theorem IsLaw.reflect {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) : IsLaw r (p.reflect r) := by
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl hp.degree_le), fun k => ?_, ?_⟩
  · rw [coeff_reflect]
    exact hp.nonneg _
  · let : Invertible (1 : ℝ) := invertibleOne
    have h := eval₂_reflect_mul_pow (RingHom.id ℝ) (1 : ℝ) r p hp.degree_le
    rw [invOf_one, one_pow, mul_one] at h
    exact h.trans hp.eval_one

theorem IsLaw.reflectMean {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) : IsLaw r (reflectMean r p) := by
  have hq := hp.reflect
  refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hp.degree_le hq.degree_le)),
    fun k => ?_, ?_⟩
  · simpa [BoundedSumEntropy.reflectMean, coeff_C_mul, coeff_add] using
      mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (add_nonneg (hp.nonneg k) (hq.nonneg k))
  · norm_num [BoundedSumEntropy.reflectMean, hp.eval_one, hq.eval_one]

theorem reflectMean_symmetric (r : ℕ) (p : ℝ[X]) : (reflectMean r p).reflect r = reflectMean r p := by
  rw [reflectMean, reflect_C_mul, reflect_add, reflect_reflect, add_comm]

/-- Mass polynomial of an arbitrary law on the full supported alphabet. -/
def massPoly {r : ℕ} (p : Fin (r+1) → ℝ) : ℝ[X] := ∑ k, monomial k.val (p k)

theorem massPoly_coeff {r : ℕ} (p : Fin (r+1) → ℝ) (k : Fin (r+1)) :
    (massPoly p).coeff k.val = p k := by
  classical
  rw [massPoly, Polynomial.finsetSum_coeff, sum_eq_single k]
  · simp
  · intro j _ hj
    simp [coeff_monomial, show j.val ≠ k.val from fun h => hj (Fin.ext h)]
  · simp

theorem massPoly_isLaw {r : ℕ} {p : Fin (r+1) → ℝ}
    (hn : ∀ k, 0 ≤ p k) (h : ∑ k, p k = 1) : IsLaw r (massPoly p) := by
  have hd : (massPoly p).natDegree ≤ r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [massPoly, Polynomial.finsetSum_coeff]
    apply sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right (by omega)]
  refine ⟨hd, fun k => ?_, ?_⟩
  · by_cases hk : k < r+1
    · exact (massPoly_coeff p ⟨k,hk⟩).symm ▸ hn ⟨k,hk⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · simpa [massPoly, Polynomial.eval_finsetSum] using h

theorem free_isLaw {r : ℕ} [NeZero r] (w : Fin r → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) : IsLaw r (freePoly w) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_), fun k => ?_, free_eval_one w hw⟩
  · rw [freePoly, Polynomial.finsetSum_coeff]
    apply sum_eq_zero
    intro j _
    split_ifs
    · rw [coeff_C_mul, endpoint_coeff hr, ite_eq_right (by omega), mul_zero]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · rw [freePoly, Polynomial.finsetSum_coeff]
    apply sum_nonneg
    intro j _
    split_ifs
    · rw [coeff_C_mul]
      exact mul_nonneg (hn j) ((endpoint_isLaw hr).nonneg k)
    · rw [coeff_C_mul, coeff_X_pow]
      exact mul_nonneg (hn j) (by split <;> norm_num)

theorem free_coeff {r : ℕ} [NeZero r] (w : Fin r → ℝ) (j : Fin r) :
    (freePoly w).coeff j.val = if j = 0 then w 0 / 2 else w j := by
  have h := coeff_candidate 0 w 0 j
  simp only [pow_zero, one_mul, zero_mul, zero_add] at h
  rw [h]
  by_cases hj : j = 0
  · subst j
    simp [rowDegree, binMass, div_eq_mul_inv]
  · simp [rowDegree, binMass, hj]

theorem free_coeff_top {r : ℕ} [NeZero r] (w : Fin r → ℝ) :
    (freePoly w).coeff r = w 0 / 2 := by
  simpa [rowDegree, binMass, div_eq_mul_inv] using coeff_candidate 0 w 1 (0 : Fin r)

theorem IsLaw.pow {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) (m : ℕ) : IsLaw (m*r) (p^m) := by
  simpa using (IsLaw.prod (s := (univ : Finset (Fin m))) (p := fun _ => p) (fun _ _ => hp))

theorem candidate_isLaw {r : ℕ} [NeZero r] (m : ℕ) (w : Fin r → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) :
    IsLaw ((m+1)*r) (endpointPoly r ^ m * freePoly w) := by
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  simpa only [Nat.add_mul, one_mul] using ((endpoint_isLaw hr).pow m).mul (free_isLaw w hn hw)

theorem prod_distinguished {m r : ℕ} {p : Fin (m+1) → ℝ[X]} {f : ℝ[X]}
    (i : Fin (m+1)) (hi : p i = f) (hrest : ∀ j ≠ i, p j = endpointPoly r) :
    ∏ j, p j = endpointPoly r ^ m * f := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i), hi, prod_congr rfl (fun j hj => hrest j (mem_erase.mp hj).1),
    prod_const, card_erase_of_mem (mem_univ i)]
  simp [mul_comm]

theorem rowSum_eq_range {m r : ℕ} (hr : 0 < r) (F : ℕ → ℝ)
    (hF : ∀ k, (m+1)*r < k → F k = 0) :
    ∑ j : Fin r, ∑ k : Fin (m+2), F (k.val*r+j.val) = ∑ k ∈ range ((m+1)*r+1), F k := by
  calc
    _ = ∑ k : Fin (m+2), ∑ j : Fin r, F (k.val*r+j.val) := sum_comm
    _ = ∑ pair : Fin (m+2) × Fin r, F (pair.1.val*r+pair.2.val) :=
      (Fintype.sum_prod_type (fun pair : Fin (m+2) × Fin r => F (pair.1.val*r+pair.2.val))).symm
    _ = ∑ k : Fin ((m+2)*r), F k.val := by
      apply Fintype.sum_equiv finProdFinEquiv
      intro i
      change F (i.1.val*r+i.2.val) = F (i.2.val+r*i.1.val)
      rw [add_comm, mul_comm r]
    _ = ∑ k ∈ range ((m+1)*r+1), F k := by
      rw [Fin.sum_univ_eq_sum_range]
      symm
      have hsize : (m+1)*r+1 ≤ (m+2)*r := calc
        _ ≤ (m+1)*r+r := Nat.add_le_add_left hr _
        _ = _ := by simp [Nat.add_mul, two_mul, Nat.add_assoc]
      apply sum_subset (range_mono hsize)
      intro i _ hi
      exact hF _ (by simpa using hi)

theorem product_reflection {ι : Type*} (s : Finset ι) {r M : ℕ} (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, IsLaw r (p i)) (R : ℝ[X]) (hR : IsLaw M R) :
    let n := s.card*r+M
    let es := energy n ((∏ i ∈ s, reflectMean r (p i))*R)
    let ep := energy n ((∏ i ∈ s, p i)*R)
    es ≤ ep ∧ (es = ep ↔ ∀ i ∈ s, p i = (p i).reflect r) := by
  classical
  induction s using Finset.induction_on generalizing M R with
  | empty => simp
  | insert a s ha ih =>
    dsimp only
    have hpa := hp a (mem_insert_self _ _)
    have hps : ∀ i ∈ s, IsLaw r (p i) := fun i hi => hp i (mem_insert_of_mem hi)
    have hsR := (IsLaw.prod hps).mul hR
    have hfirst := ih hps (reflectMean r (p a)*R) (hpa.reflectMean.mul hR)
    dsimp only at hfirst
    have hnum : (insert a s).card*r+M = r+(s.card*r+M) := by
      rw [card_insert_of_notMem ha, Nat.add_mul, one_mul]
      omega
    rw [hnum, prod_insert ha, prod_insert ha]
    let E := energy (r+(s.card*r+M))
    let P := ∏ i ∈ s, p i
    let Q := ∏ i ∈ s, reflectMean r (p i)
    have h₁ : E (reflectMean r (p a)*Q*R) ≤ E (reflectMean r (p a)*P*R) ∧
        (E (reflectMean r (p a)*Q*R) = E (reflectMean r (p a)*P*R) ↔
          ∀ i ∈ s, p i = (p i).reflect r) := by
      have hn : s.card*r+(r+M) = r+(s.card*r+M) := by omega
      rw [hn] at hfirst
      simpa only [E, P, Q, mul_assoc, mul_left_comm] using hfirst
    have h₂ : E (reflectMean r (p a)*P*R) ≤ E (p a*P*R) := by
      simpa only [E, P, mul_assoc] using reflection_energy_le (p a) _ hpa.degree_le hsR.degree_le
    have h₂' : E (reflectMean r (p a)*P*R) = E (p a*P*R) ↔ p a = (p a).reflect r := by
      simpa only [E, P, mul_assoc] using reflection_energy_eq_iff (p a) _ hpa.degree_le hsR.degree_le hsR.ne_zero
    refine ⟨h₁.1.trans h₂, ?_⟩
    constructor
    · intro he i hi
      change E (reflectMean r (p a)*Q*R) = E (p a*P*R) at he
      have hleft : E (reflectMean r (p a)*P*R) ≤ E (reflectMean r (p a)*Q*R) := by
        rw [he]; exact h₂
      have hright : E (p a*P*R) ≤ E (reflectMean r (p a)*P*R) := by
        rw [← he]; exact h₁.1
      obtain rfl | hi := mem_insert.mp hi
      · exact h₂'.mp (le_antisymm h₂ hright)
      · exact h₁.2.mp (le_antisymm h₁.1 hleft) i hi
    · intro he
      exact (h₁.2.mpr (fun i hi => he i (mem_insert_of_mem hi))).trans (h₂'.mpr (he _ (mem_insert_self _ _)))

end BoundedSumEntropy
