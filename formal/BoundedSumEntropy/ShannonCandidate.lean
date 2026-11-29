import BoundedSumEntropy.Independent

/-! # The Shannon candidate and the lower bound for the unrestricted maximum -/

noncomputable section

open Finset Polynomial Set
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-- The normalizer in (1) of the manuscript. -/
def shannonZ (n r : ℕ) : ℝ := Real.exp (binEntropy n) + ((r:ℝ)-1)*Real.exp (binEntropy (n-1))

def shannonWeight (m : ℕ) {r : ℕ} [NeZero r] : Fin r → ℝ := gibbs (fun j => binEntropy (rowDegree m j))

def shannonInput (m r : ℕ) [NeZero r] : ℝ[X] := freePoly (shannonWeight m : Fin r → ℝ)

theorem shannon_partition_formula (m r : ℕ) [NeZero r] :
    partition (fun j : Fin r => binEntropy (rowDegree m j)) = shannonZ (m+1) r := by
  have h (j : Fin r) : Real.exp (binEntropy (rowDegree m j)) = Real.exp (binEntropy m) +
      if j=0 then Real.exp (binEntropy (m+1))-Real.exp (binEntropy m) else 0 := by
    by_cases hj : j=0 <;> simp [rowDegree, hj]
  unfold partition shannonZ
  simp_rw [h, sum_add_distrib]
  simp [nsmul_eq_mul]
  ring

theorem shannonInput_isLaw (m r : ℕ) [NeZero r] : IsLaw r (shannonInput m r) :=
  free_isLaw _ (fun j => (gibbs_pos _ j).le) (sum_gibbs _)

theorem shannonInput_coeff (m r : ℕ) [NeZero r] (k : ℕ) (hk : k ≤ r) :
    (shannonInput m r).coeff k =
      if k=0 ∨ k=r then Real.exp (binEntropy (m+1))/(2*shannonZ (m+1) r)
      else Real.exp (binEntropy m)/shannonZ (m+1) r := by
  have hw (j : Fin r) : shannonWeight m j = Real.exp (binEntropy (rowDegree m j))/shannonZ (m+1) r := by
    simp [shannonWeight, gibbs, shannon_partition_formula]
  unfold shannonInput
  rcases eq_or_lt_of_le hk with rfl | hk'
  · rw [free_coeff_top, hw]
    simp [rowDegree, div_div, mul_comm]
  · let j : Fin r := ⟨k,hk'⟩
    change (freePoly (shannonWeight m : Fin r → ℝ)).coeff j.val = _
    rw [free_coeff, hw, hw]
    by_cases hj : j=0
    · have h0 : k = 0 := congrArg Fin.val hj
      simp [h0, hj, rowDegree, div_div, mul_comm]
    · have h0 : k ≠ 0 := fun h => hj (Fin.ext h)
      simp [h0, hj, hk'.ne, rowDegree]

theorem independentEntropy_grid {m r : ℕ} (hr : 0 < r) (p : Fin (m+1) → Fin (r+1) → ℝ)
    (hp : p ∈ inputSimplex (m+1) r) :
    independentEntropy p = gridEntropy (m+1) r (∏ i, massPoly (p i)) := by
  let P := ∏ i, massPoly (p i)
  have hP : IsLaw ((m+1)*r) P := by
    simpa only [P, card_univ, Fintype.card_fin] using
      (IsLaw.prod (s := univ) (fun (i : Fin (m+1)) _ => massPoly_isLaw (hp i).1 (hp i).2))
  unfold independentEntropy gridEntropy entropy
  simp_rw [← independentSumMass_eq_coeff]
  symm
  apply rowSum_eq_range (m := m) hr (fun k => Real.negMulLog (P.coeff k))
  intro k hk
  rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hk), Real.negMulLog_zero]

theorem shannon_candidate_attained (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ p ∈ inputSimplex n r, independentEntropy p = Real.log (shannonZ n r) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  let : NeZero r := ⟨by omega⟩
  let P (i : Fin (m+1)) := if i=0 then shannonInput m r else endpointPoly r
  have hP (i : Fin (m+1)) : IsLaw r (P i) := by
    unfold P
    split
    · exact shannonInput_isLaw m r
    · exact endpoint_isLaw hr
  let p (i : Fin (m+1)) (k : Fin (r+1)) := (P i).coeff k.val
  have hp : p ∈ inputSimplex (m+1) r := by
    intro i
    refine ⟨fun k => (hP i).nonneg k.val, ?_⟩
    unfold p
    rw [Fin.sum_univ_eq_sum_range (fun k => (P i).coeff k), (hP i).sum_coeff]
  refine ⟨p, hp, ?_⟩
  rw [independentEntropy_grid hr _ hp]
  have hmass (i : Fin (m+1)) : massPoly (p i) = P i := massPoly_of_law (hP i)
  simp_rw [hmass]
  rw [prod_distinguished (r := r) (f := shannonInput m r) (0 : Fin (m+1))
    (by simp [P]) (fun j hj => by simp [P, hj])]
  simpa only [shannonInput, shannonWeight, shannon_partition_formula] using
    (candidate_attains (r := r) m)

/-- Maximum Shannon entropy over all independent inputs on the stated alphabet. -/
def maximumEntropy (n r : ℕ) : ℝ := sSup (independentEntropy '' inputSimplex n r)

theorem maximumEntropy_attained (n r : ℕ) :
    ∃ p ∈ inputSimplex n r, independentEntropy p = maximumEntropy n r ∧
      ∀ q ∈ inputSimplex n r, independentEntropy q ≤ maximumEntropy n r := by
  obtain ⟨p,hp,hmax⟩ := maximum_entropy_exists n r
  have hg : IsGreatest (independentEntropy '' inputSimplex n r) (independentEntropy p) := by
    refine ⟨⟨p,hp,rfl⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hmax q hq
  have hs : maximumEntropy n r = independentEntropy p := hg.isLUB.csSup_eq ⟨_,hg.1⟩
  exact ⟨p,hp,hs.symm,fun q hq => by rw [hs]; exact hmax q hq⟩

theorem shannon_candidate_lower_bound (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Real.log (shannonZ n r) ≤ maximumEntropy n r := by
  obtain ⟨p,hp,he⟩ := shannon_candidate_attained n r hn hr
  obtain ⟨_,_,_,h⟩ := maximumEntropy_attained n r
  rw [← he]
  exact h p hp

end BoundedSumEntropy
