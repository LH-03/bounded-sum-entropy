import BoundedSumEntropy.Probability
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp

/-! # The finite product measure and the entropy maximization domain -/

noncomputable section

open Finset Polynomial Set
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

private theorem prod_monomial_eq {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → ℝ) :
    ∏ i ∈ s, monomial (k i) (a i) = monomial (∑ i ∈ s, k i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [prod_insert hi, sum_insert hi, ih, monomial_mul_monomial]

/-- The mass of `s` when each input is sampled independently. The product is the
probability of one input tuple and the indicator tests its ordinary integer sum. -/
def independentSumMass {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (p : ι → Fin (r+1) → ℝ) (s : ℕ) : ℝ :=
  ∑ x : ι → Fin (r+1), if (∑ i, (x i).val) = s then (∏ i, p i (x i)) else 0

theorem independentSumMass_eq_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (p : ι → Fin (r+1) → ℝ) (s : ℕ) : (∏ i, massPoly (p i)).coeff s = independentSumMass p s := by
  classical
  unfold massPoly independentSumMass
  rw [Finset.prod_univ_sum (fun _ : ι => (univ : Finset (Fin (r+1))))
    (fun i j => monomial j.val (p i j)), Fintype.piFinset_univ, Polynomial.finsetSum_coeff]
  simp_rw [prod_monomial_eq, coeff_monomial]

theorem massPoly_of_law {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    massPoly (fun k : Fin (r+1) => p.coeff k.val) = p := by
  unfold massPoly
  rw [Fin.sum_univ_eq_sum_range (fun k => monomial k (p.coeff k))]
  rw [← p.sum_over_range' (f := fun k a => monomial k a) (fun _ => by simp) (r+1)
    (Nat.lt_succ_of_le hp.degree_le), sum_monomial_eq]

/-- The chance that two independent copies of the sum coincide, as a sum over the
common output symbol. The output has support in `0, …, n*r`. -/
def independentCollision {n r : ℕ} (p : Fin n → Fin (r+1) → ℝ) : ℝ :=
  ∑ s ∈ range (n*r+1), independentSumMass p s * independentSumMass p s

theorem independentCollision_eq_energy {n r : ℕ} (p : Fin n → Fin (r+1) → ℝ) :
    independentCollision p = energy (n*r) (∏ i, massPoly (p i)) := by
  simp only [independentCollision, energy, independentSumMass_eq_coeff, pow_two]

/-- The set of all product distributions on the input alphabet. -/
def inputSimplex (n r : ℕ) : Set (Fin n → Fin (r+1) → ℝ) :=
  {p | ∀ i, (∀ k, 0 ≤ p i k) ∧ ∑ k, p i k = 1}

def independentEntropy {n r : ℕ} (p : Fin n → Fin (r+1) → ℝ) : ℝ :=
  ∑ s ∈ range (n*r+1), Real.negMulLog (independentSumMass p s)

theorem continuous_independentEntropy (n r : ℕ) :
    Continuous (independentEntropy : (Fin n → Fin (r+1) → ℝ) → ℝ) := by
  classical
  unfold independentEntropy independentSumMass
  apply continuous_finsetSum
  intro s _
  apply Real.continuous_negMulLog.comp
  apply continuous_finsetSum
  intro x _
  by_cases hx : ∑ i, (x i).val = s
  · simp only [hx, ite_true]
    exact continuous_finsetProd _ (fun i _ => (continuous_apply (x i)).comp (continuous_apply i))
  · simp only [hx, ite_false]
    exact continuous_const

theorem inputSimplex_compact (n r : ℕ) : IsCompact (inputSimplex n r) := by
  classical
  have hc : IsClosed (inputSimplex n r) := by
    rw [show inputSimplex n r = ⋂ i : Fin n, ((⋂ k : Fin (r+1), {p | 0 ≤ p i k}) ∩ {p | ∑ k, p i k = 1}) by
      ext p; simp [inputSimplex]]
    refine isClosed_iInter (fun i => IsClosed.inter (isClosed_iInter fun k => ?_) ?_)
    · exact isClosed_le continuous_const ((continuous_apply k).comp (continuous_apply i))
    · exact isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).comp (continuous_apply i)) continuous_const
  refine (isCompact_Icc (α := Fin n → Fin (r+1) → ℝ) (a := 0) (b := 1)).of_isClosed_subset hc ?_
  intro p hp
  refine ⟨fun i k => (hp i).1 k, fun i k => ?_⟩
  change p i k ≤ (1:ℝ)
  rw [← (hp i).2]
  exact single_le_sum (fun j _ => (hp i).1 j) (mem_univ k)

theorem inputSimplex_nonempty (n r : ℕ) : (inputSimplex n r).Nonempty := by
  refine ⟨fun _ k => if k=0 then 1 else 0, fun _ => ⟨fun k => ?_, by simp⟩⟩
  change 0 ≤ (if k = 0 then (1:ℝ) else 0)
  split <;> norm_num

/-- The maximum of Shannon entropy is attained on the product of simplexes. -/
theorem maximum_entropy_exists (n r : ℕ) :
    ∃ p ∈ inputSimplex n r, ∀ q ∈ inputSimplex n r, independentEntropy q ≤ independentEntropy p := by
  exact (inputSimplex_compact n r).exists_isMaxOn (inputSimplex_nonempty n r)
    (continuous_independentEntropy n r).continuousOn

end BoundedSumEntropy
