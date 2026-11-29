import BoundedSumEntropy.ShannonNormalizer
import BoundedSumEntropy.EndpointGeometry

/-! # Uniform initial bounds from the entropy budget -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

theorem gridVarianceLoss_nonneg {m r : ℕ} (hr : 0 < r) (p : Fin (m+1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    0 ≤ gridVarianceLoss (m+1) r (∏ i, p i) := by
  rw [gridVarianceLoss_decomposition hr p hp]
  apply add_nonneg (add_nonneg (sum_nonneg fun i _ => residueMoment_nonneg hr (hp i)) (sum_nonneg fun _ _ => sq_nonneg _))
  unfold massVariance
  exact sum_nonneg (fun j _ => mul_nonneg (rowMass_nonneg (fun _ _ => (IsLaw.prod (s := univ) (fun i _ => hp i)).nonneg _) j)
    (sq_nonneg _))

/-- The Gaussian entropy budget controls the full variance loss and the
distance from the uniform residue law. -/
theorem entropy_initial_bounds {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hH : Real.log (shannonZ (m+1) r) ≤ gridEntropy (m+1) r (∏ i, p i)) :
    let L := gridVarianceLoss (m+1) r (∏ i, p i)
    let δ := totalVariation (rowMass (gridRows (m+1) r (∏ i, p i))) (uniformMass r)
    0 ≤ L ∧ L ≤ 20488 ∧ ((m+1:ℕ):ℝ)*δ^2 ≤ 40976 := by
  dsimp only
  let : NeZero r := ⟨by omega⟩
  let n := ((m+1:ℕ):ℝ)
  let L := gridVarianceLoss (m+1) r (∏ i, p i)
  let w := rowMass (gridRows (m+1) r (∏ i, p i))
  let δ := totalVariation w (uniformMass r)
  let D := residueEntropyDeficit r w
  have hP : IsLaw ((m+1)*r) (∏ i, p i) := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hw : ∀ j, 0 ≤ w j := rowMass_nonneg (fun _ _ => hP.nonneg _)
  have hr' : 0 < r := by omega
  have hδ : δ^2 ≤ D := residue_totalVariation_sq_le r w hw (gridRows_sum hr' hP)
  have hD : 0 ≤ D := (sq_nonneg _).trans hδ
  have hL : 0 ≤ L := gridVarianceLoss_nonneg hr' p hp
  have hN : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ m+1 by omega)
  have h₁ : (1-1/(r:ℝ))/2 ≤ 1/2 := by linarith [show 0 ≤ 1/(r:ℝ) by positivity]
  have h₂ : 40975/n ≤ 40975 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hbudget : n*D+2*L ≤ (1-1/(r:ℝ))/2+40975/n := entropy_budget_of_candidate hm hr hP hH
  have hbudget' : n*D+2*L ≤ 40976 := by linarith
  have hnD : 0 ≤ n*D := mul_nonneg (by linarith) hD
  refine ⟨hL, by linarith, ?_⟩
  change n*δ^2 ≤ 40976
  exact (mul_le_mul_of_nonneg_left hδ (by linarith)).trans (by linarith)

/-- The endpoint comparison laws have total interior mass and squared endpoint
bias bounded on the scale of the alphabet, as used in the finite-grid reflection. -/
theorem endpoint_geometry_from_entropy {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hH : Real.log (shannonZ (m+1) r) ≤ gridEntropy (m+1) r (∏ i, p i)) :
    (∑ i, interiorMass r (p i))+(∑ i, (endpointBias r (p i)-1/2)^2) ≤ 200000*(r:ℝ) := by
  have hr' : 0 < r := by omega
  have hV := (entropy_initial_bounds hm hr p hp hH).2.1
  rw [gridVarianceLoss_decomposition hr' p hp] at hV
  have hV0 : 0 ≤ massVariance (rowMass (gridRows (m+1) r (∏ i, p i)))
      (rowMean (gridRows (m+1) r (∏ i, p i)) (gridTotal r)) := by
    unfold massVariance
    exact sum_nonneg (fun j _ => mul_nonneg (rowMass_nonneg (fun _ _ => (IsLaw.prod (s := univ) (fun i _ => hp i)).nonneg _) j)
      (sq_nonneg _))
  let A := ∑ i, residueMoment r (p i)
  let B := ∑ i, (scaledMean r (p i)-1/2)^2
  let t := ∑ i, interiorMass r (p i)
  have hA0 : 0 ≤ A := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
  have hB0 : 0 ≤ B := sum_nonneg (fun _ _ => sq_nonneg _)
  have hA : A ≤ 20488 := by dsimp [A, B] at *; linarith
  have hB : B ≤ 20488 := by dsimp [A, B] at *; linarith
  have ht : t ≤ 2*(r:ℝ)*A := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => interiorMass_le_residueMoment hr' (hp i))
  have ht' : t ≤ 40976*(r:ℝ) := ht.trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by ring))
  have ha : (∑ i, (endpointBias r (p i)-1/2)^2) ≤ 2*B+2*t := by
    unfold B t
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => endpointBias_squared_le hr' (hp i))
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  change t+_ ≤ 200000*(r:ℝ)
  linarith

end BoundedSumEntropy
