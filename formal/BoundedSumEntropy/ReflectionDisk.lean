import BoundedSumEntropy.InitialLocalization
import BoundedSumEntropy.NormalizedCharacteristic

/-! # The finite-grid reflection function and its uniform disk bound -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

def reflectionRadius (r : ℕ) : ℝ := 1 / (4 * (1 + (r : ℝ)))

/-- The normalized characteristic-function pair summed over the residue frequencies. -/
def reflectionFrequencySum {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) (z : ℂ) : ℂ :=
  ∑ k ∈ range r, characteristicPair r (∏ i, p i) ((2 * Real.pi * (k : ℝ) : ℝ) + z) /
    Complex.cos (z / 2) ^ (2 * Fintype.card ι)

def reflectionDifference {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) (z : ℂ) : ℂ :=
  reflectionFrequencySum r p z - reflectionFrequencySum r (fun i => reflectMean r (p i)) z

theorem reflectionFrequencySum_eq_factors {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) (z : ℂ) :
    reflectionFrequencySum r p z =
      ∑ k ∈ range r, ∏ i, normalizedResidueFactor r (p i) (2 * Real.pi * (k : ℝ)) z := by
  unfold reflectionFrequencySum
  apply sum_congr rfl
  intro k _
  simp only [normalizedResidueFactor, characteristicPair, prod_div_distrib, prod_mul_distrib,
    prod_const, card_univ, ← pow_mul, ← scaledChar_prod]

private theorem endpoint_geometry_reflectMean {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    interiorMass r (reflectMean r p) = interiorMass r p ∧ endpointBias r (reflectMean r p) = 1 / 2 := by
  have hzero : (reflectMean r p).coeff 0 = (p.coeff 0 + p.coeff r) / 2 := by
    simp only [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le (Nat.zero_le r), Nat.sub_zero]
    ring
  have hlast : (reflectMean r p).coeff r = (p.coeff 0 + p.coeff r) / 2 := by
    simp only [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    ring
  have hmass : endpointMass r (reflectMean r p) = endpointMass r p := by
    rw [endpointMass, hzero, hlast, endpointMass]
    ring
  refine ⟨?_, ?_⟩
  · linarith [endpointMass_add_interiorMass hr hp, endpointMass_add_interiorMass hr hp.reflectMean]
  · unfold endpointBias
    split
    · rfl
    · next hn => exact (div_eq_iff hn).2 (by rw [hlast, hmass, endpointMass]; ring)

theorem norm_reflectionFrequencySum_le_of_geometry {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) (p : ι → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) {K : ℝ} (hK : 0 ≤ K)
    (hgeometry : (∑ i, interiorMass r (p i)) + (∑ i, (endpointBias r (p i) - 1 / 2) ^ 2) ≤ K * r)
    {z : ℂ} (hz : ‖z‖ ≤ reflectionRadius r) :
    ‖reflectionFrequencySum r p z‖ ≤ Real.exp (10 * K) * r := by
  have hr' : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hdenom : 0 < 4 * (1 + (r : ℝ)) := by positivity
  have hscaled : ‖z‖ * (4 * (1 + (r : ℝ))) ≤ 1 := (le_div_iff₀ hdenom).mp hz
  have hzsmall : ‖z‖ ≤ 1 / 2 := by nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) hr']
  have hzr : ‖z‖ * (r : ℝ) ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  let g (i : ι) := interiorMass r (p i) + (endpointBias r (p i) - 1 / 2) ^ 2
  have hgsum : (∑ i, g i) ≤ K * r := by simpa only [g, sum_add_distrib] using hgeometry
  have hf (k : ℕ) (i : ι) :
      ‖normalizedResidueFactor r (p i) (2 * Real.pi * (k : ℝ)) z‖ ≤
        Real.exp ((40 * ‖z‖) * g i) := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1 - ‖z‖ by linarith)]
    have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (endpointBias r (p i) - 1 / 2) ^ 2 by positivity)
    have hb₀ : 0 ≤ (endpointBias r (p i) - 1 / 2) ^ 2 * ‖z‖ := by positivity
    refine (norm_normalizedResidueFactor_le hr (hp i) k hzsmall).trans ?_
    exact (show _ ≤ 1 + (40 * ‖z‖) * g i by dsimp [g]; nlinarith).trans
      (by simpa only [add_comm] using Real.add_one_le_exp ((40 * ‖z‖) * g i))
  have hprod (k : ℕ) :
      ‖∏ i, normalizedResidueFactor r (p i) (2 * Real.pi * (k : ℝ)) z‖ ≤ Real.exp (10 * K) := by
    rw [Complex.norm_prod]
    calc
      _ ≤ ∏ i, Real.exp ((40 * ‖z‖) * g i) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf k i)
      _ = Real.exp ((40 * ‖z‖) * (∑ i, g i)) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp (10 * K) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (40 * ‖z‖) * (K * r) := mul_le_mul_of_nonneg_left hgsum (by positivity)
          _ = (40 * K) * (‖z‖ * (r : ℝ)) := by ring
          _ ≤ (40 * K) * (1 / 4) := mul_le_mul_of_nonneg_left hzr (by positivity)
          _ = _ := by ring
  rw [reflectionFrequencySum_eq_factors]
  calc
    _ ≤ ∑ k ∈ range r, ‖∏ i, normalizedResidueFactor r (p i) (2 * Real.pi * (k : ℝ)) z‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range r, Real.exp (10 * K) := sum_le_sum fun k _ => hprod k
    _ = _ := by simp [mul_comm]

/-- The entropy budget controls both the original and symmetrized frequency sums on the paper's disk. -/
theorem norm_reflectionFrequencySum_pair_le {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i))
    {z : ℂ} (hz : ‖z‖ ≤ reflectionRadius r) :
    ‖reflectionFrequencySum r p z‖ ≤ Real.exp 2000000 * r ∧
    ‖reflectionFrequencySum r (fun i => reflectMean r (p i)) z‖ ≤ Real.exp 2000000 * r := by
  have hr' : 0 < r := by omega
  have h := endpoint_geometry_from_entropy hm hr p hp hH
  have hgeom (i) := endpoint_geometry_reflectMean hr' (hp i)
  have hreflected :
      (∑ i, interiorMass r (reflectMean r (p i))) +
        (∑ i, (endpointBias r (reflectMean r (p i)) - 1 / 2) ^ 2) ≤ 200000 * (r : ℝ) := by
    simp only [(hgeom _).1, (hgeom _).2, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero, add_zero]
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans h
  constructor
  · simpa only [show (10 : ℝ) * 200000 = 2000000 by norm_num] using
      norm_reflectionFrequencySum_le_of_geometry hr' p hp (by norm_num) h hz
  · simpa only [show (10 : ℝ) * 200000 = 2000000 by norm_num] using
      norm_reflectionFrequencySum_le_of_geometry hr' (fun i => reflectMean r (p i))
        (fun i => (hp i).reflectMean) (by norm_num) hreflected hz

theorem norm_reflectionDifference_le {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i))
    {z : ℂ} (hz : ‖z‖ ≤ reflectionRadius r) :
    ‖reflectionDifference r p z‖ ≤ (2 * Real.exp 2000000) * r := by
  obtain ⟨h, hreflect⟩ := norm_reflectionFrequencySum_pair_le hm hr p hp hH hz
  exact (norm_sub_le _ _).trans ((add_le_add h hreflect).trans_eq (by ring))

#print axioms norm_reflectionDifference_le

end BoundedSumEntropy
