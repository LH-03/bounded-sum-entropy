import BoundedSumEntropy.VarianceDecomposition

/-! # Interior masses and conditional endpoint biases -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

def interiorMass (r : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ range (r+1), if 0 < k ∧ k < r then p.coeff k else 0

def endpointMass (r : ℕ) (p : ℝ[X]) : ℝ := p.coeff 0+p.coeff r

def endpointBias (r : ℕ) (p : ℝ[X]) : ℝ :=
  if endpointMass r p=0 then 1/2 else p.coeff r/endpointMass r p

private theorem sum_endpoints_add_interior {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) :
    ∑ k ∈ range (r+1), f k = f 0+f r+∑ k ∈ range (r+1), if 0 < k ∧ k < r then f k else 0 := by
  have h (k : ℕ) (hk : k ∈ range (r+1)) : f k =
      (if k=0 then f k else 0)+(if k=r then f k else 0)+(if 0<k ∧ k<r then f k else 0) := by
    have hk' : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    rcases eq_or_ne k 0 with rfl | h0
    · simp [Nat.ne_of_lt hr]
    rcases eq_or_lt_of_le hk' with rfl | hlt
    · simp [h0]
    · simp [h0, hlt.ne, Nat.pos_of_ne_zero h0, hlt]
  calc
    _ = ∑ k ∈ range (r+1), ((if k=0 then f k else 0)+(if k=r then f k else 0)+(if 0<k ∧ k<r then f k else 0)) :=
      sum_congr rfl h
    _ = _ := by simp [sum_add_distrib]

theorem endpointMass_add_interiorMass {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    endpointMass r p + interiorMass r p = 1 := by
  rw [← hp.sum_coeff]
  exact (sum_endpoints_add_interior hr p.coeff).symm

theorem interiorMass_nonneg {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) : 0 ≤ interiorMass r p := by
  unfold interiorMass
  exact sum_nonneg (fun k _ => by split <;> simp [hp.nonneg k])

theorem interiorMass_le_one {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) : interiorMass r p ≤ 1 := by
  have h : 0 ≤ endpointMass r p := add_nonneg (hp.nonneg _) (hp.nonneg _)
  linarith [endpointMass_add_interiorMass hr hp]

theorem endpointBias_in_unit {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    0 ≤ endpointBias r p ∧ endpointBias r p ≤ 1 := by
  unfold endpointBias
  have h₀ := hp.nonneg 0
  have h₁ := hp.nonneg r
  have h : 0 ≤ endpointMass r p := add_nonneg h₀ h₁
  by_cases he : endpointMass r p=0
  · norm_num [he]
  · rw [ite_eq_right he]
    exact ⟨div_nonneg h₁ h, (div_le_one (lt_of_le_of_ne h (Ne.symm he))).mpr (le_add_of_nonneg_left h₀)⟩

theorem endpointBias_mul_mass {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    endpointBias r p*endpointMass r p = p.coeff r := by
  unfold endpointBias
  by_cases he : endpointMass r p=0
  · have h : p.coeff 0+p.coeff r=0 := he
    have hz : p.coeff r=0 := by linarith [hp.nonneg 0, hp.nonneg r]
    simp [he, hz]
  · rw [ite_eq_right he, div_mul_cancel₀ _ he]

theorem endpointBias_mean_distance {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    |endpointBias r p-scaledMean r p| ≤ interiorMass r p := by
  let a := endpointBias r p
  let t := interiorMass r p
  let I := ∑ k ∈ range (r+1), if 0 < k ∧ k < r then p.coeff k*((k:ℝ)/r) else 0
  have ha := endpointBias_in_unit hp
  change 0 ≤ a ∧ a ≤ 1 at ha
  have ht : 0 ≤ t := interiorMass_nonneg hp
  have hI : 0 ≤ I := by
    refine sum_nonneg (fun k _ => ?_)
    split
    · exact mul_nonneg (hp.nonneg k) (by positivity)
    · exact le_rfl
  have hI' : I ≤ t := by
    unfold I t interiorMass
    apply sum_le_sum
    intro k _
    split_ifs with hk
    · have h : (k:ℝ)/r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.2.le)
      exact mul_le_of_le_one_right (hp.nonneg k) h
    · exact le_rfl
  have hμ : scaledMean r p = p.coeff r+I := by
    rw [scaledMean, polynomialScore_range _ hp.degree_le]
    rw [sum_endpoints_add_interior hr (fun k => p.coeff k*((k:ℝ)/r))]
    rw [Nat.cast_zero, zero_div, mul_zero, zero_add, div_self (by positivity : (r:ℝ) ≠ 0), mul_one]
  have h : p.coeff r = (1-t)*a := by
    have he := endpointMass_add_interiorMass hr hp
    have he' : endpointMass r p=1-t := by change endpointMass r p + t = 1 at he; linarith
    rw [← endpointBias_mul_mass hp, he']
    exact mul_comm _ _
  change |a-scaledMean r p| ≤ t
  rw [hμ, h, show a-((1-t)*a+I)=a*t-I by ring]
  have hlow : 0 ≤ a*t := mul_nonneg ha.1 ht
  have hhigh : a*t ≤ t := mul_le_of_le_one_left ht ha.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem endpointBias_squared_le {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    (endpointBias r p-1/2)^2 ≤ 2*(scaledMean r p-1/2)^2+2*interiorMass r p := by
  let a := endpointBias r p
  let μ := scaledMean r p
  let t := interiorMass r p
  have h : |a-μ| ≤ t := endpointBias_mean_distance hr hp
  have hsq := pow_le_pow_left₀ (abs_nonneg (a-μ)) h 2
  rw [← abs_pow, abs_of_nonneg (sq_nonneg (a-μ))] at hsq
  have ht : t^2 ≤ t := by
    rw [pow_two]
    exact mul_le_of_le_one_right (interiorMass_nonneg hp) (interiorMass_le_one hr hp)
  change (a-1/2)^2 ≤ 2*(μ-1/2)^2+2*t
  nlinarith [sq_nonneg (a-2*μ+1/2)]

theorem interiorMass_le_residueMoment {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    interiorMass r p ≤ 2*(r:ℝ)*residueMoment r p := by
  rw [residueMoment_singleton hr hp, polynomialScore_range _ hp.degree_le, mul_sum]
  unfold interiorMass
  apply sum_le_sum
  intro k hk
  have hkr : (k:ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))
  have hr' : 0 < (r:ℝ) := by positivity
  let u := (k:ℝ)/r
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := (div_le_one hr').mpr hkr
  have hp₀ := hp.nonneg k
  change (if 0<k ∧ k<r then p.coeff k else 0) ≤ 2*(r:ℝ)*(p.coeff k*interiorMoment u)
  split_ifs with h
  · have hu : 1/(r:ℝ) ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast h.1) hr'.le
    have hu' : 1/(r:ℝ) ≤ 1-u := by
      rw [show 1-u = ((r:ℝ)-(k:ℝ))/r by dsimp [u]; field_simp]
      apply div_le_div_of_nonneg_right _ hr'.le
      have hk1 : (k:ℝ)+1 ≤ r := by exact_mod_cast h.2
      linarith
    have hb : 1/((2:ℝ)*r) ≤ interiorMoment u := by
      have he : (1/((2:ℝ)*r))=(1/2)*(1/(r:ℝ)) := by ring
      rw [he, interiorMoment]
      by_cases hhalf : u ≤ 1/2
      · simpa only [mul_comm] using mul_le_mul hu (show 1/2 ≤ 1-u by linarith) (by norm_num : 0 ≤ (1/2:ℝ)) hu₀
      · exact mul_le_mul (le_of_not_ge hhalf) hu' (by positivity) hu₀
    have hmul := (div_le_iff₀ (show 0 < 2*(r:ℝ) by positivity)).mp hb
    have hw := mul_le_mul_of_nonneg_left hmul hp₀
    convert hw using 1 <;> ring
  · exact mul_nonneg (by positivity) (mul_nonneg hp₀ (interiorMoment_nonneg hu₀ hu₁))

def endpointCoin (r : ℕ) (a : ℝ) : ℝ[X] := C (1-a) + monomial r a

theorem endpointCoin_coeff {r : ℕ} (hr : 0 < r) (a : ℝ) (k : ℕ) :
    (endpointCoin r a).coeff k = if k=0 then 1-a else if k=r then a else 0 := by
  rw [endpointCoin, coeff_add, coeff_C, coeff_monomial]
  by_cases h0 : k=0
  · subst k
    simp [hr.ne']
  · by_cases h : k=r
    · subst k
      simp [h0]
    · simp [h, Ne.symm h, h0]

theorem endpointCoin_isLaw {r : ℕ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : IsLaw r (endpointCoin r a) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_), fun k => ?_, ?_⟩
  · simp [endpointCoin_coeff hr, show k ≠ 0 by omega, show k ≠ r by omega]
  · rw [endpointCoin_coeff hr]
    split_ifs <;> linarith
  · simp [endpointCoin]

theorem endpointBias_matches_endpoints {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    p.coeff 0 = (1-interiorMass r p)*(1-endpointBias r p) ∧
      p.coeff r = (1-interiorMass r p)*endpointBias r p := by
  have h := endpointMass_add_interiorMass hr hp
  have hmass : endpointMass r p = 1-interiorMass r p := by linarith
  have he := endpointBias_mul_mass hp
  rw [hmass, mul_comm] at he
  refine ⟨?_, he.symm⟩
  change p.coeff 0+p.coeff r+interiorMass r p=1 at h
  linear_combination h - he.symm

theorem endpointCoin_l1 {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    ∑ k ∈ range (r+1), |p.coeff k-(endpointCoin r (endpointBias r p)).coeff k| = 2*interiorMass r p := by
  let a := endpointBias r p
  let t := interiorMass r p
  have ha := endpointBias_in_unit hp
  change 0 ≤ a ∧ a ≤ 1 at ha
  have ht : 0 ≤ t := interiorMass_nonneg hp
  rw [sum_endpoints_add_interior hr (fun k => |p.coeff k-(endpointCoin r a).coeff k|)]
  have h₀ : |p.coeff 0-(endpointCoin r a).coeff 0| = t*(1-a) := by
    rw [endpointCoin_coeff hr, ite_eq_left rfl, (endpointBias_matches_endpoints hr hp).1]
    change |(1-t)*(1-a)-(1-a)| = _
    rw [show (1-t)*(1-a)-(1-a)=-(t*(1-a)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr ha.2))]
  have h₁ : |p.coeff r-(endpointCoin r a).coeff r| = t*a := by
    rw [endpointCoin_coeff hr, ite_eq_right hr.ne', ite_eq_left rfl, (endpointBias_matches_endpoints hr hp).2]
    change |(1-t)*a-a| = _
    rw [show (1-t)*a-a=-(t*a) by ring, abs_neg, abs_of_nonneg (mul_nonneg ht ha.1)]
  have hI : (∑ k ∈ range (r+1), if 0<k ∧ k<r then |p.coeff k-(endpointCoin r a).coeff k| else 0)=t := by
    unfold t interiorMass
    apply sum_congr rfl
    intro k _
    split_ifs with hk
    · simp [endpointCoin_coeff hr, Nat.ne_of_gt hk.1, hk.2.ne, abs_of_nonneg (hp.nonneg k)]
    · rfl
  rw [h₀, h₁, hI]
  change t*(1-a)+t*a+t=2*t
  ring

end BoundedSumEntropy
