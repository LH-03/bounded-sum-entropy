import BoundedSumEntropy.SingleInputLocalization
import BoundedSumEntropy.UniformResidueBound

/-! # Lemma 4.2: improved `O(1/n)` and `O(r/n)` estimates from the uniform residue comparison -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

/-- Residue mass vector of a degree-`r` probability polynomial on `Fin r`. -/
def singleResidueMass (r : ℕ) (p : ℝ[X]) (j : Fin r) : ℝ :=
  if j.val = 0 then p.coeff 0 + p.coeff r else p.coeff j.val

theorem singleResidueMass_nonneg {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) (j : Fin r) :
    0 ≤ singleResidueMass r p j := by
  unfold singleResidueMass
  split_ifs
  · exact add_nonneg (hp.nonneg 0) (hp.nonneg r)
  · exact hp.nonneg j.val

theorem singleResidueMass_sum {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    ∑ j : Fin r, singleResidueMass r p j = 1 := by
  rw [← hp.sum_coeff, sum_range_succ]
  have h0 : ∑ j : Fin r, singleResidueMass r p j =
      (∑ j : Fin r, p.coeff j.val) + p.coeff r := by
    have hsplit (j : Fin r) : singleResidueMass r p j =
        p.coeff j.val + if j.val = 0 then p.coeff r else 0 := by
      unfold singleResidueMass; split_ifs with h0
      · rw [h0]
      · ring
    simp_rw [hsplit, sum_add_distrib]
    congr 1
    rw [sum_eq_single ⟨0, hr⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h)
    · intro hm; exact (hm (mem_univ _)).elim
  rw [h0, Fin.sum_univ_eq_sum_range (fun k => p.coeff k)]

/-- Bernoulli inequality for a product of `(1 - t_i)` with `0 ≤ t_i ≤ 1`. -/
private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  have h : 1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) ∧ 0 ≤ ∏ i ∈ s, (1 - t i) ∧ ∏ i ∈ s, (1 - t i) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi]
      have hti0 : 0 ≤ t i := ht0 i (mem_insert_self _ _)
      have hti1 : t i ≤ 1 := ht1 i (mem_insert_self _ _)
      have hs := ih (fun j hj => ht0 j (mem_insert_of_mem hj)) (fun j hj => ht1 j (mem_insert_of_mem hj))
      have hsum_nn : 0 ≤ ∑ j ∈ s, t j := sum_nonneg fun j hj => ht0 j (mem_insert_of_mem hj)
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  exact h.1

private theorem prod_eq_distinguished_mul {m : ℕ} (p : Fin (m + 1) → ℝ[X]) (iStar : Fin (m + 1)) :
    (∏ i : Fin (m + 1), p i) = p iStar * ∏ k : Fin m, p (iStar.succAbove k) :=
  Fin.prod_univ_succAbove p iStar

private theorem sum_erase_eq_succAbove {m : ℕ} (f : Fin (m + 1) → ℝ) (iStar : Fin (m + 1)) :
    (∑ i ∈ univ.erase iStar, f i) = ∑ k : Fin m, f (iStar.succAbove k) := by
  have h1 := Fin.sum_univ_succAbove f iStar
  have h2 := add_sum_erase univ f (mem_univ iStar)
  linarith

/-- Perturbation bound `|L - L'| ≤ 170 ε` when replacing the distinguished residue law `ρ` by uniform `u`. -/
theorem varianceLoss_uniform_perturbation_le {m r : ℕ} (hr : 0 < r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (q : Fin m → ℝ[X]) (hq : ∀ i, IsLaw r (q i))
    (hτ : (∑ i : Fin m, interiorMass r (q i)) ≤ 1 / 4)
    (_hρ_lo : ∀ j : Fin r, 1 / (2 * (r : ℝ)) ≤ singleResidueMass r pStar j)
    (hρ_hi : ∀ j : Fin r, singleResidueMass r pStar j ≤ 2 / (r : ℝ))
    (hw_lo : ∀ j : Fin r, 1 / (2 * (r : ℝ)) ≤ rowMass (gridRows (m + 1) r (pStar * ∏ i, q i)) j) :
    let a := endpointBias r pStar
    let ε := totalVariation (singleResidueMass r pStar) (uniformMass r)
    |gridVarianceLoss (m + 1) r (pStar * ∏ i, q i) -
        gridVarianceLoss (m + 1) r (uniformResidueLaw r a * ∏ i, q i)| ≤ 170 * ε := by
  classical
  dsimp only
  let a := endpointBias r pStar
  have ha := endpointBias_in_unit hpStar
  let uLaw := uniformResidueLaw r a
  have huLaw : IsLaw r uLaw := uniformResidueLaw_isLaw hr ha.1 ha.2
  let Qord : ℝ[X] := ∏ i, q i
  have hQord : IsLaw (m * r) Qord := by
    simpa [Qord] using IsLaw.prod (s := (univ : Finset (Fin m))) (fun i _ => hq i)
  let P : ℝ[X] := pStar * Qord
  let P' : ℝ[X] := uLaw * Qord
  have hP : IsLaw ((m + 1) * r) P := by simpa [P, add_mul, one_mul, add_comm] using hpStar.mul hQord
  have hP' : IsLaw ((m + 1) * r) P' := by simpa [P', add_mul, one_mul, add_comm] using huLaw.mul hQord
  let ρ := singleResidueMass r pStar
  let ε := totalVariation ρ (uniformMass r)
  have hε0 : 0 ≤ ε := totalVariation_nonneg _ _
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsum_abs_ρ : (∑ j : Fin r, |ρ j - 1 / (r : ℝ)|) = 2 * ε := by
    unfold ε totalVariation uniformMass; ring
  -- Part 1: Unconditional variance difference ≤ 6 ε
  have hl1_star : (∑ k ∈ range (r + 1), |pStar.coeff k - uLaw.coeff k|) = 2 * ε := by
    have hsplit : (∑ k ∈ range (r + 1), |pStar.coeff k - uLaw.coeff k|) =
        |pStar.coeff 0 - uLaw.coeff 0| + |pStar.coeff r - uLaw.coeff r| +
          ∑ k ∈ range (r + 1), if 0 < k ∧ k < r then |pStar.coeff k - uLaw.coeff k| else 0 := by
      have hpt (k : ℕ) (hk : k ∈ range (r + 1)) :
          |pStar.coeff k - uLaw.coeff k| =
            (if k = 0 then |pStar.coeff k - uLaw.coeff k| else 0) +
            (if k = r then |pStar.coeff k - uLaw.coeff k| else 0) +
            (if 0 < k ∧ k < r then |pStar.coeff k - uLaw.coeff k| else 0) := by
        have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
        split_ifs <;> first | omega | ring
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
      congr 1; congr 1
      · rw [sum_eq_single 0]
        · simp
        · intro k _ hk; rw [ite_eq_right hk]
        · intro hm; exact (hm (mem_range.mpr (Nat.succ_pos r))).elim
      · rw [sum_eq_single r]
        · simp
        · intro k _ hk; rw [ite_eq_right hk]
        · intro hm; exact (hm (mem_range.mpr (Nat.lt_succ_self r))).elim
    rw [hsplit]
    have h0_eq : |pStar.coeff 0 - uLaw.coeff 0| = (1 - a) * |ρ ⟨0, hr⟩ - 1 / (r : ℝ)| := by
      have hm := endpointBias_matches_endpoints hr hpStar
      have hρ0 : ρ ⟨0, hr⟩ = 1 - interiorMass r pStar := by
        unfold ρ singleResidueMass
        simp only [ite_true]
        linarith [endpointMass_add_interiorMass hr hpStar]
      rw [hm.1, ← hρ0, uniformResidueLaw_coeff hr, ite_eq_left rfl]
      change |ρ ⟨0, hr⟩ * (1 - a) - (1 - a) / (r : ℝ)| = _
      rw [show ρ ⟨0, hr⟩ * (1 - a) - (1 - a) / (r : ℝ) = (1 - a) * (ρ ⟨0, hr⟩ - 1 / (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    have hr_eq : |pStar.coeff r - uLaw.coeff r| = a * |ρ ⟨0, hr⟩ - 1 / (r : ℝ)| := by
      have hm := endpointBias_matches_endpoints hr hpStar
      have hρ0 : ρ ⟨0, hr⟩ = 1 - interiorMass r pStar := by
        unfold ρ singleResidueMass
        simp only [ite_true]
        linarith [endpointMass_add_interiorMass hr hpStar]
      rw [hm.2, ← hρ0, uniformResidueLaw_coeff hr, ite_eq_right hr.ne', ite_eq_left rfl]
      change |ρ ⟨0, hr⟩ * a - a / (r : ℝ)| = _
      rw [show ρ ⟨0, hr⟩ * a - a / (r : ℝ) = a * (ρ ⟨0, hr⟩ - 1 / (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg ha.1]
    have hint_eq :
        (∑ k ∈ range (r + 1), if 0 < k ∧ k < r then |pStar.coeff k - uLaw.coeff k| else 0) =
          ∑ j : Fin r, if j.val = 0 then 0 else |ρ j - 1 / (r : ℝ)| := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if 0 < k ∧ k < r then |pStar.coeff k - uLaw.coeff k| else 0),
        Fin.sum_univ_castSucc]
      have hlast : (if 0 < (Fin.last r).val ∧ (Fin.last r).val < r then |pStar.coeff (Fin.last r).val - uLaw.coeff (Fin.last r).val| else 0) = 0 := by
        simp
      rw [hlast, add_zero]
      apply sum_congr rfl; intro j _
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hlt : j.val < r := j.isLt
        simp only [Fin.val_castSucc, hpos, hlt, and_self, ite_true, hj0, ite_false]
        rw [uniformResidueLaw_coeff hr, ite_eq_right hj0, ite_eq_right hlt.ne, ite_eq_left hlt]
        unfold ρ singleResidueMass
        rw [ite_eq_right hj0]
    rw [h0_eq, hr_eq, hint_eq, ← hsum_abs_ρ]
    have hsplit_j : (∑ j : Fin r, |ρ j - 1 / (r : ℝ)|) =
        |ρ ⟨0, hr⟩ - 1 / (r : ℝ)| + ∑ j : Fin r, if j.val = 0 then 0 else |ρ j - 1 / (r : ℝ)| := by
      have h1 (j : Fin r) : |ρ j - 1 / (r : ℝ)| =
          (if j.val = 0 then |ρ j - 1 / (r : ℝ)| else 0) +
          (if j.val = 0 then 0 else |ρ j - 1 / (r : ℝ)|) := by split_ifs <;> ring
      rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib]
      congr 1
      rw [sum_eq_single ⟨0, hr⟩]
      · simp
      · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h)
      · intro hm; exact (hm (mem_univ _)).elim
    rw [hsplit_j]; ring
  have hvar_star_diff : |scaledVariance r pStar - scaledVariance r uLaw| ≤ 6 * ε := by
    have hmean_diff : |scaledMean r pStar - scaledMean r uLaw| ≤ 2 * ε := by
      rw [scaledMean, scaledMean, polynomialScore_range _ hpStar.degree_le,
        polynomialScore_range _ huLaw.degree_le, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← hl1_star]
      apply sum_le_sum; intro k hk
      rw [← sub_mul, abs_mul]
      have hkr : (k : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
      rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / r)]
      exact mul_le_of_le_one_right (abs_nonneg _) hkr
    have hsq_diff : |polynomialScore (fun k => ((k : ℝ) / r) ^ 2) pStar -
        polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw| ≤ 2 * ε := by
      rw [polynomialScore_range _ hpStar.degree_le, polynomialScore_range _ huLaw.degree_le,
        ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← hl1_star]
      apply sum_le_sum; intro k hk
      rw [← sub_mul, abs_mul]
      have hkr : ((k : ℝ) / r) ^ 2 ≤ 1 := by
        have h1 : (k : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
        nlinarith [show 0 ≤ (k : ℝ) / r by positivity]
      rw [abs_of_nonneg (sq_nonneg ((k : ℝ) / r))]
      exact mul_le_of_le_one_right (abs_nonneg _) hkr
    have hvar_id (p : ℝ[X]) (hp : IsLaw r p) :
        scaledVariance r p = polynomialScore (fun k => ((k : ℝ) / r) ^ 2) p - (scaledMean r p) ^ 2 := by
      unfold scaledVariance
      rw [polynomialScore_range _ hp.degree_le, polynomialScore_range _ hp.degree_le]
      have hexp (k : ℕ) : p.coeff k * ((k : ℝ) / r - scaledMean r p) ^ 2 =
          p.coeff k * ((k : ℝ) / r) ^ 2 - 2 * scaledMean r p * (p.coeff k * ((k : ℝ) / r)) +
            p.coeff k * (scaledMean r p) ^ 2 := by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp.sum_coeff, one_mul]
      have hm : (∑ k ∈ range (r + 1), p.coeff k * ((k : ℝ) / r)) = scaledMean r p :=
        (polynomialScore_range _ hp.degree_le).symm
      rw [hm]; ring
    have hmean_unit (p : ℝ[X]) (hp : IsLaw r p) : 0 ≤ scaledMean r p ∧ scaledMean r p ≤ 1 := by
      rw [scaledMean, polynomialScore_range _ hp.degree_le]
      refine ⟨sum_nonneg fun k _ => mul_nonneg (hp.nonneg k) (by positivity), ?_⟩
      calc
        _ ≤ ∑ k ∈ range (r + 1), p.coeff k := sum_le_sum fun k hk =>
            mul_le_of_le_one_right (hp.nonneg k)
              ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)))
        _ = 1 := hp.sum_coeff
    rw [hvar_id pStar hpStar, hvar_id uLaw huLaw]
    have h1 := hmean_unit pStar hpStar
    have h2 := hmean_unit uLaw huLaw
    have hsq_m : |(scaledMean r pStar) ^ 2 - (scaledMean r uLaw) ^ 2| ≤ 4 * ε := by
      rw [show (scaledMean r pStar) ^ 2 - (scaledMean r uLaw) ^ 2 =
        (scaledMean r pStar + scaledMean r uLaw) * (scaledMean r pStar - scaledMean r uLaw) by ring, abs_mul]
      have hsum_le : |scaledMean r pStar + scaledMean r uLaw| ≤ 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      calc
        _ ≤ 2 * |scaledMean r pStar - scaledMean r uLaw| := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
        _ ≤ 2 * (2 * ε) := by linarith
        _ = 4 * ε := by ring
    have htri := abs_sub_le (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) pStar - (scaledMean r pStar) ^ 2)
      (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw - (scaledMean r pStar) ^ 2)
      (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw - (scaledMean r uLaw) ^ 2)
    have hrw1 : (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) pStar - (scaledMean r pStar) ^ 2) -
        (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw - (scaledMean r pStar) ^ 2) =
        polynomialScore (fun k => ((k : ℝ) / r) ^ 2) pStar - polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw := by ring
    have hrw2 : (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw - (scaledMean r pStar) ^ 2) -
        (polynomialScore (fun k => ((k : ℝ) / r) ^ 2) uLaw - (scaledMean r uLaw) ^ 2) =
        -((scaledMean r pStar) ^ 2 - (scaledMean r uLaw) ^ 2) := by ring
    rw [hrw1, hrw2, abs_neg] at htri
    linarith
  -- Part 2: Conditional-mean variance difference |V - V'| ≤ 164 ε
  let A0 : ℝ := a + ∑ i : Fin m, endpointBias r (q i)
  let W (x : Fin m → Fin (r + 1)) : ℝ := ∏ i, (q i).coeff (x i).val
  have hW_nn (x : Fin m → Fin (r + 1)) : 0 ≤ W x := prod_nonneg fun i _ => (hq i).nonneg _
  have hW_sum : ∑ x : Fin m → Fin (r + 1), W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun i (u : Fin (r + 1)) => (q i).coeff u.val)]
    apply prod_eq_one; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k)]
    exact (hq i).sum_coeff
  let Zord (i : Fin m) (x : Fin m → Fin (r + 1)) : ℝ :=
    if 0 < (x i).val ∧ (x i).val < r then ((x i).val : ℝ) / r - endpointBias r (q i) else 0
  let Mord (x : Fin m → Fin (r + 1)) : ℝ :=
    ∑ i : Fin m, if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0
  have hZord_le (x : Fin m → Fin (r + 1)) : |∑ i : Fin m, Zord i x| ≤ Mord x := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    dsimp [Zord]
    split_ifs
    · have ha_i := endpointBias_in_unit (hq i)
      have hx0 : 0 ≤ ((x i).val : ℝ) / r := by positivity
      have hx1 : ((x i).val : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (x i).isLt)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp
  have hEMord : (∑ x : Fin m → Fin (r + 1), W x * Mord x) = ∑ i : Fin m, interiorMass r (q i) := by
    simp_rw [Mord, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    -- Marginal expectation of indicator at coordinate i
    let f (l : Fin m) (u : Fin (r + 1)) : ℝ :=
      if l = i then (q l).coeff u.val * (if 0 < u.val ∧ u.val < r then (1 : ℝ) else 0) else (q l).coeff u.val
    have hrew (x : Fin m → Fin (r + 1)) :
        W x * (if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0) = ∏ l : Fin m, f l (x l) := by
      unfold W f
      rw [← mul_prod_erase univ (fun l => (q l).coeff (x l).val) (mem_univ i),
        ← mul_prod_erase univ (fun l => if l = i then (q l).coeff (x l).val *
          (if 0 < (x l).val ∧ (x l).val < r then (1 : ℝ) else 0) else (q l).coeff (x l).val) (mem_univ i)]
      simp only [ite_true]
      have hrest : (∏ l ∈ univ.erase i, if l = i then (q l).coeff (x l).val *
          (if 0 < (x l).val ∧ (x l).val < r then (1 : ℝ) else 0) else (q l).coeff (x l).val) =
          ∏ l ∈ univ.erase i, (q l).coeff (x l).val :=
        prod_congr rfl fun l hl => by rw [ite_eq_right (mem_erase.mp hl).1]
      rw [hrest]; ring
    simp_rw [hrew, ← Fintype.prod_sum f]
    rw [← mul_prod_erase univ (fun l => ∑ u : Fin (r + 1), f l u) (mem_univ i)]
    have hrest : (∏ l ∈ univ.erase i, ∑ u : Fin (r + 1), f l u) = 1 := by
      apply prod_eq_one; intro l hl
      simp only [f, ite_eq_right (mem_erase.mp hl).1]
      rw [Fin.sum_univ_eq_sum_range (fun k => (q l).coeff k)]
      exact (hq l).sum_coeff
    rw [hrest, mul_one]
    unfold f interiorMass
    simp only [ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k * if 0 < k ∧ k < r then (1 : ℝ) else 0)]
    apply sum_congr rfl; intro k _; split_ifs <;> ring
  -- General formula for `w_j` and `z_j` for any distinguished law `p0` with `endpointBias r p0 = a`
  have hwz_formula (p0 : ℝ[X]) (hp0 : IsLaw r p0) (ha0 : endpointBias r p0 = a) (j : Fin r) :
      let P0 := p0 * Qord
      let R0 := gridRows (m + 1) r P0
      rowMass R0 j = ∑ x : Fin m → Fin (r + 1),
          W x * singleResidueMass r p0 ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ ∧
      rowMass R0 j * (rowMean R0 (gridTotal r) j - A0) =
        ∑ x : Fin m → Fin (r + 1),
          W x * singleResidueMass r p0 ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ *
            ((if (r + j.val - (∑ i, (x i).val) % r) % r = 0 then (0 : ℝ)
              else (((r + j.val - (∑ i, (x i).val) % r) % r : ℕ) : ℝ) / r - a) +
              ∑ i : Fin m, Zord i x) := by
    dsimp only
    let P0 := p0 * Qord
    have hP0 : IsLaw ((m + 1) * r) P0 := by simpa [P0, add_mul, one_mul, add_comm] using hp0.mul hQord
    let p_all : Fin (m + 1) → ℝ[X] := Fin.cons p0 q
    have hp_all : ∀ i, IsLaw r (p_all i) := Fin.cases hp0 hq
    have hprod_eq : (∏ i : Fin (m + 1), p_all i) = P0 := by
      rw [Fin.prod_univ_succ]; rfl
    -- Rewrite row sums via `Fin (m+1) → Fin (r+1)` then factor out coordinate 0
    have hrow_f (f : ℕ → ℝ) :
        (∑ k : Fin (m + 2), gridRows (m + 1) r P0 j k * f (k.val * r + j.val)) =
          ∑ x : Fin m → Fin (r + 1), W x *
            ∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then
              p0.coeff u.val * f (u.val + ∑ i, (x i).val) else 0 := by
      have h1 : (∑ k : Fin (m + 2), gridRows (m + 1) r P0 j k * f (k.val * r + j.val)) =
          ∑ y : Fin (m + 1) → Fin (r + 1),
            if (∑ i, (y i).val) % r = j.val then (∏ i, (p_all i).coeff (y i).val) * f (∑ i, (y i).val) else 0 := by
        have hcoeff (k : Fin (m + 2)) :
            gridRows (m + 1) r P0 j k * f (k.val * r + j.val) =
              ∑ y : Fin (m + 1) → Fin (r + 1),
                if (∑ i, (y i).val) = k.val * r + j.val then
                  (∏ i, (p_all i).coeff (y i).val) * f (∑ i, (y i).val) else 0 := by
          unfold gridRows
          rw [← hprod_eq]
          have hc := independentSumMass_eq_coeff (fun i (u : Fin (r + 1)) => (p_all i).coeff u.val) (k.val * r + j.val)
          simp_rw [massPoly_of_law (hp_all _)] at hc
          rw [hc, independentSumMass, sum_mul]
          apply sum_congr rfl; intro y _; split_ifs with h <;> simp [h]
        simp_rw [hcoeff]
        rw [sum_comm]
        apply sum_congr rfl; intro y _
        let s := ∑ i, (y i).val
        have hs_le : s ≤ (m + 1) * r := by
          calc s = ∑ i : Fin (m + 1), (y i).val := rfl
               _ ≤ ∑ _i : Fin (m + 1), r := sum_le_sum fun i _ => Nat.le_of_lt_succ (y i).isLt
               _ = (m + 1) * r := by simp
        by_cases hmod : s % r = j.val
        · rw [ite_eq_left hmod]
          have hq_lt : s / r < m + 2 := by
            have : s / r ≤ m + 1 := Nat.div_le_of_le_mul (by simpa [mul_comm] using hs_le)
            omega
          rw [sum_eq_single ⟨s / r, hq_lt⟩]
          · have hdiv : s = (s / r) * r + j.val := by rw [← hmod, mul_comm]; exact (Nat.div_add_mod s r).symm
            rw [ite_eq_left hdiv]
          · intro k _ hk
            rw [ite_eq_right]
            intro heq; apply hk; apply Fin.ext
            change s = k.val * r + j.val at heq
            have : s / r = k.val := by rw [heq, mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
            exact this.symm
          · intro hm; exact (hm (mem_univ _)).elim
        · rw [ite_eq_right hmod]
          apply sum_eq_zero; intro k _
          rw [ite_eq_right]
          intro heq; change s = k.val * r + j.val at heq
          apply hmod; rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      rw [h1]
      let e : (Fin (m + 1) → Fin (r + 1)) ≃ (Fin (r + 1) × (Fin m → Fin (r + 1))) :=
        (Fin.consEquiv (fun _ => Fin (r + 1))).symm
      rw [Fintype.sum_equiv e _ (fun z =>
          if (z.1.val + ∑ i, (z.2 i).val) % r = j.val then
            (p0.coeff z.1.val * W z.2) * f (z.1.val + ∑ i, (z.2 i).val) else 0)]
      · rw [Fintype.sum_prod_type, sum_comm]
        apply sum_congr rfl; intro x _
        rw [mul_sum]
        apply sum_congr rfl; intro u _
        split_ifs <;> ring
      · intro y
        have hsum_y : (∑ i : Fin (m + 1), (y i).val) = (y 0).val + ∑ i : Fin m, (y i.succ).val :=
          Fin.sum_univ_succ _
        have hprod_y : (∏ i : Fin (m + 1), (p_all i).coeff (y i).val) = p0.coeff (y 0).val * W (fun i => y i.succ) := by
          rw [Fin.prod_univ_succ]; rfl
        dsimp [e]
        rw [hsum_y, hprod_y]
        rfl
    -- Residue matching for `u : Fin (r + 1)`
    have hmod_iff (s : ℕ) (u : Fin (r + 1)) :
        (u.val + s) % r = j.val ↔
          (if (r + j.val - s % r) % r = 0 then u.val = 0 ∨ u.val = r
           else u.val = (r + j.val - s % r) % r) := by
      have hs : s % r < r := Nat.mod_lt s hr
      have hj : j.val < r := j.isLt
      have hu : u.val ≤ r := Nat.le_of_lt_succ u.isLt
      have hmod_eq : (u.val + s) % r = (u.val + s % r) % r := by
        simp [Nat.add_mod]
      rw [hmod_eq]
      set y := (r + j.val - s % r) % r
      have hy_lt : y < r := Nat.mod_lt _ hr
      have hy_mod : (y + s % r) % r = j.val := by
        dsimp [y]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r + j.val - s % r + s % r = r + j.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      by_cases hy0 : y = 0
      · rw [ite_eq_left hy0]
        have hsj : s % r = j.val := by
          rw [hy0, zero_add, Nat.mod_eq_of_lt hs] at hy_mod; exact hy_mod
        constructor
        · intro h
          rw [hsj] at h
          rcases eq_or_lt_of_le hu with h1 | h1
          · exact Or.inr h1
          · left
            by_cases hlt : u.val + j.val < r
            · rw [Nat.mod_eq_of_lt hlt] at h; omega
            · have : u.val + j.val = r + (u.val + j.val - r) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
              omega
        · rintro (h0 | hr1)
          · rw [h0, zero_add, hsj, Nat.mod_eq_of_lt hj]
          · rw [hr1, Nat.add_mod_left, hsj, Nat.mod_eq_of_lt hj]
      · rw [ite_eq_right hy0]
        constructor
        · intro h
          have hu_lt : u.val < r := by
            by_contra hge
            have hur : u.val = r := by omega
            rw [hur, Nat.add_mod_left, Nat.mod_eq_of_lt hs] at h
            apply hy0; dsimp [y]; rw [h]; simp
          by_cases h1 : u.val + s % r < r
          · rw [Nat.mod_eq_of_lt h1] at h
            have : r + j.val - s % r = r + u.val := by omega
            dsimp [y]; rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
          · have h2 : u.val + s % r = r + (u.val + s % r - r) := by omega
            rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
            have : r + j.val - s % r = u.val := by omega
            dsimp [y]; rw [this, Nat.mod_eq_of_lt hu_lt]
        · intro hu_eq; rw [hu_eq, hy_mod]
    constructor
    · -- First conjunct: `rowMass`
      have h := hrow_f (fun _ => 1)
      simp only [mul_one] at h
      unfold rowMass
      rw [h]
      apply sum_congr rfl; intro x _
      congr 1
      let y : Fin r := ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩
      unfold singleResidueMass
      by_cases hy0 : y.val = 0
      · rw [ite_eq_left hy0]
        have hsum_u : (∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then p0.coeff u.val else 0) =
            ∑ u : Fin (r + 1), if u.val = 0 ∨ u.val = r then p0.coeff u.val else 0 :=
          sum_congr rfl fun u _ => by
            have hy0' : (r + j.val - (∑ i, (x i).val) % r) % r = 0 := hy0
            simp only [hmod_iff, hy0', ite_true]
        rw [hsum_u]
        have hpt (u : Fin (r + 1)) :
            (if u.val = 0 ∨ u.val = r then p0.coeff u.val else 0) =
              (if u.val = 0 then p0.coeff u.val else 0) + (if u.val = r then p0.coeff u.val else 0) := by
          split_ifs <;> first | omega | ring
        rw [sum_congr rfl fun u _ => hpt u, sum_add_distrib]
        congr 1
        · rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
          · simp
          · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
          · intro hm; exact (hm (mem_univ _)).elim
        · rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
          · simp
          · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
          · intro hm; exact (hm (mem_univ _)).elim
      · rw [ite_eq_right hy0]
        have hsum_u : (∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then p0.coeff u.val else 0) =
            ∑ u : Fin (r + 1), if u.val = y.val then p0.coeff u.val else 0 :=
          sum_congr rfl fun u _ => by
            have hy0' : (r + j.val - (∑ i, (x i).val) % r) % r ≠ 0 := hy0
            simp only [hmod_iff, hy0', ite_false]; rfl
        rw [hsum_u, sum_eq_single ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩]
        · simp [y]
        · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
        · intro hm; exact (hm (mem_univ _)).elim
    · -- Second conjunct: `rowMass * (rowMean - A0)`
      have hlhs : rowMass (gridRows (m + 1) r P0) j * (rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0) =
          ∑ k : Fin (m + 2), gridRows (m + 1) r P0 j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) := by
        rw [mul_sub]
        have h1 : rowMass (gridRows (m + 1) r P0) j * rowMean (gridRows (m + 1) r P0) (gridTotal r) j =
            ∑ k : Fin (m + 2), gridRows (m + 1) r P0 j k * (((k.val * r + j.val : ℕ) : ℝ) / r) := by
          unfold rowMean massMean
          rw [mul_sum]
          apply sum_congr rfl; intro k _
          rw [← mul_assoc, row_mass_mul_conditional (p := gridRows (m + 1) r P0) (fun _ _ => hP0.nonneg _) j k]
          congr 1; unfold gridTotal; push_cast; field_simp [hr0]
        have h2 : rowMass (gridRows (m + 1) r P0) j * A0 =
            ∑ k : Fin (m + 2), gridRows (m + 1) r P0 j k * A0 := by
          unfold rowMass; rw [sum_mul]
        rw [h1, h2, ← sum_sub_distrib]
        apply sum_congr rfl; intro k _; ring
      rw [hlhs, hrow_f (fun s => (s : ℝ) / r - A0)]
      -- Split `((u + ∑ x_i)/r - A0)` into `(u/r - a) + ∑ (x_i/r - a_i)`
      have hsplit_s (u : Fin (r + 1)) (x : Fin m → Fin (r + 1)) :
          (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) =
            ((u.val : ℝ) / r - a) + ∑ i : Fin m, (((x i).val : ℝ) / r - endpointBias r (q i)) := by
        dsimp [A0]; push_cast; rw [add_div, sum_div, sum_sub_distrib]; ring
      -- Endpoint cancellation for `u ∈ {0, r}` gives `(if y=0 then 0 else y/r - a)`
      have hcancel_u (x : Fin m → Fin (r + 1)) :
          (∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then
              p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
          singleResidueMass r p0 ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ *
            ((if (r + j.val - (∑ i, (x i).val) % r) % r = 0 then (0 : ℝ)
              else (((r + j.val - (∑ i, (x i).val) % r) % r : ℕ) : ℝ) / r - a) +
              ∑ i : Fin m, (((x i).val : ℝ) / r - endpointBias r (q i))) := by
        let y : Fin r := ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩
        unfold singleResidueMass
        by_cases hy0 : y.val = 0
        · rw [ite_eq_left hy0, ite_eq_left hy0, zero_add]
          have hsum_u : (∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then
              p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
              ∑ u : Fin (r + 1), if u.val = 0 ∨ u.val = r then
                p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0 :=
            sum_congr rfl fun u _ => by
              have hy0' : (r + j.val - (∑ i, (x i).val) % r) % r = 0 := hy0
              simp only [hmod_iff, hy0', ite_true]
          rw [hsum_u]
          have hpt (u : Fin (r + 1)) :
              (if u.val = 0 ∨ u.val = r then
                p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
              (if u.val = 0 then p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) +
              (if u.val = r then p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) := by
            split_ifs <;> first | omega | ring
          rw [sum_congr rfl fun u _ => hpt u, sum_add_distrib]
          have hs0 : (∑ u : Fin (r + 1), if u.val = 0 then
              p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
              p0.coeff 0 * (((0 : ℝ) / r - a) + ∑ i : Fin m, (((x i).val : ℝ) / r - endpointBias r (q i))) := by
            rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
            · simp only [ite_true]; rw [hsplit_s ⟨0, Nat.succ_pos r⟩ x]; simp
            · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
            · intro hm; exact (hm (mem_univ _)).elim
          have hsr : (∑ u : Fin (r + 1), if u.val = r then
              p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
              p0.coeff r * (((r : ℝ) / r - a) + ∑ i : Fin m, (((x i).val : ℝ) / r - endpointBias r (q i))) := by
            rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
            · simp only [ite_true]; exact congrArg (p0.coeff r * ·) (hsplit_s ⟨r, Nat.lt_succ_self r⟩ x)
            · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
            · intro hm; exact (hm (mem_univ _)).elim
          rw [hs0, hsr]
          have hzero : p0.coeff 0 * ((0 : ℝ) / r - a) + p0.coeff r * ((r : ℝ) / r - a) = 0 := by
            rw [← ha0]; have hm := endpointBias_matches_endpoints hr hp0
            rw [hm.1, hm.2, zero_div, div_self hr0]; ring
          linear_combination hzero
        · rw [ite_eq_right hy0, ite_eq_right hy0]
          have hsum_u : (∑ u : Fin (r + 1), if (u.val + ∑ i, (x i).val) % r = j.val then
              p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0) =
              ∑ u : Fin (r + 1), if u.val = y.val then
                p0.coeff u.val * (((u.val + ∑ i, (x i).val : ℕ) : ℝ) / r - A0) else 0 :=
            sum_congr rfl fun u _ => by
              have hy0' : (r + j.val - (∑ i, (x i).val) % r) % r ≠ 0 := hy0
              simp only [hmod_iff, hy0', ite_false]; rfl
          rw [hsum_u, sum_eq_single ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩]
          · simp only [ite_true]
            exact congrArg (p0.coeff y.val * ·) (hsplit_s ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ x)
          · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
          · intro hm; exact (hm (mem_univ _)).elim
      simp_rw [hcancel_u, ← mul_assoc, mul_add, sum_add_distrib]
      congr 1
      -- Now cancel endpoints of each ordinary coordinate `i : Fin m`!
      simp_rw [mul_sum]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro i _
      -- Factor out coordinate `i` from `Fin m → Fin (r + 1)`
      let e_i : (Fin m → Fin (r + 1)) ≃ (({l : Fin m // l ≠ i} → Fin (r + 1)) × Fin (r + 1)) :=
        { toFun := fun x => (fun l => x l.1, x i)
          invFun := fun z => fun l => if h : l = i then z.2 else z.1 ⟨l, h⟩
          left_inv := fun x => by funext l; by_cases h : l = i <;> simp [h]
          right_inv := fun ⟨y, u⟩ => Prod.ext (funext fun l => by simp [l.2]) (by simp) }
      have hfactor (g : Fin (r + 1) → ℝ) :
          (∑ x : Fin m → Fin (r + 1),
            W x * singleResidueMass r p0 ⟨(r + j.val - (∑ l, (x l).val) % r) % r, Nat.mod_lt _ hr⟩ * g (x i)) =
          ∑ y : {l : Fin m // l ≠ i} → Fin (r + 1),
            (∏ l : {l : Fin m // l ≠ i}, (q l.1).coeff (y l).val) *
              ∑ u : Fin (r + 1), (q i).coeff u.val *
                singleResidueMass r p0
                  ⟨(r + j.val - (u.val + ∑ l : {l : Fin m // l ≠ i}, (y l).val) % r) % r, Nat.mod_lt _ hr⟩ *
                g u := by
        rw [Fintype.sum_equiv e_i _ (fun z =>
            (∏ l : {l : Fin m // l ≠ i}, (q l.1).coeff (z.1 l).val) *
              ((q i).coeff z.2.val *
                singleResidueMass r p0
                  ⟨(r + j.val - (z.2.val + ∑ l : {l : Fin m // l ≠ i}, (z.1 l).val) % r) % r, Nat.mod_lt _ hr⟩ *
                g z.2))]
        · rw [Fintype.sum_prod_type]
          apply sum_congr rfl; intro y _; rw [mul_sum]
        · intro x
          have hW_split : W x = (∏ l : {l : Fin m // l ≠ i}, (q l.1).coeff (x l.1).val) * (q i).coeff (x i).val := by
            unfold W
            rw [← Fintype.prod_subtype_mul_prod_subtype (fun l : Fin m => l ≠ i)]
            have hsing : (∏ l : {l : Fin m // ¬l ≠ i}, (q l.1).coeff (x l.1).val) = (q i).coeff (x i).val := by
              rw [prod_eq_single ⟨i, not_not.mpr rfl⟩]
              · intro b _ hb; exfalso; apply hb; apply Subtype.ext; exact not_not.mp b.2
              · intro hm; exact (hm (mem_univ _)).elim
            rw [hsing]
          have hS_split : (∑ l : Fin m, (x l).val) = (x i).val + ∑ l : {l : Fin m // l ≠ i}, (x l.1).val := by
            rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin m => l ≠ i), add_comm]
            congr 1
            rw [sum_eq_single ⟨i, not_not.mpr rfl⟩]
            · intro b _ hb; exfalso; apply hb; apply Subtype.ext; exact not_not.mp b.2
            · intro hm; exact (hm (mem_univ _)).elim
          dsimp [e_i]
          rw [hW_split, hS_split]; ring
      rw [hfactor (fun u => (u.val : ℝ) / r - endpointBias r (q i)),
        hfactor (fun u => if 0 < u.val ∧ u.val < r then (u.val : ℝ) / r - endpointBias r (q i) else 0)]
      apply sum_congr rfl; intro y _
      congr 1
      let srest := ∑ l : {l : Fin m // l ≠ i}, (y l).val
      have hsplit_u (f : Fin (r + 1) → ℝ) :
          (∑ u : Fin (r + 1), f u) =
            f ⟨0, Nat.succ_pos r⟩ + f ⟨r, Nat.lt_succ_self r⟩ +
              ∑ u : Fin (r + 1), if 0 < u.val ∧ u.val < r then f u else 0 := by
        have hpt (u : Fin (r + 1)) : f u =
            (if u.val = 0 then f u else 0) + (if u.val = r then f u else 0) +
              (if 0 < u.val ∧ u.val < r then f u else 0) := by
          have hu : u.val ≤ r := Nat.le_of_lt_succ u.isLt
          split_ifs <;> first | omega | ring
        rw [sum_congr rfl fun u _ => hpt u, sum_add_distrib, sum_add_distrib]
        congr 1; congr 1
        · rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
          · simp
          · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
          · intro hm; exact (hm (mem_univ _)).elim
        · rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
          · simp
          · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
          · intro hm; exact (hm (mem_univ _)).elim
      conv_lhs => rw [hsplit_u]
      conv_rhs => rw [hsplit_u]
      have hend0 :
          (q i).coeff 0 * singleResidueMass r p0 ⟨(r + j.val - (0 + srest) % r) % r, Nat.mod_lt _ hr⟩ *
              ((0 : ℝ) / r - endpointBias r (q i)) +
          (q i).coeff r * singleResidueMass r p0 ⟨(r + j.val - (r + srest) % r) % r, Nat.mod_lt _ hr⟩ *
              ((r : ℝ) / r - endpointBias r (q i)) = 0 := by
        have hmod : (r + srest) % r = (0 + srest) % r := by rw [Nat.add_mod_left, zero_add]
        have hfin : (⟨(r + j.val - (r + srest) % r) % r, Nat.mod_lt _ hr⟩ : Fin r) =
            ⟨(r + j.val - (0 + srest) % r) % r, Nat.mod_lt _ hr⟩ := by ext; simp [hmod]
        rw [hfin]
        have hm := endpointBias_matches_endpoints hr (hq i)
        rw [hm.1, hm.2, zero_div, div_self hr0]; ring
      have hendZ :
          (q i).coeff 0 * singleResidueMass r p0 ⟨(r + j.val - (0 + srest) % r) % r, Nat.mod_lt _ hr⟩ *
              (if 0 < (0 : ℕ) ∧ (0 : ℕ) < r then (0 : ℝ) / r - endpointBias r (q i) else 0) +
          (q i).coeff r * singleResidueMass r p0 ⟨(r + j.val - (r + srest) % r) % r, Nat.mod_lt _ hr⟩ *
              (if 0 < r ∧ r < r then (r : ℝ) / r - endpointBias r (q i) else 0) = 0 := by simp
      simp only [Nat.cast_zero] at hend0 hendZ ⊢
      rw [hend0, hendZ, zero_add, zero_add]
      apply sum_congr rfl; intro u _
      by_cases hu : 0 < u.val ∧ u.val < r
      · simp only [hu, and_self, ite_true]
      · simp only [hu, ite_false]
  -- Apply `hwz_formula` to `pStar` and `uLaw`
  have huLaw_bias : endpointBias r uLaw = a := by
    unfold endpointBias endpointMass uLaw
    rw [uniformResidueLaw_coeff hr, ite_eq_left rfl,
      uniformResidueLaw_coeff hr, ite_eq_right hr.ne', ite_eq_left rfl]
    have hsum : (1 - a) / (r : ℝ) + a / (r : ℝ) = 1 / (r : ℝ) := by field_simp [hr0]; ring
    rw [hsum, ite_eq_right (one_div_ne_zero hr0)]
    field_simp [hr0]
  have huLaw_res (j : Fin r) : singleResidueMass r uLaw j = 1 / (r : ℝ) := by
    unfold singleResidueMass uLaw
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0, uniformResidueLaw_coeff hr, ite_eq_left rfl,
        uniformResidueLaw_coeff hr, ite_eq_right hr.ne', ite_eq_left rfl]
      field_simp [hr0]; ring
    · rw [ite_eq_right hj0, uniformResidueLaw_coeff hr, ite_eq_right hj0,
        ite_eq_right j.isLt.ne, ite_eq_left j.isLt]
  let w (j : Fin r) := rowMass (gridRows (m + 1) r P) j
  let w' (j : Fin r) := rowMass (gridRows (m + 1) r P') j
  let z (j : Fin r) := w j * (rowMean (gridRows (m + 1) r P) (gridTotal r) j - A0)
  let z' (j : Fin r) := w' j * (rowMean (gridRows (m + 1) r P') (gridTotal r) j - A0)
  have hw'_eq (j : Fin r) : w' j = 1 / (r : ℝ) := by
    have h := (hwz_formula uLaw huLaw huLaw_bias j).1
    simp_rw [huLaw_res, ← sum_mul, hW_sum, one_mul] at h
    exact h
  have hR0_abs (y : Fin r) (x : Fin m → Fin (r + 1)) :
      |(if y.val = 0 then (0 : ℝ) else (y.val : ℝ) / r - a) + ∑ i : Fin m, Zord i x| ≤ 1 + Mord x := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hZord_le x))
    split_ifs
    · norm_num
    · have hy0 : 0 ≤ (y.val : ℝ) / r := by positivity
      have hy1 : (y.val : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast y.isLt.le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz_bound (j : Fin r) : |z j| ≤ 5 * w j := by
    have h := (hwz_formula pStar hpStar rfl j).2
    change |z j| ≤ 5 * w j
    rw [show z j = _ from h]
    calc
      _ ≤ ∑ x : Fin m → Fin (r + 1),
            W x * (2 / (r : ℝ)) * (1 + Mord x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn x),
          abs_of_nonneg (singleResidueMass_nonneg hpStar _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hρ_hi _) (hW_nn x))
          (hR0_abs ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ x)
          (abs_nonneg _) (mul_nonneg (hW_nn x) (by positivity))
      _ = (2 / (r : ℝ)) * (1 + ∑ i : Fin m, interiorMass r (q i)) := by
        have hrw (x : Fin m → Fin (r + 1)) : W x * (2 / (r : ℝ)) * (1 + Mord x) =
            (2 / (r : ℝ)) * (W x + W x * Mord x) := by ring
        simp_rw [hrw, ← mul_sum, sum_add_distrib, hW_sum, hEMord]
      _ ≤ (2 / (r : ℝ)) * (5 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 5 * (1 / (2 * (r : ℝ))) := by ring
      _ ≤ 5 * w j := mul_le_mul_of_nonneg_left (hw_lo j) (by norm_num)
  have hz'_bound (j : Fin r) : |z' j| ≤ 5 * w' j := by
    have h := (hwz_formula uLaw huLaw huLaw_bias j).2
    change |z' j| ≤ 5 * w' j
    rw [show z' j = _ from h]
    simp_rw [huLaw_res]
    calc
      _ ≤ ∑ x : Fin m → Fin (r + 1), W x * (1 / (r : ℝ)) * (1 + Mord x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn x), abs_of_nonneg (by positivity : 0 ≤ 1 / (r : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (hR0_abs ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ x)
          (mul_nonneg (hW_nn x) (by positivity))
      _ = (1 / (r : ℝ)) * (1 + ∑ i : Fin m, interiorMass r (q i)) := by
        have hrw (x : Fin m → Fin (r + 1)) : W x * (1 / (r : ℝ)) * (1 + Mord x) =
            (1 / (r : ℝ)) * (W x + W x * Mord x) := by ring
        simp_rw [hrw, ← mul_sum, sum_add_distrib, hW_sum, hEMord]
      _ ≤ (1 / (r : ℝ)) * (5 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 5 * w' j := by rw [hw'_eq j]; linarith [show 0 ≤ 1 / (r : ℝ) by positivity]
  have hshift_sum (s : ℕ) :
      (∑ j : Fin r, |ρ ⟨(r + j.val - s % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)|) = 2 * ε := by
    let σ : Fin r ≃ Fin r :=
      { toFun := fun j => ⟨(r + j.val - s % r) % r, Nat.mod_lt _ hr⟩
        invFun := fun y => ⟨(y.val + s % r) % r, Nat.mod_lt _ hr⟩
        left_inv := fun j => by
          ext; dsimp only
          have hs : s % r < r := Nat.mod_lt s hr
          have hj : j.val < r := j.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : r + j.val - s % r + s % r = r + j.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        right_inv := fun y => by
          ext; dsimp only
          have hs : s % r < r := Nat.mod_lt s hr
          have hy : y.val < r := y.isLt
          by_cases h : y.val + s % r < r
          · rw [Nat.mod_eq_of_lt h]
            have : r + (y.val + s % r) - s % r = r + y.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hy]
          · have h2 : y.val + s % r = r + (y.val + s % r - r) := by omega
            have hlt : y.val + s % r - r < r := by omega
            rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
            have : r + (y.val + s % r - r) - s % r = y.val := by omega
            rw [this, Nat.mod_eq_of_lt hy] }
    rw [← hsum_abs_ρ]
    exact Fintype.sum_equiv σ (fun j => |ρ (σ j) - 1 / (r : ℝ)|) (fun y => |ρ y - 1 / (r : ℝ)|) fun _ => rfl
  have hsum_w_diff : (∑ j : Fin r, |w j - w' j|) ≤ 2 * ε := by
    calc
      _ ≤ ∑ j : Fin r, ∑ x : Fin m → Fin (r + 1),
            W x * |ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)| := by
        apply sum_le_sum; intro j _
        rw [show w j = _ from (hwz_formula pStar hpStar rfl j).1,
          show w' j = _ from (hwz_formula uLaw huLaw huLaw_bias j).1]
        simp_rw [huLaw_res, ← sum_sub_distrib, ← mul_sub]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (hW_nn x)]
      _ = ∑ x : Fin m → Fin (r + 1), W x * (2 * ε) := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        rw [← mul_sum, hshift_sum]
      _ = 2 * ε := by rw [← sum_mul, hW_sum, one_mul]
  have hsum_z_diff : (∑ j : Fin r, |z j - z' j|) ≤ (5 / 2 : ℝ) * ε := by
    calc
      _ ≤ ∑ j : Fin r, ∑ x : Fin m → Fin (r + 1),
            W x * |ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)| *
              (1 + Mord x) := by
        apply sum_le_sum; intro j _
        rw [show z j = _ from (hwz_formula pStar hpStar rfl j).2,
          show z' j = _ from (hwz_formula uLaw huLaw huLaw_bias j).2]
        simp_rw [huLaw_res, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        have hfac :
            W x * ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ *
              ((if (r + j.val - (∑ i, (x i).val) % r) % r = 0 then (0 : ℝ)
                else (((r + j.val - (∑ i, (x i).val) % r) % r : ℕ) : ℝ) / r - a) +
                ∑ i : Fin m, Zord i x) -
            W x * (1 / (r : ℝ)) *
              ((if (r + j.val - (∑ i, (x i).val) % r) % r = 0 then (0 : ℝ)
                else (((r + j.val - (∑ i, (x i).val) % r) % r : ℕ) : ℝ) / r - a) +
                ∑ i : Fin m, Zord i x) =
            W x * (ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)) *
              ((if (r + j.val - (∑ i, (x i).val) % r) % r = 0 then (0 : ℝ)
                else (((r + j.val - (∑ i, (x i).val) % r) % r : ℕ) : ℝ) / r - a) +
                ∑ i : Fin m, Zord i x) := by ring
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg (hW_nn x)]
        exact mul_le_mul_of_nonneg_left
          (hR0_abs ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ x)
          (mul_nonneg (hW_nn x) (abs_nonneg _))
      _ = ∑ x : Fin m → Fin (r + 1), (W x * (1 + Mord x)) * (2 * ε) := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        have hfac (j : Fin r) :
            W x * |ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)| * (1 + Mord x) =
              (W x * (1 + Mord x)) * |ρ ⟨(r + j.val - (∑ i, (x i).val) % r) % r, Nat.mod_lt _ hr⟩ - 1 / (r : ℝ)| := by ring
        simp_rw [hfac, ← mul_sum, hshift_sum]
      _ = (1 + ∑ i : Fin m, interiorMass r (q i)) * (2 * ε) := by
        rw [← sum_mul]
        congr 1
        simp_rw [mul_add, mul_one, sum_add_distrib, hW_sum, hEMord]
      _ ≤ (5 / 4 : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (5 / 2 : ℝ) * ε := by ring
  -- Express `V` and `V'` via `z, w` and `z', w'`
  have hV_formula (P0 : ℝ[X]) (hP0 : IsLaw ((m + 1) * r) P0)
      (hw_pos : ∀ j : Fin r, 0 < rowMass (gridRows (m + 1) r P0) j) :
      massVariance (rowMass (gridRows (m + 1) r P0)) (rowMean (gridRows (m + 1) r P0) (gridTotal r)) =
        (∑ j : Fin r, (rowMass (gridRows (m + 1) r P0) j *
            (rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0)) ^ 2 /
              rowMass (gridRows (m + 1) r P0) j) -
        (∑ j : Fin r, rowMass (gridRows (m + 1) r P0) j *
            (rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0)) ^ 2 := by
    have hsum1 : ∑ j : Fin r, rowMass (gridRows (m + 1) r P0) j = 1 := gridRows_sum hr hP0
    have hshift := massVariance_shift (rowMass (gridRows (m + 1) r P0))
      (rowMean (gridRows (m + 1) r P0) (gridTotal r)) hsum1 (-A0)
    have hrec := massVariance_recentering (rowMass (gridRows (m + 1) r P0))
      (fun j => rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0) hsum1 0
    simp only [sub_zero] at hrec
    have hfun : (fun j => rowMean (gridRows (m + 1) r P0) (gridTotal r) j + -A0) =
        (fun j => rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0) := by
      funext j; ring
    rw [hfun] at hshift
    rw [← hshift]
    have hsq : (∑ j : Fin r, rowMass (gridRows (m + 1) r P0) j *
        (rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0) ^ 2) =
        ∑ j : Fin r, (rowMass (gridRows (m + 1) r P0) j *
          (rowMean (gridRows (m + 1) r P0) (gridTotal r) j - A0)) ^ 2 /
            rowMass (gridRows (m + 1) r P0) j := by
      apply sum_congr rfl; intro j _
      have hp := (hw_pos j).ne'
      field_simp [hp]
    unfold massMean at hrec
    linarith
  have hw_pos (j : Fin r) : 0 < w j := lt_of_lt_of_le (by positivity) (hw_lo j)
  have hw'_pos (j : Fin r) : 0 < w' j := by rw [hw'_eq j]; positivity
  have hV_diff :
      |massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r)) -
        massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r))| ≤ 164 * ε := by
    rw [hV_formula P hP hw_pos, hV_formula P' hP' hw'_pos]
    change |(∑ j : Fin r, z j ^ 2 / w j) - (∑ j : Fin r, z j) ^ 2 -
        ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z' j) ^ 2)| ≤ 164 * ε
    have hterm1 : |(∑ j : Fin r, z j ^ 2 / w j) - (∑ j : Fin r, z' j ^ 2 / w' j)| ≤ 138 * ε := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hpt (j : Fin r) : |z j ^ 2 / w j - z' j ^ 2 / w' j| ≤
          15 * |z j - z' j| + 50 * |w j - w' j| := by
        have hid : z j ^ 2 / w j - z' j ^ 2 / w' j =
            ((z j + z' j) / w j) * (z j - z' j) - (z' j ^ 2 / (w j * w' j)) * (w j - w' j) := by
          have h1 := (hw_pos j).ne'
          have h2 := (hw'_pos j).ne'
          field_simp [h1, h2]; ring
        rw [hid]
        have hw'_le_2w : w' j ≤ 2 * w j := by
          have := hw_lo j
          rw [hw'_eq j]
          have : 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) := by field_simp [hr0]
          linarith
        have hz'_div_w : |z' j| / w j ≤ 10 := by
          rw [div_le_iff₀ (hw_pos j)]
          calc |z' j| ≤ 5 * w' j := hz'_bound j
               _ ≤ 5 * (2 * w j) := mul_le_mul_of_nonneg_left hw'_le_2w (by norm_num)
               _ = 10 * w j := by ring
        have hc1 : |(z j + z' j) / w j| ≤ 15 := by
          rw [abs_div, abs_of_pos (hw_pos j), div_le_iff₀ (hw_pos j)]
          calc |z j + z' j| ≤ |z j| + |z' j| := abs_add_le _ _
               _ ≤ 5 * w j + 10 * w j := add_le_add (hz_bound j) ((div_le_iff₀ (hw_pos j)).mp hz'_div_w)
               _ = 15 * w j := by ring
        have hc2 : |z' j ^ 2 / (w j * w' j)| ≤ 50 := by
          rw [abs_div, abs_pow, abs_of_pos (mul_pos (hw_pos j) (hw'_pos j)),
            show |z' j| ^ 2 / (w j * w' j) = (|z' j| / w' j) * (|z' j| / w j) by ring]
          have h1 : |z' j| / w' j ≤ 5 := (div_le_iff₀ (hw'_pos j)).mpr (hz'_bound j)
          exact (mul_le_mul h1 hz'_div_w (div_nonneg (abs_nonneg _) (hw_pos j).le) (by norm_num)).trans_eq (by norm_num)
        calc
          _ ≤ |((z j + z' j) / w j) * (z j - z' j)| + |(z' j ^ 2 / (w j * w' j)) * (w j - w' j)| :=
            abs_sub _ _
          _ = |(z j + z' j) / w j| * |z j - z' j| + |z' j ^ 2 / (w j * w' j)| * |w j - w' j| := by
            rw [abs_mul, abs_mul]
          _ ≤ 15 * |z j - z' j| + 50 * |w j - w' j| :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _))
      calc
        _ ≤ ∑ j : Fin r, (15 * |z j - z' j| + 50 * |w j - w' j|) := sum_le_sum fun j _ => hpt j
        _ = 15 * (∑ j : Fin r, |z j - z' j|) + 50 * (∑ j : Fin r, |w j - w' j|) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 15 * ((5 / 2 : ℝ) * ε) + 50 * (2 * ε) := by linarith
        _ ≤ 138 * ε := by linarith
    have hterm2 : |(∑ j : Fin r, z j) ^ 2 - (∑ j : Fin r, z' j) ^ 2| ≤ 25 * ε := by
      have hz_sum : |∑ j : Fin r, z j| ≤ 5 := by
        calc _ ≤ ∑ j : Fin r, |z j| := abs_sum_le_sum_abs _ _
             _ ≤ ∑ j : Fin r, 5 * w j := sum_le_sum fun j _ => hz_bound j
             _ = 5 := by rw [← mul_sum, gridRows_sum hr hP, mul_one]
      have hz'_sum : |∑ j : Fin r, z' j| ≤ 5 := by
        calc _ ≤ ∑ j : Fin r, |z' j| := abs_sum_le_sum_abs _ _
             _ ≤ ∑ j : Fin r, 5 * w' j := sum_le_sum fun j _ => hz'_bound j
             _ = 5 := by rw [← mul_sum, gridRows_sum hr hP', mul_one]
      rw [show (∑ j : Fin r, z j) ^ 2 - (∑ j : Fin r, z' j) ^ 2 =
          ((∑ j : Fin r, z j) + ∑ j : Fin r, z' j) * ((∑ j : Fin r, z j) - ∑ j : Fin r, z' j) by ring,
        abs_mul, ← sum_sub_distrib]
      have h1 : |(∑ j : Fin r, z j) + ∑ j : Fin r, z' j| ≤ 10 :=
        (abs_add_le _ _).trans (by linarith)
      have h2 : |∑ j : Fin r, (z j - z' j)| ≤ (5 / 2 : ℝ) * ε :=
        (abs_sum_le_sum_abs _ _).trans hsum_z_diff
      calc
        _ ≤ 10 * ((5 / 2 : ℝ) * ε) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 25 * ε := by ring
    have htri := abs_sub_le ((∑ j : Fin r, z j ^ 2 / w j) - (∑ j : Fin r, z j) ^ 2)
      ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z j) ^ 2)
      ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z' j) ^ 2)
    have hrw1 : ((∑ j : Fin r, z j ^ 2 / w j) - (∑ j : Fin r, z j) ^ 2) -
        ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z j) ^ 2) =
        (∑ j : Fin r, z j ^ 2 / w j) - (∑ j : Fin r, z' j ^ 2 / w' j) := by ring
    have hrw2 : ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z j) ^ 2) -
        ((∑ j : Fin r, z' j ^ 2 / w' j) - (∑ j : Fin r, z' j) ^ 2) =
        -((∑ j : Fin r, z j) ^ 2 - (∑ j : Fin r, z' j) ^ 2) := by ring
    rw [hrw1, hrw2, abs_neg] at htri
    linarith
  -- Combine Part 1 and Part 2
  rw [gridVarianceLoss_eq_scaledVariance hr hP, gridVarianceLoss_eq_scaledVariance hr hP',
    scaledVariance_mul hpStar hQord, scaledVariance_mul huLaw hQord]
  have hdiff_eq :
      (((m + 1 : ℕ) : ℝ) / 4 - (scaledVariance r pStar + scaledVariance r Qord) +
        massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r))) -
      (((m + 1 : ℕ) : ℝ) / 4 - (scaledVariance r uLaw + scaledVariance r Qord) +
        massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r))) =
      -(scaledVariance r pStar - scaledVariance r uLaw) +
        (massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r)) -
          massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r))) := by ring
  change |(((m + 1 : ℕ) : ℝ) / 4 - (scaledVariance r pStar + scaledVariance r Qord) +
      massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r))) -
    (((m + 1 : ℕ) : ℝ) / 4 - (scaledVariance r uLaw + scaledVariance r Qord) +
      massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r)))| ≤ 170 * ε
  rw [hdiff_eq]
  calc
    _ ≤ |-(scaledVariance r pStar - scaledVariance r uLaw)| +
        |massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r)) -
          massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r))| := abs_add_le _ _
    _ = |scaledVariance r pStar - scaledVariance r uLaw| +
        |massVariance w (rowMean (gridRows (m + 1) r P) (gridTotal r)) -
          massVariance w' (rowMean (gridRows (m + 1) r P') (gridTotal r))| := by rw [abs_neg]
    _ ≤ 6 * ε + 164 * ε := add_le_add hvar_star_diff hV_diff
    _ = 170 * ε := by ring

set_option maxHeartbeats 600000 in
/-- **Lemma 4.2 (improved estimates)**, equation (16). -/
theorem improved_localization_estimates :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ {m r : ℕ}, 1 ≤ m → 2 ≤ r →
      C₀ * (r : ℝ) ^ 8 ≤ ((m + 1 : ℕ) : ℝ) →
      ∀ (p : Fin (m + 1) → ℝ[X]), (∀ i, IsLaw r (p i)) →
        Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i) →
        ∃ iStar : Fin (m + 1),
          totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) +
            totalVariation (singleResidueMass r (p iStar)) (uniformMass r) ≤
              C / ((m + 1 : ℕ) : ℝ) ∧
          (∑ i ∈ univ.erase iStar, interiorMass r (p i)) ≤
            C * (r : ℝ) / ((m + 1 : ℕ) : ℝ) ∧
          (∑ i ∈ univ.erase iStar, (endpointBias r (p i) - 1 / 2) ^ 2) +
            (endpointBias r (p iStar) - 1 / 2) ^ 2 ≤
              C * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨C0_loc, C_loc, hC0_loc, hC_loc, hloc⟩ := single_input_localization
  let K_rhs : ℝ := 680 ^ 2 / 2 + 40975
  have hK_rhs : 0 < K_rhs := by dsimp [K_rhs]; positivity
  let C_out : ℝ := max (3 * Real.sqrt (2 * K_rhs)) (max (4 * K_rhs) (10 * K_rhs))
  have hC_out : 0 < C_out := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C0 : ℝ := max C0_loc (max (8 * C_loc) (max (100 * K_rhs) 100))
  have hC0 : 0 < C0 := lt_of_lt_of_le hC0_loc (le_max_left _ _)
  refine ⟨C0, C_out, hC0, hC_out, ?_⟩
  intro m r hm hr hn p hp hH
  have hr' : 0 < r := by omega
  let : NeZero r := ⟨hr'.ne'⟩
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hn_loc : C0_loc * (r : ℝ) ^ 8 ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0 8)) hn
  obtain ⟨hδ_loc, iStar, hτ_le⟩ := hloc hm hr hn_loc p hp hH
  refine ⟨iStar, ?_⟩
  let q (k : Fin m) : ℝ[X] := p (iStar.succAbove k)
  have hq : ∀ k, IsLaw r (q k) := fun k => hp (iStar.succAbove k)
  have hP_eq : (∏ i : Fin (m + 1), p i) = p iStar * ∏ k : Fin m, q k :=
    prod_eq_distinguished_mul p iStar
  have hτ_q : (∑ k : Fin m, interiorMass r (q k)) ≤ 1 / 4 := by
    rw [← sum_erase_eq_succAbove (fun i => interiorMass r (p i)) iStar]
    exact hτ_le
  let Qord : ℝ[X] := ∏ k : Fin m, q k
  have hQord : IsLaw (m * r) Qord := by simpa [Qord] using IsLaw.prod (s := univ) (fun k _ => hq k)
  let π (j : Fin r) : ℝ := ∑ s ∈ range (m * r + 1), if s % r = j.val then Qord.coeff s else 0
  have hπ_nn (j : Fin r) : 0 ≤ π j :=
    sum_nonneg fun s _ => by split_ifs; exact hQord.nonneg s; exact le_rfl
  have hπ_sum : ∑ j : Fin r, π j = 1 := by
    dsimp [π]
    rw [sum_comm]
    have hinner (s : ℕ) : (∑ j : Fin r, if s % r = j.val then Qord.coeff s else 0) = Qord.coeff s := by
      rw [sum_eq_single ⟨s % r, Nat.mod_lt _ hr'⟩]
      · simp
      · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
      · intro hm; exact (hm (mem_univ _)).elim
    simp_rw [hinner]
    exact hQord.sum_coeff
  -- Lower bound `π 0 ≥ 1 - τ` and `1 - π 0 ≥ τ (1 - τ)`
  let W (x : Fin m → Fin (r + 1)) : ℝ := ∏ k, (q k).coeff (x k).val
  have hW_nn (x : Fin m → Fin (r + 1)) : 0 ≤ W x := prod_nonneg fun k _ => (hq k).nonneg _
  have hQord_coeff (s : ℕ) :
      Qord.coeff s = ∑ x : Fin m → Fin (r + 1), if (∑ k, (x k).val) = s then W x else 0 := by
    have h := independentSumMass_eq_coeff (fun k (u : Fin (r + 1)) => (q k).coeff u.val) s
    simp_rw [massPoly_of_law (hq _)] at h
    exact h
  have hπ_tuple (j : Fin r) :
      π j = ∑ x : Fin m → Fin (r + 1), if (∑ k, (x k).val) % r = j.val then W x else 0 := by
    dsimp [π]
    simp_rw [hQord_coeff]
    have hite (s : ℕ) :
        (if s % r = j.val then ∑ x : Fin m → Fin (r + 1), if (∑ k, (x k).val) = s then W x else 0 else 0) =
          ∑ x : Fin m → Fin (r + 1), if s % r = j.val ∧ (∑ k, (x k).val) = s then W x else 0 := by
      split_ifs with h <;> simp [h]
    simp_rw [hite]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    have hs_lt : (∑ k : Fin m, (x k).val) < m * r + 1 := by
      have : (∑ k : Fin m, (x k).val) ≤ m * r := by
        calc _ ≤ ∑ _k : Fin m, r := sum_le_sum fun k _ => Nat.le_of_lt_succ (x k).isLt
             _ = m * r := by simp
      omega
    rw [sum_eq_single (∑ k, (x k).val)]
    · simp
    · intro s _ hne; rw [ite_eq_right]; intro h; exact hne h.2.symm
    · intro hm; exact (hm (mem_range.mpr hs_lt)).elim
  let τ := ∑ k : Fin m, interiorMass r (q k)
  have hτ0 : 0 ≤ τ := sum_nonneg fun k _ => interiorMass_nonneg (hq k)
  have hπ0_ge : 1 - τ ≤ π ⟨0, hr'⟩ := by
    have h1 : (∏ k : Fin m, (1 - interiorMass r (q k))) ≤ π ⟨0, hr'⟩ := by
      have hprod_eq : (∏ k : Fin m, (1 - interiorMass r (q k))) =
          ∑ x : Fin m → Fin (r + 1), if (∀ k, (x k).val = 0 ∨ (x k).val = r) then W x else 0 := by
        have hfac (k : Fin m) : 1 - interiorMass r (q k) =
            ∑ u : Fin (r + 1), if u.val = 0 ∨ u.val = r then (q k).coeff u.val else 0 := by
          have hm := endpointMass_add_interiorMass hr' (hq k)
          have hpt (u : Fin (r + 1)) :
              (if u.val = 0 ∨ u.val = r then (q k).coeff u.val else 0) =
                (if u.val = 0 then (q k).coeff u.val else 0) + (if u.val = r then (q k).coeff u.val else 0) := by
            split_ifs <;> first | omega | ring
          rw [sum_congr rfl fun u _ => hpt u, sum_add_distrib]
          have h0 : (∑ u : Fin (r + 1), if u.val = 0 then (q k).coeff u.val else 0) = (q k).coeff 0 := by
            rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
            · simp
            · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
            · intro hm; exact (hm (mem_univ _)).elim
          have hr_s : (∑ u : Fin (r + 1), if u.val = r then (q k).coeff u.val else 0) = (q k).coeff r := by
            rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
            · simp
            · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
            · intro hm; exact (hm (mem_univ _)).elim
          rw [h0, hr_s]; unfold endpointMass at hm; linarith
        simp_rw [hfac, Fintype.prod_sum]
        apply sum_congr rfl; intro x _
        by_cases hall : ∀ k, (x k).val = 0 ∨ (x k).val = r
        · rw [ite_eq_left hall]; exact prod_congr rfl fun k _ => ite_eq_left (hall k)
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨k0, hk0⟩ := hall
          exact prod_eq_zero (mem_univ k0) (ite_eq_right (by tauto))
      rw [hprod_eq, hπ_tuple]
      apply sum_le_sum; intro x _
      by_cases hall : ∀ k, (x k).val = 0 ∨ (x k).val = r
      · have hmod0 : (∑ k : Fin m, (x k).val) % r = 0 := by
          have hdvd : r ∣ ∑ k : Fin m, (x k).val := dvd_sum fun k _ => by
            rcases hall k with h0 | hr1
            · rw [h0]; exact dvd_zero r
            · rw [hr1]
          exact Nat.mod_eq_zero_of_dvd hdvd
        rw [ite_eq_left hall, ite_eq_left hmod0]
      · simp only [hall, ite_false]
        split_ifs
        · exact hW_nn x
        · exact le_rfl
    exact (one_sub_sum_le_prod univ (fun k => interiorMass r (q k))
      (fun k _ => interiorMass_nonneg (hq k)) (fun k _ => interiorMass_le_one hr' (hq k))).trans h1
  have h1_sub_π0_ge : τ * (1 - τ) ≤ 1 - π ⟨0, hr'⟩ := by
    have hsum_single :
        (∑ k : Fin m, interiorMass r (q k) * ∏ l ∈ univ.erase k, (1 - interiorMass r (q l))) ≤
          1 - π ⟨0, hr'⟩ := by
      have hterm_eq (k : Fin m) :
          interiorMass r (q k) * ∏ l ∈ univ.erase k, (1 - interiorMass r (q l)) =
            ∑ x : Fin m → Fin (r + 1),
              if (0 < (x k).val ∧ (x k).val < r) ∧ ∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r then W x else 0 := by
        let g (l : Fin m) (u : Fin (r + 1)) : ℝ :=
          if l = k then (if 0 < u.val ∧ u.val < r then (q l).coeff u.val else 0)
          else (if u.val = 0 ∨ u.val = r then (q l).coeff u.val else 0)
        have hprod_g : (∏ l : Fin m, ∑ u : Fin (r + 1), g l u) =
            interiorMass r (q k) * ∏ l ∈ univ.erase k, (1 - interiorMass r (q l)) := by
          rw [← mul_prod_erase univ (fun l => ∑ u : Fin (r + 1), g l u) (mem_univ k)]
          congr 1
          · simp only [g, ite_true]
            unfold interiorMass
            rw [Fin.sum_univ_eq_sum_range (fun u => if 0 < u ∧ u < r then (q k).coeff u else 0)]
          · apply prod_congr rfl; intro l hl
            simp only [g, ite_eq_right (mem_erase.mp hl).1]
            have hm := endpointMass_add_interiorMass hr' (hq l)
            have hpt (u : Fin (r + 1)) :
                (if u.val = 0 ∨ u.val = r then (q l).coeff u.val else 0) =
                  (if u.val = 0 then (q l).coeff u.val else 0) + (if u.val = r then (q l).coeff u.val else 0) := by
              split_ifs <;> first | omega | ring
            rw [sum_congr rfl fun u _ => hpt u, sum_add_distrib]
            have h0 : (∑ u : Fin (r + 1), if u.val = 0 then (q l).coeff u.val else 0) = (q l).coeff 0 := by
              rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
              · simp
              · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
              · intro hm; exact (hm (mem_univ _)).elim
            have hr_s : (∑ u : Fin (r + 1), if u.val = r then (q l).coeff u.val else 0) = (q l).coeff r := by
              rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
              · simp
              · intro u _ hu; rw [ite_eq_right]; intro h; exact hu (Fin.ext h)
              · intro hm; exact (hm (mem_univ _)).elim
            rw [h0, hr_s]; unfold endpointMass at hm; linarith
        rw [← hprod_g, Fintype.prod_sum g]
        apply sum_congr rfl; intro x _
        by_cases hcond : (0 < (x k).val ∧ (x k).val < r) ∧ ∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r
        · rw [ite_eq_left hcond]
          apply prod_congr rfl; intro l _
          by_cases hlk : l = k
          · subst hlk; dsimp [g]; rw [ite_eq_left rfl, ite_eq_left hcond.1]
          · dsimp [g]; rw [ite_eq_right hlk, ite_eq_left (hcond.2 l hlk)]
        · rw [ite_eq_right hcond]
          by_cases hk1 : 0 < (x k).val ∧ (x k).val < r
          · have hnot : ¬∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r := fun h => hcond ⟨hk1, h⟩
            push Not at hnot
            obtain ⟨l0, hl0k, hl0⟩ := hnot
            exact prod_eq_zero (mem_univ l0) (by dsimp [g]; rw [ite_eq_right hl0k, ite_eq_right (by tauto)])
          · exact prod_eq_zero (mem_univ k) (by dsimp [g]; rw [ite_eq_left rfl, ite_eq_right hk1])
      simp_rw [hterm_eq]
      rw [sum_comm]
      have h1_sub : 1 - π ⟨0, hr'⟩ =
          ∑ x : Fin m → Fin (r + 1), if (∑ k, (x k).val) % r ≠ 0 then W x else 0 := by
        have htot : (∑ x : Fin m → Fin (r + 1), W x) = 1 := by
          unfold W
          rw [← Fintype.prod_sum (fun k (u : Fin (r + 1)) => (q k).coeff u.val)]
          apply prod_eq_one; intro k _
          rw [Fin.sum_univ_eq_sum_range (fun u => (q k).coeff u)]
          exact (hq k).sum_coeff
        rw [← htot, hπ_tuple ⟨0, hr'⟩, ← sum_sub_distrib]
        apply sum_congr rfl; intro x _
        change W x - (if (∑ k, (x k).val) % r = 0 then W x else 0) = _
        split_ifs <;> first | omega | ring
      rw [h1_sub]
      apply sum_le_sum; intro x _
      by_cases hex : ∃ k : Fin m, (0 < (x k).val ∧ (x k).val < r) ∧ ∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r
      · obtain ⟨k0, hk0⟩ := hex
        have hsum_k : (∑ k : Fin m,
            if (0 < (x k).val ∧ (x k).val < r) ∧ ∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r then W x else 0) = W x := by
          rw [sum_eq_single k0]
          · rw [ite_eq_left hk0]
          · intro k _ hkk0
            rw [ite_eq_right]
            intro hk
            rcases hk0.2 k hkk0 with h0 | hr1 <;> omega
          · intro hm; exact (hm (mem_univ _)).elim
        have hmod_ne : (∑ k : Fin m, (x k).val) % r ≠ 0 := by
          have hsum_s : (∑ k : Fin m, (x k).val) = (x k0).val + ∑ l ∈ univ.erase k0, (x l).val :=
            (add_sum_erase univ (fun k => (x k).val) (mem_univ k0)).symm
          have hdvd : r ∣ ∑ l ∈ univ.erase k0, (x l).val := dvd_sum fun l hl => by
            rcases hk0.2 l (mem_erase.mp hl).1 with h0 | hr1
            · rw [h0]; exact dvd_zero r
            · rw [hr1]
          obtain ⟨c, hc⟩ := hdvd
          rw [hsum_s, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk0.1.2]
          exact hk0.1.1.ne'
        rw [hsum_k, ite_eq_left hmod_ne]
      · push Not at hex
        have hsum0 : (∑ k : Fin m,
            if (0 < (x k).val ∧ (x k).val < r) ∧ ∀ l ≠ k, (x l).val = 0 ∨ (x l).val = r then W x else 0) = 0 :=
          sum_eq_zero fun k _ => ite_eq_right (fun h => by
            obtain ⟨l, hlk, hnot⟩ := hex k h.1
            rcases h.2 l hlk with h0 | hr1
            · exact hnot.1 h0
            · exact hnot.2 hr1)
        rw [hsum0]
        split_ifs
        · exact hW_nn x
        · exact le_rfl
    have hlower : τ * (1 - τ) ≤
        ∑ k : Fin m, interiorMass r (q k) * ∏ l ∈ univ.erase k, (1 - interiorMass r (q l)) := by
      dsimp [τ]
      rw [sum_mul]
      apply sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (interiorMass_nonneg (hq k))
      have hsub : (∑ l ∈ univ.erase k, interiorMass r (q l)) ≤ ∑ l : Fin m, interiorMass r (q l) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => interiorMass_nonneg (hq l)
      exact le_trans (by linarith)
        (one_sub_sum_le_prod (univ.erase k) (fun l => interiorMass r (q l))
          (fun l _ => interiorMass_nonneg (hq l)) (fun l _ => interiorMass_le_one hr' (hq l)))
    exact hlower.trans hsum_single
  -- Step 1: `ε ≤ 2 δ` via `w - u = (ρ - u) * π`
  let w := rowMass (gridRows (m + 1) r (∏ i, p i))
  let ρ := singleResidueMass r (p iStar)
  let δ := totalVariation w (uniformMass r)
  let ε := totalVariation ρ (uniformMass r)
  have hδ0 : 0 ≤ δ := totalVariation_nonneg _ _
  have hε0 : 0 ≤ ε := totalVariation_nonneg _ _
  have hw_conv (j : Fin r) :
      w j = ∑ l : Fin r, π l * ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ := by
    -- Compute `w j` from `P = p iStar * Qord`
    have hP : IsLaw ((m + 1) * r) (∏ i, p i) := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
    have h1 : w j = ∑ x : Fin m → Fin (r + 1),
        W x * ρ ⟨(r + j.val - (∑ k, (x k).val) % r) % r, Nat.mod_lt _ hr'⟩ := by
      -- Partition by `x` as in `varianceLoss_uniform_perturbation_le`, or directly from `hP_eq`
      have hcoeff (k : Fin (m + 2)) :
          gridRows (m + 1) r (∏ i, p i) j k =
            ∑ s ∈ range (m * r + 1), Qord.coeff s *
              (if s ≤ k.val * r + j.val then (p iStar).coeff (k.val * r + j.val - s) else 0) := by
        unfold gridRows
        rw [hP_eq, mul_comm, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun s u => Qord.coeff s * (p iStar).coeff u)]
        change (∑ s ∈ range (k.val * r + j.val + 1), Qord.coeff s * (p iStar).coeff (k.val * r + j.val - s)) = _
        trans (∑ s ∈ range (max (m * r) (k.val * r + j.val) + 1),
            Qord.coeff s * (if s ≤ k.val * r + j.val then (p iStar).coeff (k.val * r + j.val - s) else 0))
        · trans (∑ s ∈ range (k.val * r + j.val + 1),
              Qord.coeff s * (if s ≤ k.val * r + j.val then (p iStar).coeff (k.val * r + j.val - s) else 0))
          · apply sum_congr rfl; intro s hs
            have hle : s ≤ k.val * r + j.val := by simp only [mem_range] at hs; omega
            simp [hle]
          · rw [sum_subset (range_mono (Nat.add_le_add_right (le_max_right (m * r) (k.val * r + j.val)) 1))]
            intro s _ hs
            have hgt : k.val * r + j.val < s := by simp only [mem_range] at hs; omega
            simp [show ¬s ≤ k.val * r + j.val by omega]
        · symm
          rw [sum_subset (range_mono (Nat.add_le_add_right (le_max_left (m * r) (k.val * r + j.val)) 1))]
          intro s _ hs
          have hgt : m * r < s := by simp only [mem_range] at hs; omega
          rw [coeff_eq_zero_of_natDegree_lt (hQord.degree_le.trans_lt hgt), zero_mul]
      unfold w rowMass
      simp_rw [hcoeff]
      rw [sum_comm]
      have hinner (s : ℕ) (hs : s ∈ range (m * r + 1)) :
          (∑ k : Fin (m + 2), Qord.coeff s *
            (if s ≤ k.val * r + j.val then (p iStar).coeff (k.val * r + j.val - s) else 0)) =
            Qord.coeff s * ρ ⟨(r + j.val - s % r) % r, Nat.mod_lt _ hr'⟩ := by
        rw [← mul_sum]
        congr 1
        have hs_le : s ≤ m * r := Nat.le_of_lt_succ (mem_range.mp hs)
        set y := (r + j.val - s % r) % r
        have hy_lt : y < r := Nat.mod_lt _ hr'
        have hy_mod : (y + s % r) % r = j.val := by
          dsimp [y]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : r + j.val - s % r + s % r = r + j.val := by have := Nat.mod_lt s hr'; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
        have hterm_zero (k : Fin (m + 2)) (hgt : r < k.val * r + j.val - s) :
            (p iStar).coeff (k.val * r + j.val - s) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((hp iStar).degree_le.trans_lt hgt)
        have hdm := Nat.div_add_mod s r
        unfold ρ singleResidueMass
        by_cases hy0 : y = 0
        · rw [ite_eq_left hy0]
          have hsj : s % r = j.val := by
            rw [hy0, zero_add, Nat.mod_eq_of_lt (Nat.mod_lt s hr')] at hy_mod; exact hy_mod
          have hk0_lt : s / r < m + 2 := by
            have : s / r ≤ m := Nat.div_le_of_le_mul (by simpa [mul_comm] using hs_le)
            omega
          have hk1_lt : s / r + 1 < m + 2 := by
            have : s / r ≤ m := Nat.div_le_of_le_mul (by simpa [mul_comm] using hs_le)
            omega
          let k0 : Fin (m + 2) := ⟨s / r, hk0_lt⟩
          let k1 : Fin (m + 2) := ⟨s / r + 1, hk1_lt⟩
          have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
          have hpair : (∑ k : Fin (m + 2), if s ≤ k.val * r + j.val then (p iStar).coeff (k.val * r + j.val - s) else 0) =
              (if s ≤ k0.val * r + j.val then (p iStar).coeff (k0.val * r + j.val - s) else 0) +
              (if s ≤ k1.val * r + j.val then (p iStar).coeff (k1.val * r + j.val - s) else 0) := by
            rw [← sum_subset (subset_univ ({k0, k1} : Finset (Fin (m + 2)))), sum_pair hk01]
            intro k _ hk
            simp only [mem_insert, mem_singleton, not_or] at hk
            by_cases hle : s ≤ k.val * r + j.val
            · rw [ite_eq_left hle]
              apply hterm_zero
              have hne0 : k.val ≠ s / r := fun h => hk.1 (Fin.ext h)
              have hne1 : k.val ≠ s / r + 1 := fun h => hk.2 (Fin.ext h)
              have hge : s / r + 2 ≤ k.val := by
                have hmul : s / r * r ≤ k.val * r := by rw [mul_comm (s / r) r]; omega
                have hle_k : s / r ≤ k.val := Nat.le_of_mul_le_mul_right hmul hr'
                omega
              have hmul2 : (s / r + 2) * r ≤ k.val * r := Nat.mul_le_mul_right r hge
              rw [add_mul, mul_comm (s / r) r] at hmul2
              omega
            · rw [ite_eq_right hle]
          rw [hpair]
          have h0_eq : k0.val * r + j.val = s := by dsimp [k0]; rw [mul_comm]; omega
          have h1_eq : k1.val * r + j.val = s + r := by dsimp [k1]; rw [add_mul, one_mul, mul_comm]; omega
          rw [h0_eq, h1_eq, ite_eq_left le_rfl, ite_eq_left (Nat.le_add_right s r),
            Nat.sub_self, Nat.add_sub_cancel_left]
        · rw [ite_eq_right hy0]
          have hkq_lt : (s + y) / r < m + 2 := by
            have : s + y < (m + 2) * r := by rw [add_mul]; omega
            exact (Nat.div_lt_iff_lt_mul hr').mpr this
          let k0 : Fin (m + 2) := ⟨(s + y) / r, hkq_lt⟩
          have hk0_eq : k0.val * r + j.val = s + y := by
            have hmod_sy : (s + y) % r = j.val := by
              rw [← hy_mod, add_comm s y]; simp [Nat.add_mod]
            have := Nat.div_add_mod (s + y) r
            dsimp [k0]; rw [mul_comm]; omega
          rw [sum_eq_single k0]
          · rw [hk0_eq, ite_eq_left (Nat.le_add_right s y), Nat.add_sub_cancel_left]
          · intro k _ hkk0
            by_cases hle : s ≤ k.val * r + j.val
            · rw [ite_eq_left hle]
              apply hterm_zero
              have hne : k.val ≠ k0.val := fun h => hkk0 (Fin.ext h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exfalso
                have : (k.val + 1) * r ≤ k0.val * r := Nat.mul_le_mul_right r hlt
                rw [add_mul, one_mul] at this
                omega
              · have : (k0.val + 1) * r ≤ k.val * r := Nat.mul_le_mul_right r hgt
                rw [add_mul, one_mul] at this
                omega
            · rw [ite_eq_right hle]
          · intro hm; exact (hm (mem_univ _)).elim
      rw [sum_congr rfl hinner]
      simp_rw [hQord_coeff, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      have hs_lt : (∑ k : Fin m, (x k).val) < m * r + 1 := by
        have : (∑ k : Fin m, (x k).val) ≤ m * r := by
          calc _ ≤ ∑ _k : Fin m, r := sum_le_sum fun k _ => Nat.le_of_lt_succ (x k).isLt
               _ = m * r := by simp
        omega
      rw [sum_eq_single (∑ k, (x k).val)]
      · simp
      · intro s _ hne; rw [ite_eq_right hne.symm, zero_mul]
      · intro hm; exact (hm (mem_range.mpr hs_lt)).elim
    rw [h1]
    simp_rw [hπ_tuple, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_eq_single (⟨(∑ k, (x k).val) % r, Nat.mod_lt _ hr'⟩ : Fin r)]
    · simp
    · intro l _ hl; rw [ite_eq_right (fun h => hl (Fin.ext h.symm)), zero_mul]
    · intro hm; exact (hm (mem_univ _)).elim
  have hε_le_2δ : ε ≤ 2 * δ := by
    have hshift (l : Fin r) :
        (∑ j : Fin r, |ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)|) = 2 * ε := by
      let σ : Fin r ≃ Fin r :=
        { toFun := fun j => ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩
          invFun := fun y => ⟨(y.val + l.val) % r, Nat.mod_lt _ hr'⟩
          left_inv := fun j => by
            ext; dsimp only
            have hl := l.isLt; have hj := j.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : r + j.val - l.val + l.val = r + j.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
          right_inv := fun y => by
            ext; dsimp only
            have hl := l.isLt; have hy := y.isLt
            by_cases h : y.val + l.val < r
            · rw [Nat.mod_eq_of_lt h]
              have : r + (y.val + l.val) - l.val = r + y.val := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hy]
            · have h2 : y.val + l.val = r + (y.val + l.val - r) := by omega
              have hlt : y.val + l.val - r < r := by omega
              rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
              have : r + (y.val + l.val - r) - l.val = y.val := by omega
              rw [this, Nat.mod_eq_of_lt hy] }
      have h2ε : (∑ y : Fin r, |ρ y - 1 / (r : ℝ)|) = 2 * ε := by unfold ε totalVariation uniformMass; ring
      rw [← h2ε]
      exact Fintype.sum_equiv σ (fun j => |ρ (σ j) - 1 / (r : ℝ)|) (fun y => |ρ y - 1 / (r : ℝ)|) fun _ => rfl
    have h2δ : 2 * δ = ∑ j : Fin r, |w j - 1 / (r : ℝ)| := by unfold δ totalVariation uniformMass; ring
    have hlow (j : Fin r) :
        π ⟨0, hr'⟩ * |ρ j - 1 / (r : ℝ)| -
          (∑ l ∈ univ.erase ⟨0, hr'⟩, π l * |ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)|) ≤
          |w j - 1 / (r : ℝ)| := by
      have hrew : w j - 1 / (r : ℝ) =
          π ⟨0, hr'⟩ * (ρ j - 1 / (r : ℝ)) +
            ∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)) := by
        rw [hw_conv j, ← add_sum_erase univ _ (mem_univ ⟨0, hr'⟩)]
        have h0 : (⟨(r + j.val - (⟨0, hr'⟩ : Fin r).val) % r, Nat.mod_lt _ hr'⟩ : Fin r) = j := by
          ext; simp [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
        rw [h0]
        have h1 : 1 / (r : ℝ) = π ⟨0, hr'⟩ * (1 / (r : ℝ)) +
            ∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (1 / (r : ℝ)) := by
          rw [← sum_mul, ← add_mul, add_sum_erase univ π (mem_univ ⟨0, hr'⟩), hπ_sum, one_mul]
        have h2 : ∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)) =
            (∑ l ∈ univ.erase ⟨0, hr'⟩, π l * ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩) -
            (∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (1 / (r : ℝ))) := by
          simp_rw [mul_sub, sum_sub_distrib]
        rw [h2, mul_sub]
        linarith [h1]
      rw [hrew]
      have htri := abs_sub_abs_le_abs_sub (π ⟨0, hr'⟩ * (ρ j - 1 / (r : ℝ)))
        (-(∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ))))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (hπ_nn ⟨0, hr'⟩)] at htri
      have htail : |∑ l ∈ univ.erase ⟨0, hr'⟩, π l * (ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ))| ≤
          ∑ l ∈ univ.erase ⟨0, hr'⟩, π l * |ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => by rw [abs_mul, abs_of_nonneg (hπ_nn l)])
      linarith
    have hsum_low := sum_le_sum fun j (_ : j ∈ univ) => hlow j
    rw [sum_sub_distrib, ← mul_sum, sum_comm, ← h2δ] at hsum_low
    have h2ε : (∑ j : Fin r, |ρ j - 1 / (r : ℝ)|) = 2 * ε := by unfold ε totalVariation uniformMass; ring
    have htail_eq :
        (∑ l ∈ univ.erase ⟨0, hr'⟩, ∑ j : Fin r, π l * |ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)|) =
          (1 - π ⟨0, hr'⟩) * (2 * ε) := by
      have h1 (l : Fin r) : (∑ j : Fin r, π l * |ρ ⟨(r + j.val - l.val) % r, Nat.mod_lt _ hr'⟩ - 1 / (r : ℝ)|) =
          π l * (2 * ε) := by rw [← mul_sum, hshift l]
      simp_rw [h1, ← sum_mul]
      have hsum_er : (∑ l ∈ univ.erase ⟨0, hr'⟩, π l) = 1 - π ⟨0, hr'⟩ := by
        linarith [add_sum_erase univ π (mem_univ ⟨0, hr'⟩), hπ_sum]
      rw [hsum_er]
    rw [h2ε, htail_eq] at hsum_low
    have hπ0_34 : (3 / 4 : ℝ) ≤ π ⟨0, hr'⟩ := by linarith [hπ0_ge, hτ_q]
    nlinarith
  -- Step 2: Check `ρ_j ∈ [1/(2r), 2/r]` and `w_j ≥ 1/(2r)`
  have h4δ_le : 4 * δ ≤ 1 / (2 * (r : ℝ)) := by
    have hC0_8 : 8 * C_loc ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr4_le_r8 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 8 := by
      calc (r : ℝ) ^ 4 = (r : ℝ) ^ 4 * 1 := (mul_one _).symm
           _ ≤ (r : ℝ) ^ 4 * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) (pow_nonneg hr0 4)
           _ = (r : ℝ) ^ 8 := by ring
    calc
      4 * δ ≤ 4 * (C_loc * (r : ℝ) ^ 3 / n) := mul_le_mul_of_nonneg_left hδ_loc (by norm_num)
      _ ≤ 1 / (2 * (r : ℝ)) := by
        rw [show 4 * (C_loc * (r : ℝ) ^ 3 / n) = 4 * C_loc * (r : ℝ) ^ 3 / n by ring,
          div_le_div_iff₀ hn_pos (by positivity)]
        calc
          4 * C_loc * (r : ℝ) ^ 3 * (2 * (r : ℝ)) = (8 * C_loc) * (r : ℝ) ^ 4 := by ring
          _ ≤ (8 * C_loc) * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hr4_le_r8 (by positivity)
          _ ≤ C0 * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hC0_8 (pow_nonneg hr0 8)
          _ ≤ 1 * n := by rw [one_mul]; exact hn
  have hρ_lo (j : Fin r) : 1 / (2 * (r : ℝ)) ≤ ρ j := by
    have h1 : |ρ j - 1 / (r : ℝ)| ≤ 2 * ε := by
      have hs := single_le_sum (f := fun i : Fin r => |ρ i - uniformMass r i|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
      unfold uniformMass at hs; unfold ε totalVariation uniformMass; linarith
    have h2 := (abs_le.mp h1).1
    have hr_half : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by
      have : (r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
      field_simp [this]; ring
    linarith
  have hρ_hi (j : Fin r) : ρ j ≤ 2 / (r : ℝ) := by
    have h1 : |ρ j - 1 / (r : ℝ)| ≤ 2 * ε := by
      have hs := single_le_sum (f := fun i : Fin r => |ρ i - uniformMass r i|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
      unfold uniformMass at hs; unfold ε totalVariation uniformMass; linarith
    have h2 := (abs_le.mp h1).2
    have hhalf_le : 1 / (2 * (r : ℝ)) ≤ 1 / (r : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) this]; linarith
    have htwo : 1 / (r : ℝ) + 1 / (r : ℝ) = 2 / (r : ℝ) := by ring
    linarith
  have hw_lo (j : Fin r) : 1 / (2 * (r : ℝ)) ≤ w j := by
    have h1 : |w j - 1 / (r : ℝ)| ≤ 2 * δ := by
      have hs := single_le_sum (f := fun i : Fin r => |w i - uniformMass r i|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
      unfold uniformMass at hs; unfold δ totalVariation uniformMass; linarith
    have h2 := (abs_le.mp h1).1
    have hr_half : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by
      have : (r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
      field_simp [this]; ring
    linarith
  -- Step 3: Combine (7), Lemma 4.1 (15), and `|L - L'| ≤ 170 ε ≤ 340 δ`
  let a := endpointBias r (p iStar)
  have ha := endpointBias_in_unit (hp iStar)
  have hpert := varianceLoss_uniform_perturbation_le hr' (p iStar) (hp iStar) q hq hτ_q
    hρ_lo hρ_hi (by simpa [hP_eq, w] using hw_lo)
  have hL'_low := uniform_residue_varianceLoss_lower hr' ha.1 ha.2 q hq
  have hP : IsLaw ((m + 1) * r) (∏ i, p i) := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hbudget := entropy_budget_of_candidate hm hr hP hH
  have hD : δ ^ 2 ≤ residueEntropyDeficit r w :=
    residue_totalVariation_sq_le r w (rowMass_nonneg (fun _ _ => hP.nonneg _)) (gridRows_sum hr' hP)
  let π_l2 : ℝ := ∑ j : Fin r, π j ^ 2
  have hmaster :
      (n / 2) * δ ^ 2 + 2 * (∑ k : Fin m, cdfBiasEnergy r (q k)) +
        (1 - π_l2) / (2 * (r : ℝ)) + (2 * π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤ K_rhs / n := by
    have h1 : n * δ ^ 2 + 2 * gridVarianceLoss (m + 1) r (∏ i, p i) ≤ (1 - 1 / (r : ℝ)) / 2 + 40975 / n := by
      have := mul_le_mul_of_nonneg_left hD hn_pos.le
      linarith
    have h2 : gridVarianceLoss (m + 1) r (uniformResidueLaw r a * Qord) - 170 * ε ≤
        gridVarianceLoss (m + 1) r (∏ i, p i) := by
      rw [hP_eq]; linarith [(abs_le.mp hpert).1]
    have h3 : 680 * δ ≤ (n / 2) * δ ^ 2 + 680 ^ 2 / (2 * n) := by
      have hsq : 0 ≤ (Real.sqrt n * δ - 680 / Real.sqrt n) ^ 2 := sq_nonneg _
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq' : (Real.sqrt n * δ - 680 / Real.sqrt n) ^ 2 =
          n * δ ^ 2 - 2 * (680 * δ) + 680 ^ 2 / n := by
        rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hsn]
      have hhalf : 680 ^ 2 / (2 * n) = (680 ^ 2 / n) / 2 := by ring
      linarith
    have hK_eq : K_rhs / n = 680 ^ 2 / (2 * n) + 40975 / n := by dsimp [K_rhs]; ring
    have h2L' : (1 - 1 / (r : ℝ)) / 2 + 2 * (∑ k : Fin m, cdfBiasEnergy r (q k)) +
        (1 - π_l2) / (2 * (r : ℝ)) + (2 * π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤
        2 * gridVarianceLoss (m + 1) r (uniformResidueLaw r a * Qord) := by
      have h := mul_le_mul_of_nonneg_left hL'_low (by norm_num : (0 : ℝ) ≤ 2)
      dsimp [π_l2, Qord, π, a] at h ⊢
      have halg : 2 * ((1 - 1 / (r : ℝ)) / 4 + (∑ k : Fin m, cdfBiasEnergy r (q k)) +
          (1 - ∑ j : Fin r, (∑ s ∈ range (m * r + 1), if s % r = j.val then (∏ k, q k).coeff s else 0) ^ 2) / (4 * (r : ℝ)) +
          (∑ j : Fin r, (∑ s ∈ range (m * r + 1), if s % r = j.val then (∏ k, q k).coeff s else 0) ^ 2) / (r : ℝ) * (endpointBias r (p iStar) - 1 / 2) ^ 2) =
          (1 - 1 / (r : ℝ)) / 2 + 2 * (∑ k : Fin m, cdfBiasEnergy r (q k)) +
          (1 - ∑ j : Fin r, (∑ s ∈ range (m * r + 1), if s % r = j.val then (∏ k, q k).coeff s else 0) ^ 2) / (2 * (r : ℝ)) +
          (2 * (∑ j : Fin r, (∑ s ∈ range (m * r + 1), if s % r = j.val then (∏ k, q k).coeff s else 0) ^ 2) / (r : ℝ)) * (endpointBias r (p iStar) - 1 / 2) ^ 2 := by ring
      linarith
    linarith
  -- Extract each of the three bounds in (16)
  have hπ_l2_le : π_l2 ≤ 1 := by
    dsimp [π_l2]
    calc
      ∑ j : Fin r, π j ^ 2 ≤ ∑ j : Fin r, π j := sum_le_sum fun j _ => by
        have h1 : π j ≤ 1 := by
          rw [← hπ_sum]; exact single_le_sum (fun i _ => hπ_nn i) (mem_univ j)
        nlinarith [hπ_nn j]
      _ = 1 := hπ_sum
  have hnn_e : 0 ≤ 2 * (∑ k : Fin m, cdfBiasEnergy r (q k)) :=
    mul_nonneg (by norm_num) (sum_nonneg fun k _ => cdfBiasEnergy_nonneg r (q k))
  have hnn_π : 0 ≤ (1 - π_l2) / (2 * (r : ℝ)) := div_nonneg (sub_nonneg.mpr hπ_l2_le) (by positivity)
  have hnn_a : 0 ≤ (2 * π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)) (sq_nonneg _)
  have hδ_imp : δ ≤ Real.sqrt (2 * K_rhs) / n := by
    have h1 : (n / 2) * δ ^ 2 ≤ K_rhs / n := by linarith
    have hsq : δ ^ 2 ≤ 2 * K_rhs / n ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
      have h2 := (le_div_iff₀ hn_pos).mp h1
      calc δ ^ 2 * n ^ 2 = 2 * (n / 2 * δ ^ 2 * n) := by ring
           _ ≤ 2 * K_rhs := by linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hδ0, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le] at hsqrt
    exact hsqrt
  have h_part1 : δ + ε ≤ C_out / n := by
    have hC1 : 3 * Real.sqrt (2 * K_rhs) ≤ C_out := le_max_left _ _
    calc
      δ + ε ≤ 3 * δ := by linarith
      _ ≤ 3 * (Real.sqrt (2 * K_rhs) / n) := mul_le_mul_of_nonneg_left hδ_imp (by norm_num)
      _ = (3 * Real.sqrt (2 * K_rhs)) / n := by ring
      _ ≤ C_out / n := div_le_div_of_nonneg_right hC1 hn_pos.le
  have h1_sub_πl2 : 1 - π_l2 ≤ 2 * K_rhs * (r : ℝ) / n := by
    have h1 : (1 - π_l2) / (2 * (r : ℝ)) ≤ K_rhs / n := by
      have : 0 ≤ (n / 2) * δ ^ 2 := by positivity
      linarith
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))).mp h1
    calc
      1 - π_l2 ≤ (K_rhs / n) * (2 * (r : ℝ)) := h2
      _ = 2 * K_rhs * (r : ℝ) / n := by ring
  have h1_sub_πl2_ge : (9 / 8 : ℝ) * τ ≤ 1 - π_l2 := by
    have htail_sq : (∑ j ∈ univ.erase ⟨0, hr'⟩, π j ^ 2) ≤ (1 - π ⟨0, hr'⟩) ^ 2 := by
      have hsum_er : (∑ j ∈ univ.erase ⟨0, hr'⟩, π j) = 1 - π ⟨0, hr'⟩ := by
        linarith [add_sum_erase univ π (mem_univ ⟨0, hr'⟩), hπ_sum]
      have hle (j : Fin r) (hj : j ∈ univ.erase ⟨0, hr'⟩) : π j ≤ 1 - π ⟨0, hr'⟩ := by
        rw [← hsum_er]; exact single_le_sum (fun i _ => hπ_nn i) hj
      calc
        ∑ j ∈ univ.erase ⟨0, hr'⟩, π j ^ 2 ≤ ∑ j ∈ univ.erase ⟨0, hr'⟩, π j * (1 - π ⟨0, hr'⟩) :=
          sum_le_sum fun j hj => by rw [sq]; exact mul_le_mul_of_nonneg_left (hle j hj) (hπ_nn j)
        _ = (1 - π ⟨0, hr'⟩) ^ 2 := by rw [← sum_mul, hsum_er, sq]
    have hsplit_l2 : π_l2 = π ⟨0, hr'⟩ ^ 2 + ∑ j ∈ univ.erase ⟨0, hr'⟩, π j ^ 2 :=
      (add_sum_erase univ (fun j => π j ^ 2) (mem_univ ⟨0, hr'⟩)).symm
    have h2p : 2 * π ⟨0, hr'⟩ * (1 - π ⟨0, hr'⟩) ≤ 1 - π_l2 := by
      rw [hsplit_l2]; linarith
    have hπ0_34 : (3 / 4 : ℝ) ≤ π ⟨0, hr'⟩ := by linarith [hπ0_ge, hτ_q]
    have h1τ_34 : (3 / 4 : ℝ) ≤ 1 - τ := by linarith [hτ_q]
    have h1π_ge : (3 / 4 : ℝ) * τ ≤ 1 - π ⟨0, hr'⟩ := by
      calc (3 / 4 : ℝ) * τ = τ * (3 / 4) := by ring
           _ ≤ τ * (1 - τ) := mul_le_mul_of_nonneg_left h1τ_34 hτ0
           _ ≤ 1 - π ⟨0, hr'⟩ := h1_sub_π0_ge
    calc (9 / 8 : ℝ) * τ = (2 * (3 / 4 : ℝ)) * ((3 / 4 : ℝ) * τ) := by ring
         _ ≤ (2 * π ⟨0, hr'⟩) * (1 - π ⟨0, hr'⟩) :=
           mul_le_mul (by linarith) h1π_ge (by positivity) (by linarith [hπ_nn ⟨0, hr'⟩])
         _ ≤ 1 - π_l2 := h2p
  have hτ_imp : τ ≤ 2 * K_rhs * (r : ℝ) / n := by linarith
  have h_part2 : (∑ i ∈ univ.erase iStar, interiorMass r (p i)) ≤ C_out * (r : ℝ) / n := by
    rw [sum_erase_eq_succAbove (fun i => interiorMass r (p i)) iStar]
    have hC2 : 4 * K_rhs ≤ C_out := le_trans (le_max_left _ _) (le_max_right _ _)
    calc
      τ ≤ 2 * K_rhs * (r : ℝ) / n := hτ_imp
      _ ≤ C_out * (r : ℝ) / n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hr0) hn_pos.le
  have ha_imp : (a - 1 / 2) ^ 2 ≤ K_rhs * (r : ℝ) / n := by
    have hπl2_ge : (9 / 16 : ℝ) ≤ π_l2 := by
      have h1 : π ⟨0, hr'⟩ ^ 2 ≤ π_l2 :=
        single_le_sum (f := fun j : Fin r => π j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (⟨0, hr'⟩ : Fin r))
      have hπ0_34 : (3 / 4 : ℝ) ≤ π ⟨0, hr'⟩ := by linarith [hπ0_ge, hτ_q]
      have : (3 / 4 : ℝ) ^ 2 ≤ π ⟨0, hr'⟩ ^ 2 := pow_le_pow_left₀ (by norm_num) hπ0_34 2
      linarith
    have h1 : (2 * π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤ K_rhs / n := by
      have : 0 ≤ (n / 2) * δ ^ 2 := by positivity
      linarith
    have h2 : (1 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤ K_rhs / n := by
      have : (1 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤ (2 * π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact div_le_div_of_nonneg_right (by linarith) hr0
      linarith
    calc
      (a - 1 / 2) ^ 2 = (r : ℝ) * ((1 / (r : ℝ)) * (a - 1 / 2) ^ 2) := by
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
        field_simp [hr_ne]
      _ ≤ (r : ℝ) * (K_rhs / n) := mul_le_mul_of_nonneg_left h2 hr0
      _ = K_rhs * (r : ℝ) / n := by ring
  have he_imp : (∑ k : Fin m, cdfBiasEnergy r (q k)) ≤ K_rhs / (2 * n) := by
    have : 0 ≤ (n / 2) * δ ^ 2 := by positivity
    have h1 : 2 * (∑ k : Fin m, cdfBiasEnergy r (q k)) ≤ K_rhs / n := by linarith
    have h2 : K_rhs / (2 * n) = (K_rhs / n) / 2 := by ring
    linarith
  have hord_bias : (∑ k : Fin m, (endpointBias r (q k) - 1 / 2) ^ 2) ≤ 9 * K_rhs * (r : ℝ) / n := by
    have hpt (k : Fin m) :
        (endpointBias r (q k) - 1 / 2) ^ 2 ≤
          2 * (r : ℝ) * cdfBiasEnergy r (q k) + 2 * interiorMass r (q k) ^ 2 := by
      have h0 : ((q k).coeff 0 - 1 / 2) ^ 2 ≤ (r : ℝ) * cdfBiasEnergy r (q k) := by
        unfold cdfBiasEnergy
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
        rw [← mul_assoc, mul_one_div_cancel hr_ne, one_mul]
        have hsing := single_le_sum (f := fun j => ((∑ t ∈ range (j + 1), (q k).coeff t) - 1 / 2) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_range.mpr hr')
        simpa using hsing
      have hm := (endpointBias_matches_endpoints hr' (hq k)).1
      have ha_k := endpointBias_in_unit (hq k)
      have hdiff : endpointBias r (q k) - 1 / 2 =
          -((q k).coeff 0 - 1 / 2) - interiorMass r (q k) * (1 - endpointBias r (q k)) := by
        rw [hm]; ring
      have ht_sq : (interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 ≤ interiorMass r (q k) ^ 2 := by
        have h1 : (1 - endpointBias r (q k)) ^ 2 ≤ 1 := by
          calc (1 - endpointBias r (q k)) ^ 2
              = (1 - endpointBias r (q k)) * (1 - endpointBias r (q k)) := sq _
            _ ≤ (1 - endpointBias r (q k)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [ha_k.1]) (by linarith [ha_k.2])
            _ ≤ 1 := by linarith [ha_k.1]
        calc (interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2
            = interiorMass r (q k) ^ 2 * (1 - endpointBias r (q k)) ^ 2 := mul_pow _ _ 2
          _ ≤ interiorMass r (q k) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = interiorMass r (q k) ^ 2 := mul_one _
      have h2sq : (endpointBias r (q k) - 1 / 2) ^ 2 ≤
          2 * ((q k).coeff 0 - 1 / 2) ^ 2 + 2 * (interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 := by
        have hsq : 0 ≤ (((q k).coeff 0 - 1 / 2) - interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 := sq_nonneg _
        have hid : (-((q k).coeff 0 - 1 / 2) - interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 +
            (((q k).coeff 0 - 1 / 2) - interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 =
            2 * ((q k).coeff 0 - 1 / 2) ^ 2 + 2 * (interiorMass r (q k) * (1 - endpointBias r (q k))) ^ 2 := by ring
        rw [hdiff]; linarith
      linarith
    have hsum_t2 : (∑ k : Fin m, interiorMass r (q k) ^ 2) ≤ τ ^ 2 := by
      have hle (k : Fin m) : interiorMass r (q k) ≤ τ :=
        single_le_sum (fun l _ => interiorMass_nonneg (hq l)) (mem_univ k)
      calc
        ∑ k : Fin m, interiorMass r (q k) ^ 2 ≤ ∑ k : Fin m, interiorMass r (q k) * τ :=
          sum_le_sum fun k _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hle k) (interiorMass_nonneg (hq k))
        _ = τ ^ 2 := by rw [← sum_mul, sq]
    have hτ_sq : τ ^ 2 ≤ 4 * K_rhs * (r : ℝ) / n := by
      have h1 : τ ≤ 1 := by linarith [hτ_q]
      have hsq : τ ^ 2 ≤ τ := by rw [sq]; exact (mul_le_mul_of_nonneg_left h1 hτ0).trans_eq (mul_one τ)
      have hnn : 0 ≤ 2 * K_rhs * (r : ℝ) / n := by positivity
      have h24 : 4 * K_rhs * (r : ℝ) / n = 2 * (2 * K_rhs * (r : ℝ) / n) := by ring
      linarith [hsq, hτ_imp, hnn, h24]
    calc
      ∑ k : Fin m, (endpointBias r (q k) - 1 / 2) ^ 2
          ≤ ∑ k : Fin m, (2 * (r : ℝ) * cdfBiasEnergy r (q k) + 2 * interiorMass r (q k) ^ 2) :=
        sum_le_sum fun k _ => hpt k
      _ = 2 * (r : ℝ) * (∑ k : Fin m, cdfBiasEnergy r (q k)) +
          2 * (∑ k : Fin m, interiorMass r (q k) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * (r : ℝ) * (K_rhs / (2 * n)) + 2 * (4 * K_rhs * (r : ℝ) / n) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left he_imp (by positivity)
        · linarith
      _ = 9 * K_rhs * (r : ℝ) / n := by ring
  have h_part3 :
      (∑ i ∈ univ.erase iStar, (endpointBias r (p i) - 1 / 2) ^ 2) +
        (endpointBias r (p iStar) - 1 / 2) ^ 2 ≤ C_out * (r : ℝ) / n := by
    rw [sum_erase_eq_succAbove (fun i => (endpointBias r (p i) - 1 / 2) ^ 2) iStar]
    have hC3 : 10 * K_rhs ≤ C_out := le_trans (le_max_right _ _) (le_max_right _ _)
    calc
      (∑ k : Fin m, (endpointBias r (q k) - 1 / 2) ^ 2) + (a - 1 / 2) ^ 2
          ≤ 9 * K_rhs * (r : ℝ) / n + K_rhs * (r : ℝ) / n := add_le_add hord_bias ha_imp
      _ = 10 * K_rhs * (r : ℝ) / n := by ring
      _ ≤ C_out * (r : ℝ) / n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC3 hr0) hn_pos.le
  exact ⟨h_part1, h_part2, h_part3⟩

end BoundedSumEntropy
