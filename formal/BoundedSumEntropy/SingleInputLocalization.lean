import BoundedSumEntropy.ConditionalVarianceDeviation
import BoundedSumEntropy.RoundingVariance

/-! # Lemma 3.2: single-input localization in the exact Shannon regime -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

/-- The sawtooth function `h_r` on the residue grid: `0` at `0` and `j/r - 1/2` for `j > 0`. -/
def sawtoothGrid (r : ℕ) (j : Fin r) : ℝ :=
  if j.val = 0 then 0 else (j.val : ℝ) / (r : ℝ) - 1 / 2

/-- The centered quotient `V_0 = K - d_J / 2` on row `j` and quotient `k`. -/
def centeredQuotient (m r : ℕ) (j : Fin r) (k : Fin (m + 2)) : ℝ :=
  (k.val : ℝ) - (if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 2

private theorem sawtoothGrid_abs_le_half (r : ℕ) (j : Fin r) : |sawtoothGrid r j| ≤ 1 / 2 := by
  unfold sawtoothGrid
  split_ifs with h0
  · norm_num
  · have hr : (0 : ℝ) < (r : ℝ) := by
      have : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j.isLt
      exact_mod_cast this
    have hj0 : 0 ≤ (j.val : ℝ) / (r : ℝ) := by positivity
    have hj1 : (j.val : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr).mpr (by exact_mod_cast j.isLt.le)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem interiorMoment_add_sawtoothGrid_sq {r : ℕ} (j : Fin r) :
    interiorMoment ((j.val : ℝ) / (r : ℝ)) + sawtoothGrid r j ^ 2 =
      if j.val = 0 then 0 else 1 / 4 := by
  unfold interiorMoment sawtoothGrid
  split_ifs with h0
  · simp [h0]
  · ring

private theorem centeredQuotient_add_sawtoothGrid {m r : ℕ}
    (j : Fin r) (k : Fin (m + 2)) :
    centeredQuotient m r j k + sawtoothGrid r j =
      gridTotal r j k - ((m + 1 : ℕ) : ℝ) / 2 := by
  unfold centeredQuotient sawtoothGrid gridTotal
  split_ifs with h0
  · simp [h0]
  · push_cast; ring

theorem reflectMean_reflect {r : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    (reflectMean r p).reflect r = reflectMean r p := by
  ext k
  by_cases hkr : k ≤ r
  · rw [coeff_reflect, revAt_le hkr]
    simp only [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le (Nat.sub_le r k),
      revAt_le hkr, Nat.sub_sub_self hkr]
    ring
  · have hdeg : (reflectMean r p).natDegree ≤ r := by
      unfold reflectMean
      exact (natDegree_C_mul_le _ _).trans
        ((natDegree_add_le _ _).trans (max_le hp (natDegree_reflect_le.trans (max_le le_rfl hp))))
    have hdeg2 : ((reflectMean r p).reflect r).natDegree ≤ r :=
      natDegree_reflect_le.trans (max_le le_rfl hdeg)
    rw [coeff_eq_zero_of_natDegree_lt (hdeg2.trans_lt (Nat.lt_of_not_ge hkr)),
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hkr))]

theorem residueMoment_reflectMean {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    residueMoment r (reflectMean r p) = residueMoment r p := by
  rw [residueMoment_singleton hr hp.reflectMean, residueMoment_singleton hr hp,
    polynomialScore_range _ hp.reflectMean.degree_le, polynomialScore_range _ hp.degree_le]
  have hterm (k : ℕ) (hk : k ∈ range (r + 1)) :
      (reflectMean r p).coeff k * interiorMoment ((k : ℝ) / r) =
        (1 / 2 : ℝ) * (p.coeff k * interiorMoment ((k : ℝ) / r)) +
          (1 / 2 : ℝ) * (p.coeff (r - k) * interiorMoment (((r - k : ℕ) : ℝ) / r)) := by
    have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le hkr]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsym : interiorMoment (((r - k : ℕ) : ℝ) / r) = interiorMoment ((k : ℝ) / r) := by
      unfold interiorMoment
      rw [Nat.cast_sub hkr]
      field_simp [hr0]
      ring
    rw [hsym]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
  have href :
      (∑ k ∈ range (r + 1), p.coeff (r - k) * interiorMoment (((r - k : ℕ) : ℝ) / r)) =
        ∑ k ∈ range (r + 1), p.coeff k * interiorMoment ((k : ℝ) / r) :=
    sum_range_reflect (fun k => p.coeff k * interiorMoment ((k : ℝ) / r)) (r + 1)
  rw [href]
  ring

theorem scaledMean_of_reflect_eq {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p)
    (hsym : p.reflect r = p) : scaledMean r p = 1 / 2 := by
  rw [scaledMean, polynomialScore_range _ hp.degree_le]
  have href := sum_range_reflect (fun k => p.coeff k * ((k : ℝ) / r)) (r + 1)
  simp only [Nat.add_sub_cancel] at href
  have hcoeff (k : ℕ) (hk : k ∈ range (r + 1)) :
      p.coeff (r - k) = p.coeff k := by
    have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    have h1 := congrArg (fun q : ℝ[X] => q.coeff k) hsym
    rw [coeff_reflect, revAt_le hkr] at h1
    exact h1
  have hsum :
      (∑ k ∈ range (r + 1), p.coeff k * ((k : ℝ) / r)) +
        (∑ k ∈ range (r + 1), p.coeff (r - k) * (((r - k : ℕ) : ℝ) / r)) = 1 := by
    rw [← sum_add_distrib]
    have hterm (k : ℕ) (hk : k ∈ range (r + 1)) :
        p.coeff k * ((k : ℝ) / r) + p.coeff (r - k) * (((r - k : ℕ) : ℝ) / r) = p.coeff k := by
      have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [hcoeff k hk, Nat.cast_sub hkr]
      field_simp [hr0]
      ring
    rw [sum_congr rfl hterm, hp.sum_coeff]
  linarith

private theorem scaledMean_reflectMean_loc {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    scaledMean r (reflectMean r p) = 1 / 2 :=
  scaledMean_of_reflect_eq hr hp.reflectMean (reflectMean_reflect hp.degree_le)

private theorem residueMoment_eq_row_sum {m r : ℕ} (hr : 0 < r) {P : ℝ[X]}
    (hP : IsLaw ((m + 1) * r) P) :
    residueMoment r P =
      ∑ j : Fin r, rowMass (gridRows (m + 1) r P) j * interiorMoment ((j.val : ℝ) / r) := by
  unfold residueMoment
  rw [polynomialScore_range _ hP.degree_le]
  rw [← rowSum_eq_range (m := m) hr (fun s => P.coeff s * interiorMoment (scaledResidue r s))
    (fun s hs => by rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hs), zero_mul])]
  apply sum_congr rfl
  intro j _
  unfold rowMass gridRows
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  congr 2
  unfold scaledResidue
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem gridQuadratic_eq_row_sum {m r : ℕ} (hr : 0 < r) {P : ℝ[X]}
    (hP : IsLaw ((m + 1) * r) P) :
    polynomialScore (gridQuadratic m r) P =
      ∑ j : Fin r, ∑ k : Fin (m + 2),
        gridRows (m + 1) r P j k *
          ((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 4 -
            centeredQuotient m r j k ^ 2) := by
  rw [polynomialScore_range _ hP.degree_le]
  rw [← rowSum_eq_range (m := m) hr (fun s => P.coeff s * gridQuadratic m r s)
    (fun s hs => by rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hs), zero_mul])]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold gridRows gridQuadratic centeredQuotient centeredQuadratic
  have hmod : (k.val * r + j.val) % r = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hdiv : (k.val * r + j.val) / r = k.val := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
  rw [hmod, hdiv]
  split_ifs <;> ring

/-- Equation (14): variance-loss decomposition in the reflected model. -/
theorem symmetric_gridVarianceLoss_eq {m r : ℕ} (hr : 0 < r) {Q : ℝ[X]}
    (hQ : IsLaw ((m + 1) * r) Q) :
    let R := gridRows (m + 1) r Q
    let w := rowMass R
    gridVarianceLoss (m + 1) r Q =
      (1 - w ⟨0, hr⟩) / 4 + polynomialScore (gridQuadratic m r) Q +
        ∑ j : Fin r, w j * (rowMean R (centeredQuotient m r) j) ^ 2 := by
  dsimp only
  let R := gridRows (m + 1) r Q
  let w := rowMass R
  have hrow_var (j : Fin r) :
      w j * (((m + 1 : ℕ) : ℝ) / 4 - massVariance (rowConditional R j) (fun k => (k.val : ℝ))) =
        (if j.val = 0 then 0 else w j / 4) +
        (∑ k : Fin (m + 2), R j k *
          ((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 4 -
            centeredQuotient m r j k ^ 2)) +
        w j * (rowMean R (centeredQuotient m r) j) ^ 2 := by
    by_cases hw : w j = 0
    · have hz (k : Fin (m + 2)) : R j k = 0 := row_zero (p := R) (fun _ _ => hQ.nonneg _) hw k
      simp [hw, hz]
    · have hq : ∑ k, rowConditional R j k = 1 := rowConditional_sum hw
      have hshift :
          massVariance (rowConditional R j) (fun k => (k.val : ℝ)) =
            massVariance (rowConditional R j) (centeredQuotient m r j) := by
        have h1 := massVariance_shift (rowConditional R j) (fun k => (k.val : ℝ)) hq
          (-((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 2))
        have hfun : (fun k : Fin (m + 2) => (k.val : ℝ) + -((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 2)) =
            centeredQuotient m r j := by
          funext k; unfold centeredQuotient; ring
        rw [hfun] at h1
        exact h1.symm
      have hrec := massVariance_recentering (rowConditional R j) (centeredQuotient m r j) hq 0
      simp only [sub_zero] at hrec
      have hsq_mul :
          w j * (∑ k : Fin (m + 2), rowConditional R j k * centeredQuotient m r j k ^ 2) =
            ∑ k : Fin (m + 2), R j k * centeredQuotient m r j k ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl; intro k _
        rw [← mul_assoc]
        exact congrArg (· * centeredQuotient m r j k ^ 2)
          (row_mass_mul_conditional (p := R) (fun _ _ => hQ.nonneg _) j k)
      have hsum_d :
          (∑ k : Fin (m + 2), R j k *
            ((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 4 -
              centeredQuotient m r j k ^ 2)) =
          w j * ((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 4) -
            ∑ k : Fin (m + 2), R j k * centeredQuotient m r j k ^ 2 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        rfl
      rw [hshift, hsum_d]
      change w j * (((m + 1 : ℕ) : ℝ) / 4 - massVariance (rowConditional R j) (centeredQuotient m r j)) = _
      have hmv : w j * massVariance (rowConditional R j) (centeredQuotient m r j) =
          (∑ k : Fin (m + 2), R j k * centeredQuotient m r j k ^ 2) -
            w j * (rowMean R (centeredQuotient m r) j) ^ 2 := by
        have := congrArg (w j * ·) hrec
        rw [mul_add, hsq_mul] at this
        change _ = w j * massVariance _ _ + w j * (rowMean R (centeredQuotient m r) j) ^ 2 at this
        linarith
      rw [mul_sub, hmv]
      split_ifs <;> push_cast <;> ring
  have hL : gridVarianceLoss (m + 1) r Q =
      ∑ j : Fin r, w j * (((m + 1 : ℕ) : ℝ) / 4 -
        massVariance (rowConditional R j) (fun k => (k.val : ℝ))) := by
    unfold gridVarianceLoss averageConditionalVariance
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    have hsum : ∑ j : Fin r, w j = 1 := gridRows_sum hr hQ
    rw [hsum, one_mul]
  rw [hL]
  simp_rw [hrow_var, sum_add_distrib]
  rw [gridQuadratic_eq_row_sum hr hQ]
  congr 2
  have hsum_ne0 : (∑ j : Fin r, if j.val = 0 then (0 : ℝ) else w j / 4) = (1 - w ⟨0, hr⟩) / 4 := by
    have h1 : (∑ j : Fin r, if j.val = 0 then w j / 4 else 0) +
        (∑ j : Fin r, if j.val = 0 then (0 : ℝ) else w j / 4) = 1 / 4 := by
      rw [← sum_add_distrib]
      have hterm (j : Fin r) : (if j.val = 0 then w j / 4 else 0) +
          (if j.val = 0 then (0 : ℝ) else w j / 4) = w j / 4 := by split_ifs <;> ring
      rw [sum_congr rfl fun j _ => hterm j, ← sum_div, gridRows_sum hr hQ]
    have h0 : (∑ j : Fin r, if j.val = 0 then w j / 4 else 0) = w ⟨0, hr⟩ / 4 := by
      rw [sum_eq_single ⟨0, hr⟩]
      · simp
      · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h)
      · intro hm; exact (hm (mem_univ _)).elim
    linarith
  exact hsum_ne0

/-- Bound `A - E_{w̃}[g] ≤ Γ + √Γ` in the reflected model. -/
theorem symmetric_residue_loss_le {m r : ℕ} (hr : 0 < r)
    (q : Fin (m + 1) → ℝ[X]) (hq : ∀ i, IsLaw r (q i)) (hsym : ∀ i, (q i).reflect r = q i) :
    let Q := ∏ i, q i
    let R := gridRows (m + 1) r Q
    let w := rowMass R
    let Γ := polynomialScore (gridQuadratic m r) Q +
      ∑ j : Fin r, w j * (rowMean R (centeredQuotient m r) j) ^ 2
    (∑ i, residueMoment r (q i)) - residueMoment r Q ≤ Γ + Real.sqrt Γ := by
  dsimp only
  let Q : ℝ[X] := ∏ i, q i
  have hQ : IsLaw ((m + 1) * r) Q := by simpa [Q] using IsLaw.prod (s := univ) (fun i _ => hq i)
  let R := gridRows (m + 1) r Q
  let w := rowMass R
  let D_orb := polynomialScore (gridQuadratic m r) Q
  let V_row := ∑ j : Fin r, w j * (rowMean R (centeredQuotient m r) j) ^ 2
  let Γ := D_orb + V_row
  have hD_nn : 0 ≤ D_orb := symmetric_rounding_variance_deficit hr q hq hsym
  have hV_nn : 0 ≤ V_row :=
    sum_nonneg fun j _ => mul_nonneg (rowMass_nonneg (fun _ _ => hQ.nonneg _) j) (sq_nonneg _)
  have hmean_i (i : Fin (m + 1)) : scaledMean r (q i) = 1 / 2 :=
    scaledMean_of_reflect_eq hr (hq i) (hsym i)
  have hmean_Q : scaledMean r Q = ((m + 1 : ℕ) : ℝ) / 2 := by
    have hprod_mean (s : Finset (Fin (m + 1))) :
        scaledMean r (∏ i ∈ s, q i) = ∑ i ∈ s, scaledMean r (q i) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp [scaledMean, polynomialScore_range _ (by simp : (1 : ℝ[X]).natDegree ≤ 0)]
      | insert i s hi ih =>
        have hqs : ∀ j ∈ s, IsLaw r (q j) := fun j _ => hq j
        rw [prod_insert hi, sum_insert hi, scaledMean_mul (hq i) (IsLaw.prod hqs), ih]
    change scaledMean r (∏ i : Fin (m + 1), q i) = _
    rw [hprod_mean univ]
    simp only [hmean_i, sum_const, card_fin, nsmul_eq_mul]
    ring
  have hvar_Q : scaledVariance r Q = ((m + 1 : ℕ) : ℝ) / 4 - ∑ i, residueMoment r (q i) := by
    change scaledVariance r (∏ i : Fin (m + 1), q i) = _
    rw [scaledVariance_prod univ q (fun i _ => hq i)]
    have hterm (i : Fin (m + 1)) : scaledVariance r (q i) = 1 / 4 - residueMoment r (q i) := by
      have h := singleton_variance_deficit hr (hq i)
      rw [hmean_i i] at h
      linarith
    simp_rw [hterm, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
    ring
  have hexp :
      scaledVariance r Q =
        ∑ j : Fin r, ∑ k : Fin (m + 2),
          R j k * (centeredQuotient m r j k + sawtoothGrid r j) ^ 2 := by
    rw [← gridJointVariance_eq_scaledVariance hr hQ]
    unfold jointVariance
    rw [gridJointMean_eq_scaledMean hr hQ, hmean_Q]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    rw [centeredQuotient_add_sawtoothGrid j k]
  have hid :
      (∑ i, residueMoment r (q i)) - residueMoment r Q =
        D_orb - 2 * ∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j := by
    have hsplit_var :
        ((m + 1 : ℕ) : ℝ) / 4 - scaledVariance r Q - residueMoment r Q =
          D_orb - 2 * ∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j := by
      dsimp only [D_orb]
      rw [hexp, residueMoment_eq_row_sum hr hQ, gridQuadratic_eq_row_sum hr hQ]
      have htot : ((m + 1 : ℕ) : ℝ) / 4 =
          ∑ j : Fin r, ∑ k : Fin (m + 2), R j k * (((m + 1 : ℕ) : ℝ) / 4) := by
        simp_rw [← sum_mul]
        have hsum : (∑ j : Fin r, ∑ k : Fin (m + 2), R j k) = 1 := gridRows_sum hr hQ
        rw [hsum, one_mul]
      have hrow_eq (j : Fin r) :
          (∑ k : Fin (m + 2), R j k * (((m + 1 : ℕ) : ℝ) / 4)) -
            (∑ k : Fin (m + 2), R j k * (centeredQuotient m r j k + sawtoothGrid r j) ^ 2) -
            w j * interiorMoment ((j.val : ℝ) / r) =
          (∑ k : Fin (m + 2), R j k *
              ((if j.val = 0 then ((m + 1 : ℕ) : ℝ) else (m : ℝ)) / 4 -
                centeredQuotient m r j k ^ 2)) -
            2 * (w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j) := by
        have hmean_j : w j * rowMean R (centeredQuotient m r) j =
            ∑ k : Fin (m + 2), R j k * centeredQuotient m r j k := by
          unfold rowMean massMean
          rw [mul_sum]
          apply sum_congr rfl; intro k _
          rw [← mul_assoc]
          exact congrArg (· * centeredQuotient m r j k)
            (row_mass_mul_conditional (p := R) (fun _ _ => hQ.nonneg _) j k)
        have hwg : w j * interiorMoment ((j.val : ℝ) / r) =
            ∑ k : Fin (m + 2), R j k * interiorMoment ((j.val : ℝ) / r) := by
          unfold w rowMass; rw [sum_mul]
        rw [hmean_j, hwg, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
        apply sum_congr rfl; intro k _
        have hgs := interiorMoment_add_sawtoothGrid_sq j
        split_ifs at hgs ⊢ <;> push_cast at * <;> linear_combination -R j k * hgs
      rw [htot, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => hrow_eq j
    linarith [hvar_Q]
  have hcross :
      |2 * ∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j| ≤
        Real.sqrt Γ := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r))
      (fun j => Real.sqrt (w j) * rowMean R (centeredQuotient m r) j)
      (fun j => Real.sqrt (w j) * sawtoothGrid r j)
    have hlhs :
        (∑ j : Fin r, (Real.sqrt (w j) * rowMean R (centeredQuotient m r) j) *
            (Real.sqrt (w j) * sawtoothGrid r j)) =
          ∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j := by
      apply sum_congr rfl; intro j _
      have hw0 : 0 ≤ w j := rowMass_nonneg (fun _ _ => hQ.nonneg _) j
      calc
        _ = (Real.sqrt (w j) * Real.sqrt (w j)) * rowMean R (centeredQuotient m r) j * sawtoothGrid r j := by ring
        _ = _ := by rw [Real.mul_self_sqrt hw0]
    have hrhs1 :
        (∑ j : Fin r, (Real.sqrt (w j) * rowMean R (centeredQuotient m r) j) ^ 2) = V_row := by
      apply sum_congr rfl; intro j _
      have hw0 : 0 ≤ w j := rowMass_nonneg (fun _ _ => hQ.nonneg _) j
      rw [mul_pow, Real.sq_sqrt hw0]
    have hrhs2 :
        (∑ j : Fin r, (Real.sqrt (w j) * sawtoothGrid r j) ^ 2) ≤ 1 / 4 := by
      calc
        _ = ∑ j : Fin r, w j * sawtoothGrid r j ^ 2 := by
          apply sum_congr rfl; intro j _
          have hw0 : 0 ≤ w j := rowMass_nonneg (fun _ _ => hQ.nonneg _) j
          rw [mul_pow, Real.sq_sqrt hw0]
        _ ≤ ∑ j : Fin r, w j * (1 / 4 : ℝ) := by
          apply sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (rowMass_nonneg (fun _ _ => hQ.nonneg _) j)
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (sawtoothGrid_abs_le_half r j) 2
          rw [sq_abs] at h1
          linarith
        _ = 1 / 4 := by rw [← sum_mul, gridRows_sum hr hQ, one_mul]
    rw [hlhs, hrhs1] at hcs
    have hsq :
        (2 * ∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j) ^ 2 ≤ Γ := by
      have h1 : (∑ j : Fin r, w j * rowMean R (centeredQuotient m r) j * sawtoothGrid r j) ^ 2 ≤
          V_row * (1 / 4) := hcs.trans (mul_le_mul_of_nonneg_left hrhs2 hV_nn)
      dsimp [Γ]
      nlinarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hcr := (abs_le.mp hcross).1
  dsimp [Γ] at hcr ⊢
  linarith

private theorem uniform_interiorMoment_ge {r : ℕ} (hr : 2 ≤ r) :
    (1 / 8 : ℝ) ≤ ∑ j : Fin r, (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hsum : (∑ j : Fin r, (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)) =
      (1 - 1 / (r : ℝ) ^ 2) / 6 := by
    have h1 : (∑ j : Fin r, (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)) =
        (1 / (r : ℝ) ^ 3) * (∑ j ∈ range r, ((j : ℝ) * ((r : ℝ) - j))) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (1 / (r : ℝ)) * interiorMoment ((j : ℝ) / r)), mul_sum]
      apply sum_congr rfl; intro j _
      unfold interiorMoment
      field_simp [hr0]
    rw [h1]
    have hlin : ∀ n : ℕ, 2 * ∑ j ∈ range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ]; push_cast; linarith
    have hpoly : ∀ n : ℕ, 6 * ∑ j ∈ range n, ((j : ℝ) * ((n : ℝ) - j)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ]
        have hsplit : ∑ j ∈ range k, ((j : ℝ) * (((k + 1 : ℕ) : ℝ) - j)) =
            (∑ j ∈ range k, ((j : ℝ) * ((k : ℝ) - j))) + ∑ j ∈ range k, (j : ℝ) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl; intro j _; push_cast; ring
        rw [hsplit]
        have hl := hlin k
        push_cast at ih hl ⊢
        linarith
    have hpr := hpoly r
    field_simp [hr0]
    linarith
  rw [hsum]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (r : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  linarith

/-- **Lemma 3.2 (one summand carries the interior mass)**, equation (13). -/
theorem single_input_localization :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ {m r : ℕ}, 1 ≤ m → 2 ≤ r →
      C₀ * (r : ℝ) ^ 8 ≤ ((m + 1 : ℕ) : ℝ) →
      ∀ (p : Fin (m + 1) → ℝ[X]), (∀ i, IsLaw r (p i)) →
        Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i) →
        totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) ≤
          C * (r : ℝ) ^ 3 / ((m + 1 : ℕ) : ℝ) ∧
        ∃ iStar : Fin (m + 1),
          (∑ i ∈ univ.erase iStar, interiorMass r (p i)) ≤ 1 / 4 := by
  obtain ⟨C1, hC1, hrefl⟩ := reflection_variance_loss_comparison
  let K1 : ℝ := 2 * C1 + 1
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  let K2 : ℝ := K1 ^ 2 + 81950
  have hK2 : 0 < K2 := by dsimp [K2]; positivity
  let C_delta : ℝ := Real.sqrt K2
  have hCd : 0 < C_delta := Real.sqrt_pos.mpr hK2
  let C_W : ℝ := K2 + Real.sqrt K2 + C_delta
  have hCW : 0 < C_W := by dsimp [C_W]; positivity
  let C0 : ℝ := max (100000000 * C_W ^ 2) (max (10000 * C_delta) 1000000)
  have hC0_ge_1e6 : (1000000 : ℝ) ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 < C0 := lt_of_lt_of_le (by norm_num) hC0_ge_1e6
  have hsqrtC0_ge_1 : (1 : ℝ) ≤ Real.sqrt C0 := by
    rw [Real.one_le_sqrt]; linarith
  have hsqrtC0_ge_CW : 10000 * C_W ≤ Real.sqrt C0 := by
    rw [Real.le_sqrt (by positivity) hC0.le]
    have h1 : (10000 * C_W) ^ 2 = 100000000 * C_W ^ 2 := by ring
    rw [h1]
    exact le_max_left _ _
  have hC0_ge_Cd : 10000 * C_delta ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C0, C_delta, hC0, hCd, ?_⟩
  intro m r hm hr hn p hp hH
  have hr' : 0 < r := by omega
  let : NeZero r := ⟨hr'.ne'⟩
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  let P : ℝ[X] := ∏ i, p i
  let q (i : Fin (m + 1)) : ℝ[X] := reflectMean r (p i)
  let Q : ℝ[X] := ∏ i, q i
  have hP : IsLaw ((m + 1) * r) P := by simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hq : ∀ i, IsLaw r (q i) := fun i => (hp i).reflectMean
  have hQ : IsLaw ((m + 1) * r) Q := by simpa [Q] using IsLaw.prod (s := univ) (fun i _ => hq i)
  let w := rowMass (gridRows (m + 1) r P)
  let wtilde := rowMass (gridRows (m + 1) r Q)
  let δ := totalVariation w (uniformMass r)
  have hδ0 : 0 ≤ δ := totalVariation_nonneg _ _
  -- Step 1: Quadratic inequality for δ and Γ
  have hbudget := entropy_budget_of_candidate hm hr hP hH
  have hD : δ ^ 2 ≤ residueEntropyDeficit r w :=
    residue_totalVariation_sq_le r w (rowMass_nonneg (fun _ _ => hP.nonneg _)) (gridRows_sum hr' hP)
  have hL_comp := hrefl hm hr p hp hH
  have hL_tilde := symmetric_gridVarianceLoss_eq hr' hQ
  let Γ := polynomialScore (gridQuadratic m r) Q +
    ∑ j : Fin r, wtilde j * (rowMean (gridRows (m + 1) r Q) (centeredQuotient m r) j) ^ 2
  have hΓ0 : 0 ≤ Γ := add_nonneg
    (symmetric_rounding_variance_deficit hr' q hq (fun i => reflectMean_reflect (hp i).degree_le))
    (sum_nonneg fun j _ => mul_nonneg (rowMass_nonneg (fun _ _ => hQ.nonneg _) j) (sq_nonneg _))
  have hw0_diff : |wtilde ⟨0, hr'⟩ - 1 / (r : ℝ)| ≤ 2 * δ :=
    reflectMean_rowMass_sub_uniform_le hr' p hp ⟨0, hr'⟩
  have hw0_le : wtilde ⟨0, hr'⟩ ≤ 1 / (r : ℝ) + 2 * δ := by linarith [(abs_le.mp hw0_diff).2]
  have hquad : n * δ ^ 2 + 2 * Γ ≤ K1 * (r : ℝ) ^ 3 * δ + 40975 / n := by
    have h1 : n * δ ^ 2 + 2 * gridVarianceLoss (m + 1) r P ≤ (1 - 1 / (r : ℝ)) / 2 + 40975 / n := by
      have := mul_le_mul_of_nonneg_left hD hn_pos.le
      linarith
    have h2 : (1 - 1 / (r : ℝ)) / 2 - δ + 2 * Γ ≤ 2 * gridVarianceLoss (m + 1) r Q := by
      rw [hL_tilde]
      dsimp [Γ, wtilde] at hw0_le ⊢
      linarith
    have h3 : (2 * C1 * (r : ℝ) ^ 3 + 1) * δ ≤ K1 * (r : ℝ) ^ 3 * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ0
      have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
      dsimp [K1]; linarith
    dsimp [P, Q, q, δ, w] at h1 hL_comp h2 h3 ⊢
    linarith
  have hamgm : K1 * (r : ℝ) ^ 3 * δ ≤ (n / 2) * δ ^ 2 + K1 ^ 2 * (r : ℝ) ^ 6 / (2 * n) := by
    have hsq : 0 ≤ (Real.sqrt n * δ - K1 * (r : ℝ) ^ 3 / Real.sqrt n) ^ 2 := sq_nonneg _
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq' : (Real.sqrt n * δ - K1 * (r : ℝ) ^ 3 / Real.sqrt n) ^ 2 =
        n * δ ^ 2 - 2 * (K1 * (r : ℝ) ^ 3 * δ) + K1 ^ 2 * (r : ℝ) ^ 6 / n := by
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hsn]
    have hhalf : K1 ^ 2 * (r : ℝ) ^ 6 / (2 * n) = (K1 ^ 2 * (r : ℝ) ^ 6 / n) / 2 := by ring
    linarith
  have hkey : (n / 2) * δ ^ 2 + 2 * Γ ≤ K2 * (r : ℝ) ^ 6 / (2 * n) := by
    have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ hr1
    have h40 : 40975 / n ≤ 81950 * (r : ℝ) ^ 6 / (2 * n) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    have hsum_K2 : K2 * (r : ℝ) ^ 6 / (2 * n) =
        K1 ^ 2 * (r : ℝ) ^ 6 / (2 * n) + 81950 * (r : ℝ) ^ 6 / (2 * n) := by
      dsimp [K2]; ring
    linarith
  have hδ_bound : δ ≤ C_delta * (r : ℝ) ^ 3 / n := by
    have hsq : δ ^ 2 ≤ K2 * (r : ℝ) ^ 6 / n ^ 2 := by
      have h1 : (n / 2) * δ ^ 2 ≤ K2 * (r : ℝ) ^ 6 / (2 * n) := by linarith
      rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * n)).mp h1
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hδ0, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul hK2.le, show (r : ℝ) ^ 6 = ((r : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at hsqrt
    exact hsqrt
  have hΓ_bound : Γ ≤ K2 * (r : ℝ) ^ 6 / n := by
    have h1 : 2 * Γ ≤ K2 * (r : ℝ) ^ 6 / (2 * n) := by
      have : 0 ≤ (n / 2) * δ ^ 2 := by positivity
      linarith
    have hhalf : K2 * (r : ℝ) ^ 6 / (2 * n) = (1 / 2 : ℝ) * (K2 * (r : ℝ) ^ 6 / n) := by ring
    have hnn : 0 ≤ K2 * (r : ℝ) ^ 6 / n := by positivity
    linarith
  refine ⟨hδ_bound, ?_⟩
  -- Step 2: Bound `W = residueLoss r p` and lower-bound `A`
  have hA_eq : (∑ i, residueMoment r (q i)) = ∑ i, residueMoment r (p i) :=
    sum_congr rfl fun i _ => residueMoment_reflectMean hr' (hp i)
  have hW_ref : (∑ i, residueMoment r (p i)) - residueMoment r Q ≤ Γ + Real.sqrt Γ := by
    rw [← hA_eq]
    exact symmetric_residue_loss_le hr' q hq (fun i => reflectMean_reflect (hp i).degree_le)
  have hg_bound (j : Fin r) : |interiorMoment ((j.val : ℝ) / r)| ≤ 1 / 4 := by
    have hj0 : 0 ≤ (j.val : ℝ) / r := by positivity
    have hj1 : (j.val : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)
    rw [abs_of_nonneg (interiorMoment_nonneg hj0 hj1)]
    unfold interiorMoment
    nlinarith [sq_nonneg ((j.val : ℝ) / r - 1 / 2)]
  have hEw_diff : |residueMoment r P - ∑ j : Fin r, (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)| ≤
      (1 / 2) * δ := by
    rw [residueMoment_eq_row_sum hr' hP, ← sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin r, |w j * interiorMoment ((j.val : ℝ) / r) - (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)| :=
        abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r, |w j - 1 / (r : ℝ)| * |interiorMoment ((j.val : ℝ) / r)| := by
        apply sum_congr rfl; intro j _; rw [← sub_mul, abs_mul]
      _ ≤ ∑ j : Fin r, |w j - 1 / (r : ℝ)| * (1 / 4) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg_bound j) (abs_nonneg _)
      _ = (1 / 2) * δ := by rw [← sum_mul]; unfold δ totalVariation uniformMass; ring
  have hEQ_diff : |residueMoment r Q - ∑ j : Fin r, (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)| ≤
      (r : ℝ) * δ / 2 := by
    rw [residueMoment_eq_row_sum hr' hQ, ← sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin r, |wtilde j * interiorMoment ((j.val : ℝ) / r) -
          (1 / (r : ℝ)) * interiorMoment ((j.val : ℝ) / r)| := abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r, |wtilde j - 1 / (r : ℝ)| * |interiorMoment ((j.val : ℝ) / r)| := by
        apply sum_congr rfl; intro j _; rw [← sub_mul, abs_mul]
      _ ≤ ∑ _j : Fin r, (2 * δ) * (1 / 4) := by
        apply sum_le_sum; intro j _
        exact mul_le_mul (reflectMean_rowMass_sub_uniform_le hr' p hp j) (hg_bound j)
          (abs_nonneg _) (by positivity)
      _ = (r : ℝ) * δ / 2 := by simp [nsmul_eq_mul]; ring
  have hn_ge_C0r8 : C0 * (r : ℝ) ^ 8 ≤ n := hn
  have hsqrt_n_ge : Real.sqrt C0 * (r : ℝ) ^ 4 ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hn_ge_C0r8
    rw [Real.sqrt_mul hC0.le, show (r : ℝ) ^ 8 = ((r : ℝ) ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h
    exact h
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hr3_le_sqrtn : (r : ℝ) ^ 3 ≤ Real.sqrt n := by
    calc
      (r : ℝ) ^ 3 = (r : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) ^ 3 * (r : ℝ) := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 3)
      _ = 1 * (r : ℝ) ^ 4 := by ring
      _ ≤ Real.sqrt C0 * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hsqrtC0_ge_1 (pow_nonneg hr0 4)
      _ ≤ Real.sqrt n := hsqrt_n_ge
  have hr_le_sqrtn : (r : ℝ) ≤ Real.sqrt n :=
    le_trans (by calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
                      _ ≤ (r : ℝ) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) hr0
                      _ = (r : ℝ) ^ 3 := by ring) hr3_le_sqrtn
  have hW_bound : residueLoss r p ≤ C_W * (r : ℝ) ^ 3 / Real.sqrt n := by
    have h1 : residueLoss r p ≤ Γ + Real.sqrt Γ + ((r : ℝ) + 1) / 2 * δ := by
      unfold residueLoss
      have he1 := (abs_le.mp hEw_diff).1
      have he2 := (abs_le.mp hEQ_diff).2
      change (∑ i, residueMoment r (p i)) - residueMoment r P ≤ _
      linarith
    have hΓ_le : Γ ≤ K2 * (r : ℝ) ^ 3 / Real.sqrt n := by
      refine hΓ_bound.trans ?_
      rw [div_le_div_iff₀ hn_pos hsqrt_n_pos]
      have hr6_le : (r : ℝ) ^ 6 * Real.sqrt n ≤ (r : ℝ) ^ 3 * n := by
        calc
          (r : ℝ) ^ 6 * Real.sqrt n = (r : ℝ) ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt n) := by ring
          _ ≤ (r : ℝ) ^ 3 * (Real.sqrt n * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr3_le_sqrtn hsqrt_n_pos.le) (pow_nonneg hr0 3)
          _ = (r : ℝ) ^ 3 * n := by rw [Real.mul_self_sqrt hn_pos.le]
      calc
        K2 * (r : ℝ) ^ 6 * Real.sqrt n = K2 * ((r : ℝ) ^ 6 * Real.sqrt n) := by ring
        _ ≤ K2 * ((r : ℝ) ^ 3 * n) := mul_le_mul_of_nonneg_left hr6_le hK2.le
        _ = K2 * (r : ℝ) ^ 3 * n := by ring
    have hsqrtΓ_le : Real.sqrt Γ ≤ Real.sqrt K2 * (r : ℝ) ^ 3 / Real.sqrt n := by
      have h := Real.sqrt_le_sqrt hΓ_bound
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hK2.le,
        show (r : ℝ) ^ 6 = ((r : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
      exact h
    have hrδ_le : ((r : ℝ) + 1) / 2 * δ ≤ C_delta * (r : ℝ) ^ 3 / Real.sqrt n := by
      have h1' : ((r : ℝ) + 1) / 2 * δ ≤ (r : ℝ) * (C_delta * (r : ℝ) ^ 3 / n) := by
        have hr_half : ((r : ℝ) + 1) / 2 ≤ (r : ℝ) := by linarith
        exact mul_le_mul hr_half hδ_bound hδ0 (by positivity)
      refine h1'.trans ?_
      rw [show (r : ℝ) * (C_delta * (r : ℝ) ^ 3 / n) = C_delta * (r : ℝ) ^ 4 / n by ring,
        div_le_div_iff₀ hn_pos hsqrt_n_pos]
      have hr4_le : (r : ℝ) ^ 4 * Real.sqrt n ≤ (r : ℝ) ^ 3 * n := by
        calc
          (r : ℝ) ^ 4 * Real.sqrt n = (r : ℝ) ^ 3 * ((r : ℝ) * Real.sqrt n) := by ring
          _ ≤ (r : ℝ) ^ 3 * (Real.sqrt n * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le_sqrtn hsqrt_n_pos.le) (pow_nonneg hr0 3)
          _ = (r : ℝ) ^ 3 * n := by rw [Real.mul_self_sqrt hn_pos.le]
      calc
        C_delta * (r : ℝ) ^ 4 * Real.sqrt n = C_delta * ((r : ℝ) ^ 4 * Real.sqrt n) := by ring
        _ ≤ C_delta * ((r : ℝ) ^ 3 * n) := mul_le_mul_of_nonneg_left hr4_le hCd.le
        _ = C_delta * (r : ℝ) ^ 3 * n := by ring
    have hsum_CW : K2 * (r : ℝ) ^ 3 / Real.sqrt n + Real.sqrt K2 * (r : ℝ) ^ 3 / Real.sqrt n +
        C_delta * (r : ℝ) ^ 3 / Real.sqrt n = C_W * (r : ℝ) ^ 3 / Real.sqrt n := by
      dsimp [C_W]; ring
    linarith
  -- Step 3: Check hypotheses of `residueLoss_localizes` and convert to `interiorMass`
  have hW_small : residueLoss r p ≤ 1 / 10000 := by
    refine hW_bound.trans ?_
    rw [div_le_iff₀ hsqrt_n_pos]
    calc
      C_W * (r : ℝ) ^ 3 ≤ (1 / 10000 : ℝ) * (10000 * C_W * (r : ℝ) ^ 4) := by
        have hr4_ge : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 :=
          calc (r : ℝ) ^ 3 = (r : ℝ) ^ 3 * 1 := (mul_one _).symm
               _ ≤ (r : ℝ) ^ 3 * (r : ℝ) := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 3)
               _ = (r : ℝ) ^ 4 := by ring
        have hmul : C_W * (r : ℝ) ^ 3 ≤ C_W * (r : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hr4_ge hCW.le
        linarith
      _ ≤ (1 / 10000 : ℝ) * (Real.sqrt C0 * (r : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtC0_ge_CW (pow_nonneg hr0 4)) (by norm_num)
      _ ≤ (1 / 10000 : ℝ) * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hsqrt_n_ge (by norm_num)
  have hδ_small : δ ≤ 1 / 100 := by
    refine hδ_bound.trans ?_
    rw [div_le_iff₀ hn_pos]
    have hr3_le_r8 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 8 := by
      calc
        (r : ℝ) ^ 3 = (r : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) ^ 3 * (r : ℝ) ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) (pow_nonneg hr0 3)
        _ = (r : ℝ) ^ 8 := by ring
    calc
      C_delta * (r : ℝ) ^ 3 ≤ C_delta * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hr3_le_r8 hCd.le
      _ ≤ (1 / 100 : ℝ) * (10000 * C_delta * (r : ℝ) ^ 8) := by
        have : 0 ≤ C_delta * (r : ℝ) ^ 8 := by positivity
        linarith
      _ ≤ (1 / 100 : ℝ) * (C0 * (r : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC0_ge_Cd (pow_nonneg hr0 8)) (by norm_num)
      _ ≤ (1 / 100 : ℝ) * n := mul_le_mul_of_nonneg_left hn_ge_C0r8 (by norm_num)
  have hA_ge : (1 / 10 : ℝ) ≤ ∑ i, residueMoment r (p i) := by
    have hu := uniform_interiorMoment_ge hr
    have he1 := (abs_le.mp hEw_diff).1
    have hprod := residueMoment_prod_le hr' univ p (fun i _ => hp i)
    change residueMoment r P ≤ ∑ i, residueMoment r (p i) at hprod
    linarith
  obtain ⟨iStar, hiStar⟩ := residueLoss_localizes hr' p hp hA_ge hW_small
  refine ⟨iStar, ?_⟩
  have hτ_le : (∑ i ∈ univ.erase iStar, interiorMass r (p i)) ≤
      2 * (r : ℝ) * (∑ i ∈ univ.erase iStar, residueMoment r (p i)) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => interiorMass_le_residueMoment hr' (hp i)
  refine hτ_le.trans ?_
  calc
    2 * (r : ℝ) * (∑ i ∈ univ.erase iStar, residueMoment r (p i))
        ≤ 2 * (r : ℝ) * (14 * residueLoss r p) :=
      mul_le_mul_of_nonneg_left hiStar (by positivity)
    _ ≤ 2 * (r : ℝ) * (14 * (C_W * (r : ℝ) ^ 3 / Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_bound (by norm_num)) (by positivity)
    _ = 28 * C_W * (r : ℝ) ^ 4 / Real.sqrt n := by ring
    _ ≤ 1 / 4 := by
      rw [div_le_iff₀ hsqrt_n_pos]
      calc
        28 * C_W * (r : ℝ) ^ 4 ≤ (1 / 4 : ℝ) * (10000 * C_W * (r : ℝ) ^ 4) := by
          have : 0 ≤ C_W * (r : ℝ) ^ 4 := by positivity
          linarith
        _ ≤ (1 / 4 : ℝ) * (Real.sqrt C0 * (r : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtC0_ge_CW (pow_nonneg hr0 4)) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hsqrt_n_ge (by norm_num)

end BoundedSumEntropy
