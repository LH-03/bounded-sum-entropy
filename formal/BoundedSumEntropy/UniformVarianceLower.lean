import BoundedSumEntropy.LowFrequencyReflection
import BoundedSumEntropy.FourierSmoothing
import BoundedSumEntropy.RoundingVariance

/-!
# Uniform lower bound on the variance deficit (Lemma 6.2)

This file formalizes Lemma 6.2 (equation (23)) of the paper:
for any input tuple with `H(S) ≥ log Z_{n,r}`,
`A + 2 * √(V * v_r) ≥ c_r + v_r - C * n^{-1/40}`
uniformly in `r ≥ 2` and `n ≥ 2`.
-/

noncomputable section

open Finset Polynomial Complex MeasureTheory
open scoped BigOperators Polynomial ComplexConjugate Real

namespace BoundedSumEntropy

/-- `c_r = (1 - 1/r) / 4`. -/
def targetCR (r : ℕ) : ℝ := (1 - 1 / (r : ℝ)) / 4

/-- `v_r = (r - 1)(r - 2) / (12 r^2)`. -/
def targetVR (r : ℕ) : ℝ := ((r : ℝ) - 1) * ((r : ℝ) - 2) / (12 * (r : ℝ) ^ 2)

/-- `e_r = (1 - 1/r^2) / 6`. -/
def targetER (r : ℕ) : ℝ := (1 - 1 / (r : ℝ) ^ 2) / 6

theorem targetCR_sub_targetVR {r : ℕ} (hr : 1 ≤ r) :
    targetCR r - targetVR r = targetER r := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  unfold targetCR targetVR targetER
  field_simp [hr0]
  ring

theorem targetVR_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ targetVR r := by
  unfold targetVR
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have h2 : 0 ≤ (r : ℝ) - 2 := by linarith
  positivity

theorem targetVR_le_one_twelfth {r : ℕ} (hr : 2 ≤ r) : targetVR r ≤ 1 / 12 := by
  unfold targetVR
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem targetCR_add_targetVR_le {r : ℕ} (hr : 2 ≤ r) : targetCR r + targetVR r ≤ 1 / 3 := by
  have h1 : targetCR r ≤ 1 / 4 := by
    unfold targetCR
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have h2 := targetVR_le_one_twelfth hr
  linarith

/-! ### Part 1: Discrete sawtooth `h_r` and Case 1 (`r ≤ 2 M`) -/

/-- Discrete centered residue sawtooth `h_r(j) = 0` if `j = 0`, else `j/r - 1/2`. -/
def discSawtooth (r : ℕ) (j : Fin r) : ℝ :=
  if j.val = 0 then 0 else (j.val : ℝ) / (r : ℝ) - 1 / 2

theorem discSawtooth_abs_le (r : ℕ) (j : Fin r) : |discSawtooth r j| ≤ 1 / 2 := by
  unfold discSawtooth
  split_ifs with h
  · norm_num
  · have hr0 : (0 : ℝ) < r := by
      have : 0 < r := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j)
      positivity
    have hj0 : 0 ≤ (j.val : ℝ) / r := by positivity
    have hj1 : (j.val : ℝ) / r ≤ 1 := (div_le_one hr0).mpr (by exact_mod_cast j.isLt.le)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem discSawtooth_sq_avg {r : ℕ} (hr : 1 ≤ r) :
    (1 / (r : ℝ)) * ∑ j : Fin r, discSawtooth r j ^ 2 = targetVR r := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hsum_nat (m : ℕ) :
      (∑ j ∈ range m, ((j : ℝ) ^ 2)) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum_lin (m : ℕ) :
      (∑ j ∈ range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold discSawtooth
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = 0 then (0 : ℝ) else (j : ℝ) / r - 1 / 2) ^ 2)]
  have hrewrite :
      ∑ j ∈ range r, (if j = 0 then (0 : ℝ) else (j : ℝ) / r - 1 / 2) ^ 2 =
        (∑ j ∈ range r, ((j : ℝ) / r - 1 / 2) ^ 2) - 1 / 4 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [sum_range_succ', sum_range_succ']
    simp only [ite_true, zero_pow (by norm_num : 2 ≠ 0), Nat.cast_zero, zero_div, zero_sub]
    have hcongr : ∀ k ∈ range r',
        (if k + 1 = 0 then (0 : ℝ) else ((k + 1 : ℕ) : ℝ) / (r' + 1 : ℕ) - 1 / 2) ^ 2 =
          (((k + 1 : ℕ) : ℝ) / (r' + 1 : ℕ) - 1 / 2) ^ 2 := fun _ _ => by simp
    rw [sum_congr rfl hcongr]; ring
  rw [hrewrite]
  have hexp : ∑ j ∈ range r, ((j : ℝ) / r - 1 / 2) ^ 2 =
      (1 / (r : ℝ) ^ 2) * (∑ j ∈ range r, (j : ℝ) ^ 2) -
        (1 / (r : ℝ)) * (∑ j ∈ range r, (j : ℝ)) + (r : ℝ) / 4 := by
    have h1 : ∀ j ∈ range r, ((j : ℝ) / r - 1 / 2) ^ 2 =
        (1 / (r : ℝ) ^ 2) * (j : ℝ) ^ 2 - (1 / (r : ℝ)) * (j : ℝ) + 1 / 4 := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul]; ring
  rw [hexp, hsum_nat, hsum_lin]
  unfold targetVR; field_simp [hr0]; ring

theorem discSawtooth_sum_zero {r : ℕ} (hr : 1 ≤ r) :
    ∑ j : Fin r, discSawtooth r j = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  unfold discSawtooth
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then (0 : ℝ) else (j : ℝ) / r - 1 / 2)]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [sum_range_succ']
  simp only [ite_true, add_zero]
  have hcongr : ∀ k ∈ range r',
      (if k + 1 = 0 then (0 : ℝ) else ((k + 1 : ℕ) : ℝ) / (r' + 1 : ℕ) - 1 / 2) =
        ((k + 1 : ℕ) : ℝ) / (r' + 1 : ℕ) - 1 / 2 := fun _ _ => by simp
  rw [sum_congr rfl hcongr]
  have hsum_lin (m : ℕ) : (∑ k ∈ range m, ((k + 1 : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, ← sum_div, hsum_lin, sum_const, card_range, nsmul_eq_mul]
  push_cast; field_simp [hr0]; ring

private theorem scaledMean_reflectMean_prod {m r : ℕ} [NeZero r] (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    scaledMean r (∏ i, reflectMean r (p i)) = ((m + 1 : ℕ) : ℝ) / 2 := by
  have hrm : ∀ i, IsLaw r (reflectMean r (p i)) := fun i => (hp i).reflectMean
  have hmul : ∀ (s : Finset (Fin (m + 1))),
      scaledMean r (∏ i ∈ s, reflectMean r (p i)) = (s.card : ℝ) / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [scaledMean, polynomialScore_range _ (by simp : (1 : ℝ[X]).natDegree ≤ 0)]
    | insert a s ha ih =>
      rw [prod_insert ha, scaledMean_mul (hrm a) (IsLaw.prod (fun j _ => hrm j)), ih,
        card_insert_of_notMem ha, scaledMean_reflectMean hr (hp a)]
      push_cast; ring
  simpa using hmul univ

private theorem reflected_grid_rounding_expansion {m r : ℕ} [NeZero r] (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    let tildeP := ∏ i, reflectMean r (p i)
    let w := rowMass (gridRows (m + 1) r tildeP)
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    (1 - w ⟨0, hr⟩) / 4 + ∑ j : Fin r, w j * discSawtooth r j ^ 2 ≤
      totalResidueMoment r p +
        2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩) tildeP := by
  intro tildeP w n
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hrm : ∀ i, IsLaw r (reflectMean r (p i)) := fun i => (hp i).reflectMean
  have hsym : ∀ i, (reflectMean r (p i)).reflect r = reflectMean r (p i) :=
    fun i => reflectMean_symmetric r (p i)
  have hP : IsLaw ((m + 1) * r) tildeP := by simpa using IsLaw.prod (s := univ) (fun i _ => hrm i)
  have hnn : 0 ≤ polynomialScore (gridQuadratic m r) tildeP :=
    symmetric_rounding_variance_deficit hr (fun i => reflectMean r (p i)) hrm hsym
  have hpt (s : ℕ) :
      gridQuadratic m r s =
        (n / 4 - ((s : ℝ) / r - n / 2) ^ 2) +
          2 * (((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩) -
          (if s % r = 0 then (0 : ℝ) else 1 / 4) -
          discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩ ^ 2 := by
    have hdiv_mod : (s : ℝ) / r = ((s / r : ℕ) : ℝ) + ((s % r : ℕ) : ℝ) / r := by
      have h := Nat.div_add_mod s r
      have h' : (s : ℝ) = ((s / r : ℕ) : ℝ) * (r : ℝ) + ((s % r : ℕ) : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h; push_cast at this; linarith
      rw [h']; field_simp [hr0]
    unfold gridQuadratic centeredQuadratic discSawtooth
    dsimp only [n]
    by_cases h0 : s % r = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, hdiv_mod, h0, Nat.cast_zero, zero_div, add_zero]
      ring
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, hdiv_mod]; push_cast; ring
  have hmean_tilde : scaledMean r tildeP = n / 2 := scaledMean_reflectMean_prod hr p hp
  have hA_eq : polynomialScore (fun s => n / 4 - ((s : ℝ) / r - n / 2) ^ 2) tildeP =
      totalResidueMoment r p := by
    rw [polynomialScore_range _ hP.degree_le]
    have hsplit : ∑ s ∈ range ((m + 1) * r + 1), tildeP.coeff s * (n / 4 - ((s : ℝ) / r - n / 2) ^ 2) =
        n / 4 - scaledVariance r tildeP := by
      unfold scaledVariance
      rw [polynomialScore_range _ hP.degree_le, hmean_tilde]
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hP.sum_coeff, one_mul]
    rw [hsplit, scaledVariance_prod univ (fun i => reflectMean r (p i)) (fun i _ => hrm i)]
    have heach (i : Fin (m + 1)) : 1 / 4 - scaledVariance r (reflectMean r (p i)) = residueMoment r (p i) := by
      have h1 := singleton_variance_deficit hr (hrm i)
      rw [scaledMean_reflectMean hr (hp i), sub_self, zero_pow (by norm_num), add_zero] at h1
      have h2 : residueMoment r (reflectMean r (p i)) = residueMoment r (p i) := by
        rw [residueMoment_singleton hr (hrm i), residueMoment_singleton hr (hp i),
          polynomialScore_range _ (hrm i).degree_le, polynomialScore_range _ (hp i).degree_le]
        have href : ∑ k ∈ range (r + 1), ((p i).reflect r).coeff k * interiorMoment ((k : ℝ) / r) =
            ∑ k ∈ range (r + 1), (p i).coeff k * interiorMoment ((k : ℝ) / r) := by
          rw [← sum_range_reflect (fun k => (p i).coeff k * interiorMoment ((k : ℝ) / r)) (r + 1)]
          apply sum_congr rfl; intro k hk
          have hk' : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
          rw [coeff_reflect, revAt_le hk', show r + 1 - 1 - k = r - k by omega]
          congr 1; unfold interiorMoment; rw [Nat.cast_sub hk']; field_simp [hr0]; ring
        have hexp : ∀ k ∈ range (r + 1), (reflectMean r (p i)).coeff k * interiorMoment ((k : ℝ) / r) =
            (1 / 2 : ℝ) * ((p i).coeff k * interiorMoment ((k : ℝ) / r)) +
              (1 / 2 : ℝ) * (((p i).reflect r).coeff k * interiorMoment ((k : ℝ) / r)) := by
          intro k _; simp only [reflectMean, coeff_C_mul, coeff_add]; ring
        rw [sum_congr rfl hexp, sum_add_distrib, ← mul_sum, ← mul_sum, href]; ring
      linarith
    have hsum : ∑ i : Fin (m + 1), (1 / 4 - scaledVariance r (reflectMean r (p i))) =
        totalResidueMoment r p := by
      unfold totalResidueMoment; exact sum_congr rfl (fun i _ => heach i)
    rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul] at hsum
    have : ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) = n / 4 := by dsimp [n]; ring
    linarith
  have hmod_score (f : Fin r → ℝ) :
      polynomialScore (fun s => f ⟨s % r, Nat.mod_lt s hr⟩) tildeP = ∑ j : Fin r, w j * f j := by
    rw [polynomialScore_range _ hP.degree_le]
    have hzero : ∀ s, (m + 1) * r < s → tildeP.coeff s * f ⟨s % r, Nat.mod_lt s hr⟩ = 0 := by
      intro s hs; rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hs), zero_mul]
    rw [← rowSum_eq_range (m := m) hr (fun s => tildeP.coeff s * f ⟨s % r, Nat.mod_lt s hr⟩) hzero]
    apply sum_congr rfl; intro j _
    have hfin (q : Fin (m + 2)) : (⟨(q.val * r + j.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = j :=
      Fin.ext (by dsimp only; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt])
    simp_rw [hfin, ← sum_mul]; rfl
  have hscore_eq : polynomialScore (gridQuadratic m r) tildeP =
      totalResidueMoment r p +
        2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩) tildeP -
        (1 - w ⟨0, hr⟩) / 4 - ∑ j : Fin r, w j * discSawtooth r j ^ 2 := by
    rw [polynomialScore_range _ hP.degree_le]
    have hcongr : ∀ s ∈ range ((m + 1) * r + 1),
        tildeP.coeff s * gridQuadratic m r s =
          tildeP.coeff s * (n / 4 - ((s : ℝ) / r - n / 2) ^ 2) +
            2 * (tildeP.coeff s * (((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩)) -
            tildeP.coeff s * (if s % r = 0 then (0 : ℝ) else 1 / 4) -
            tildeP.coeff s * discSawtooth r ⟨s % r, Nat.mod_lt s hr⟩ ^ 2 := by
      intro s _; rw [hpt s]; ring
    rw [sum_congr rfl hcongr, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← polynomialScore_range _ hP.degree_le, ← polynomialScore_range _ hP.degree_le,
      ← polynomialScore_range _ hP.degree_le, ← polynomialScore_range _ hP.degree_le, hA_eq]
    have h1 := hmod_score (fun j => if j.val = 0 then (0 : ℝ) else 1 / 4)
    have h2 := hmod_score (fun j => discSawtooth r j ^ 2)
    have h1' : (∑ j : Fin r, w j * (if j.val = 0 then (0 : ℝ) else 1 / 4)) = (1 - w ⟨0, hr⟩) / 4 := by
      have hsplit : ∀ j : Fin r, w j * (if j.val = 0 then (0 : ℝ) else 1 / 4) =
          w j * (1 / 4) - (if j = ⟨0, hr⟩ then w j * (1 / 4) else 0) := by
        intro j
        by_cases hj : j = ⟨0, hr⟩
        · subst hj; simp
        · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
          rw [ite_eq_right hjv, ite_eq_right hj]; ring
      rw [sum_congr rfl (fun j _ => hsplit j), sum_sub_distrib, ← sum_mul, gridRows_sum hr hP, one_mul,
        sum_ite_eq' univ ⟨0, hr⟩ (fun j => w j * (1 / 4)), ite_eq_left (mem_univ _)]; ring
    rw [h1, h1', h2]
  linarith

private theorem tildeP_rowMass_sub_uniform_le {m r : ℕ} [NeZero r] (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (j : Fin r) :
    |rowMass (gridRows (m + 1) r (∏ i, reflectMean r (p i))) j - 1 / (r : ℝ)| ≤
      2 * totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) := by
  let P := ∏ i, p i
  let tildeP := ∏ i, reflectMean r (p i)
  have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have htildeP : IsLaw ((m + 1) * r) tildeP := by
    simpa using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
  let z : ZMod r := ZMod.finEquiv r j
  have hrow : residueLaw r tildeP z = rowMass (gridRows (m + 1) r tildeP) j := by
    have h := residueLaw_eq_rows (m := m) (r := r) htildeP z
    simp only [z, RingEquiv.symm_apply_apply] at h; exact h
  rw [← hrow]
  let d : ZMod r → ℂ := fun x => ((residueLaw r tildeP x - 1 / (r : ℝ) : ℝ) : ℂ)
  rw [show |residueLaw r tildeP z - 1 / (r : ℝ)| = ‖d z‖ by dsimp [d]; rw [Complex.norm_real, Real.norm_eq_abs]]
  refine norm_le_residueFourier_sup d (2 * δ) (fun k => ?_) z
  by_cases hk : k = 0
  · subst hk
    have hzero : residueFourier d 0 = 0 := by
      rw [residueFourier_zero]
      simp only [d, Complex.ofReal_sub, sum_sub_distrib, ← Complex.ofReal_sum,
        residueLaw_sum htildeP, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast; field_simp [hr0]; ring
    rw [hzero, norm_zero]
    exact mul_nonneg (by norm_num) (totalVariation_nonneg _ _)
  ·
    have hsub : residueFourier d k = residueChar k tildeP := by
      have hd : d = fun x => (residueLaw r tildeP x : ℂ) - ((1 / (r : ℝ) : ℝ) : ℂ) := by
        funext x; simp [d]
      rw [hd, residueFourier_sub]
      have hu : residueFourier (fun _ : ZMod r => ((1 / (r : ℝ) : ℝ) : ℂ)) k = 0 := by
        simpa [residueUniform] using residueFourier_uniform (r := r) k hk
      rw [hu, sub_zero, ← residueChar_eq_fourier]
    rw [hsub]
    calc
      ‖residueChar k tildeP‖ ≤ ‖residueChar k P‖ :=
        norm_residueChar_product_reflectMean_le k p (fun i => (hp i).degree_le)
      _ = ‖residueFourier (fun x => (residueLaw r P x : ℂ)) k‖ := by rw [residueChar_eq_fourier]
      _ ≤ 2 * totalVariation (residueLaw r P) (residueUniform r) := residueFourier_nonzero_tv _ k hk
      _ = 2 * δ := by rw [residueLaw_totalVariation hP]

/-- Case 1 of Lemma 6.2: `r ≤ 2 * M`. -/
private theorem uniform_variance_lower_small_r {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i))
    (hr_small : r ≤ 2 * Nat.floor (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 20))) :
    targetCR r + targetVR r - (10 ^ 8 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 40)) ≤
      totalResidueMoment r p + 2 * Real.sqrt (betweenRowVariance m r (∏ i, p i) * targetVR r) := by
  let P := ∏ i, p i
  let tildeP := ∏ i, reflectMean r (p i)
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℕ := Nat.floor (n ^ ((3 : ℝ) / 20))
  let w_tilde := rowMass (gridRows (m + 1) r tildeP)
  let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
  let V := betweenRowVariance m r P
  have hr' : 0 < r := by omega
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hn_pos : 0 < n := by linarith
  have htildeP : IsLaw ((m + 1) * r) tildeP := by
    simpa using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  obtain ⟨_, hδ_le, _, _, _, _⟩ := candidate_budget_consequences hm hr p hp hH
  have hrhs_lower : targetCR r + targetVR r - ((r : ℝ) + 1) * δ / 2 ≤
      (1 - w_tilde ⟨0, hr'⟩) / 4 + ∑ j : Fin r, w_tilde j * discSawtooth r j ^ 2 := by
    have h0 := (abs_le.mp (tildeP_rowMass_sub_uniform_le hr' p hp ⟨0, hr'⟩)).2
    have hc_le : targetCR r - δ / 2 ≤ (1 - w_tilde ⟨0, hr'⟩) / 4 := by unfold targetCR; linarith
    have hv_le : targetVR r - (r : ℝ) * δ / 2 ≤ ∑ j : Fin r, w_tilde j * discSawtooth r j ^ 2 := by
      rw [← discSawtooth_sq_avg (by omega : 1 ≤ r), mul_sum]
      have hdiff : ∑ j : Fin r, (1 / (r : ℝ) - w_tilde j) * discSawtooth r j ^ 2 ≤ (r : ℝ) * δ / 2 := by
        calc
          ∑ j : Fin r, (1 / (r : ℝ) - w_tilde j) * discSawtooth r j ^ 2
            ≤ ∑ j : Fin r, (2 * δ) * (1 / 4) := by
              apply sum_le_sum; intro j _
              have hj1 : 1 / (r : ℝ) - w_tilde j ≤ 2 * δ := by
                have := (abs_le.mp (tildeP_rowMass_sub_uniform_le hr' p hp j)).1; linarith
              have hj2 : discSawtooth r j ^ 2 ≤ 1 / 4 := by
                have := discSawtooth_abs_le r j
                nlinarith [sq_abs (discSawtooth r j), abs_nonneg (discSawtooth r j)]
              exact mul_le_mul hj1 hj2 (sq_nonneg _) (by have := totalVariation_nonneg (rowMass (gridRows (m + 1) r P)) (uniformMass r); linarith)
          _ = (r : ℝ) * δ / 2 := by rw [sum_const, card_fin, nsmul_eq_mul]; ring
      have hsub : (∑ j : Fin r, 1 / (r : ℝ) * discSawtooth r j ^ 2) -
          (∑ j : Fin r, w_tilde j * discSawtooth r j ^ 2) =
          ∑ j : Fin r, (1 / (r : ℝ) - w_tilde j) * discSawtooth r j ^ 2 := by
        rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
      linarith
    linarith
  let hhat (k : ZMod r) : ℂ :=
    (1 / (r : ℂ)) * ∑ j : Fin r, (discSawtooth r j : ℂ) * ZMod.stdAddChar (-(k * (j.val : ZMod r)))
  have hhat0 : hhat 0 = 0 := by
    dsimp [hhat]
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
      discSawtooth_sum_zero (by omega : 1 ≤ r), Complex.ofReal_zero, mul_zero]
  have hinv (j : Fin r) :
      (discSawtooth r j : ℂ) = ∑ k : ZMod r, hhat k * ZMod.stdAddChar (k * (j.val : ZMod r)) := by
    dsimp [hhat]
    simp_rw [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
    have hinner (i : Fin r) :
        ∑ k : ZMod r, (discSawtooth r i : ℂ) *
          (ZMod.stdAddChar (-(k * (i.val : ZMod r))) * ZMod.stdAddChar (k * (j.val : ZMod r))) =
        if i = j then (r : ℂ) * (discSawtooth r i : ℂ) else 0 := by
      rw [← mul_sum]
      have hchar (k : ZMod r) :
          ZMod.stdAddChar (-(k * (i.val : ZMod r))) * ZMod.stdAddChar (k * (j.val : ZMod r)) =
            ZMod.stdAddChar (k * ((j.val : ZMod r) - (i.val : ZMod r))) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar]
      rw [residue_char_sum]
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · have hne : (j.val : ZMod r) - (i.val : ZMod r) ≠ 0 := by
          intro hsub
          have heq : (j.val : ZMod r) = (i.val : ZMod r) := sub_eq_zero.mp hsub
          have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt] at hval
          exact hij (Fin.ext hval.symm)
        rw [ite_eq_right hne, ite_eq_right hij, mul_zero]
    simp_rw [mul_assoc, hinner]
    rw [sum_ite_eq' univ j (fun i => (r : ℂ) * (discSawtooth r i : ℂ)), ite_eq_left (mem_univ j)]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    field_simp [hrC]
  have hparseval : ∑ k : ZMod r, ‖hhat k‖ ^ 2 = targetVR r := by
    have hC : ((∑ k : ZMod r, ‖hhat k‖ ^ 2 : ℝ) : ℂ) = (targetVR r : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm (k : ZMod r) : ((‖hhat k‖ ^ 2 : ℝ) : ℂ) = hhat k * conj (hhat k) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      simp_rw [hterm]
      have hconj (k : ZMod r) : conj (hhat k) =
          (1 / (r : ℂ)) * ∑ j : Fin r, (discSawtooth r j : ℂ) * ZMod.stdAddChar (k * (j.val : ZMod r)) := by
        dsimp [hhat]
        simp only [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, Complex.conj_ofReal]
        congr 1; apply sum_congr rfl; intro j _; congr 1
        rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
          starRingEnd_self_apply]
      simp_rw [hconj, mul_comm (hhat _), mul_assoc, ← mul_sum, sum_mul]
      rw [sum_comm]
      have hcollapse (j : Fin r) :
          ∑ k : ZMod r, (discSawtooth r j : ℂ) * (ZMod.stdAddChar (k * (j.val : ZMod r)) * hhat k) =
            (discSawtooth r j : ℂ) * (discSawtooth r j : ℂ) := by
        rw [← mul_sum]; congr 1
        simp_rw [mul_comm (ZMod.stdAddChar _)]
        exact (hinv j).symm
      simp_rw [mul_assoc, hcollapse]
      rw [← discSawtooth_sq_avg (by omega : 1 ≤ r)]; push_cast; simp only [sq]
    exact Complex.ofReal_injective hC
  let rep : Fin (r - 1) → ℤ := fun a =>
    if 2 * (a.val + 1) ≤ r then ((a.val + 1 : ℕ) : ℤ) else ((a.val + 1 : ℕ) : ℤ) - (r : ℤ)
  have hrep_mod (a : Fin (r - 1)) : (rep a : ZMod r) = ((a.val + 1 : ℕ) : ZMod r) := by
    dsimp [rep]; split_ifs
    · push_cast; rfl
    · push_cast; simp
  have hrep_inj : Function.Injective rep := by
    intro a b hab
    have h1 : ((a.val + 1 : ℕ) : ZMod r) = ((b.val + 1 : ℕ) : ZMod r) := by
      rw [← hrep_mod a, ← hrep_mod b, hab]
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    exact Fin.ext (by omega)
  let K : Finset ℤ := univ.image rep
  have hK_card : K.card ≤ 2 * M := by
    have h1 : K.card = r - 1 := by rw [card_image_of_injective _ hrep_inj, card_fin]
    dsimp [M, n] at *; omega
  have hK_nz : ∀ k ∈ K, (k : ZMod r) ≠ 0 := by
    intro k hk; obtain ⟨a, _, rfl⟩ := mem_image.mp hk; rw [hrep_mod]; intro h0
    have h1 := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1; omega
  have hK_abs : ∀ k ∈ K, |(k : ℝ)| ≤ 2 * (M : ℝ) := by
    intro k hk; obtain ⟨a, _, rfl⟩ := mem_image.mp hk
    have hrM : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hr_small
    dsimp [rep]
    split_ifs with h
    · push_cast; rw [abs_of_nonneg (by positivity)]
      have h1 : 2 * ((a.val : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast h
      have h2 : (0 : ℝ) ≤ (a.val : ℝ) + 1 := by positivity
      linarith
    · push_cast
      have hlt : (a.val : ℝ) + 1 < (r : ℝ) := by exact_mod_cast (show a.val + 1 < r by omega)
      rw [abs_of_neg (by linarith)]
      have hgt : (r : ℝ) < 2 * ((a.val : ℝ) + 1) := by exact_mod_cast (show r < 2 * (a.val + 1) by omega)
      linarith
  have hK_inj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, (k₁ : ZMod r) = (k₂ : ZMod r) → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hk₁; obtain ⟨b, _, rfl⟩ := mem_image.mp hk₂
    rw [hrep_mod, hrep_mod] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact congrArg rep (Fin.ext (by omega))
  have hcross_eq :
      ((polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩) tildeP : ℝ) : ℂ) =
        ∑ k ∈ K, hhat (k : ZMod r) * centeredResidueMoment (k : ZMod r) tildeP := by
    have hmean_tilde : scaledMean r tildeP = n / 2 := scaledMean_reflectMean_prod hr' p hp
    have hsum_K : ∀ s : ℕ, (discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩ : ℂ) =
        ∑ k ∈ K, hhat (k : ZMod r) * ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r)) := by
      intro s; rw [hinv ⟨s % r, Nat.mod_lt s hr'⟩]
      have hmod_z : (((s % r : ℕ) : ZMod r)) = (s : ZMod r) := by
        rw [← Nat.div_add_mod s r]; conv_rhs => rw [← Nat.div_add_mod s r]
        push_cast; simp
      simp_rw [hmod_z]
      have himg : K.image (fun k : ℤ => (k : ZMod r)) = univ.erase (0 : ZMod r) := by
        ext c; simp only [mem_image, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hK_nz k hk
        · intro hc
          have hval_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc (by rw [← ZMod.natCast_zmod_val c, h]; simp))
          have hval_lt : c.val - 1 < r - 1 := by have := c.val_lt; omega
          refine ⟨rep ⟨c.val - 1, hval_lt⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
          rw [hrep_mod, show c.val - 1 + 1 = c.val by omega, ZMod.natCast_zmod_val]
      have hinj_on : Set.InjOn (fun k : ℤ => (k : ZMod r)) (K : Set ℤ) :=
        fun k₁ hk₁ k₂ hk₂ h => hK_inj k₁ (mem_coe.mp hk₁) k₂ (mem_coe.mp hk₂) h
      rw [← sum_image hinj_on (f := fun c : ZMod r => hhat c * ZMod.stdAddChar (c * (s : ZMod r))),
        himg, ← add_sum_erase univ _ (mem_univ (0 : ZMod r)), hhat0, zero_mul, zero_add]
    rw [polynomialScore_range _ htildeP.degree_le, Complex.ofReal_sum]
    have hexp_s (s : ℕ) :
        ((tildeP.coeff s * (((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩) : ℝ) : ℂ) =
          ∑ k ∈ K, hhat (k : ZMod r) *
            (((tildeP.coeff s * ((s : ℝ) / r - scaledMean r tildeP) : ℝ) : ℂ) *
              ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r))) := by
      rw [hmean_tilde, Complex.ofReal_mul, Complex.ofReal_mul, hsum_K s, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _; push_cast; ring
    rw [sum_congr rfl (fun s _ => hexp_s s), sum_comm]
    apply sum_congr rfl; intro k _
    rw [← mul_sum, centeredResidueMoment_range _ htildeP.degree_le]
  have hhat_K_sq : ∑ k ∈ K, ‖hhat (k : ZMod r)‖ ^ 2 ≤ targetVR r := by
    rw [← hparseval]
    have hinj_on : Set.InjOn (fun k : ℤ => (k : ZMod r)) (K : Set ℤ) :=
      fun k₁ hk₁ k₂ hk₂ h => hK_inj k₁ (mem_coe.mp hk₁) k₂ (mem_coe.mp hk₂) h
    rw [← sum_image hinj_on (f := fun c : ZMod r => ‖hhat c‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hcross_upper :
      polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩) tildeP ≤
        Real.sqrt (V * targetVR r) + (10 ^ 8 : ℝ) / 3 * n ^ (-(1 : ℝ) / 40) := by
    have hnorm : polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩) tildeP ≤
        ‖∑ k ∈ K, hhat (k : ZMod r) * centeredResidueMoment (k : ZMod r) tildeP‖ := by
      rw [← hcross_eq, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    have hcs1 : ‖∑ k ∈ K, hhat (k : ZMod r) * centeredResidueMoment (k : ZMod r) tildeP‖ ≤
        ∑ k ∈ K, ‖hhat (k : ZMod r)‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖ := by
      refine (norm_sum_le _ _).trans_eq ?_; simp only [norm_mul]
    have hcs2 := sum_mul_sq_le_sq_mul_sq K
      (fun k => ‖hhat (k : ZMod r)‖) (fun k => ‖centeredResidueMoment (k : ZMod r) tildeP‖)
    have hcs_sqrt : ∑ k ∈ K, ‖hhat (k : ZMod r)‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖ ≤
        Real.sqrt (targetVR r) * Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) := by
      have h1 : (∑ k ∈ K, ‖hhat (k : ZMod r)‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖) ^ 2 ≤
          (Real.sqrt (targetVR r) * Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (targetVR_nonneg hr), Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
        exact hcs2.trans (mul_le_mul_of_nonneg_right hhat_K_sq (sum_nonneg (fun _ _ => sq_nonneg _)))
      have hnn1 : 0 ≤ ∑ k ∈ K, ‖hhat (k : ZMod r)‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖ :=
        sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hnn2 : 0 ≤ Real.sqrt (targetVR r) * Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) :=
        by positivity
      nlinarith [sq_nonneg ((∑ k ∈ K, ‖hhat (k : ZMod r)‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖) -
        Real.sqrt (targetVR r) * Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2))]
    have h61 := low_frequency_reflection hm hr p hp hH K hK_card hK_nz hK_abs hK_inj
    have hv_le : Real.sqrt (targetVR r) ≤ 1 / 3 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, (targetVR_le_one_twelfth hr).trans (by norm_num)⟩
    have hV_nn : 0 ≤ V := by
      unfold V betweenRowVariance massVariance
      have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
      exact sum_nonneg (fun _ _ => mul_nonneg (rowMass_nonneg (fun _ _ => hP.nonneg _) _) (sq_nonneg _))
    calc
      polynomialScore (fun s => ((s : ℝ) / r - n / 2) * discSawtooth r ⟨s % r, Nat.mod_lt s hr'⟩) tildeP
        ≤ Real.sqrt (targetVR r) * Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) :=
          hnorm.trans (hcs1.trans hcs_sqrt)
      _ ≤ Real.sqrt (targetVR r) * (Real.sqrt V + (10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) :=
          mul_le_mul_of_nonneg_left h61 (Real.sqrt_nonneg _)
      _ = Real.sqrt (V * targetVR r) + Real.sqrt (targetVR r) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) := by
          rw [mul_add, Real.sqrt_mul hV_nn, mul_comm (Real.sqrt V)]
      _ ≤ Real.sqrt (V * targetVR r) + (1 / 3 : ℝ) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hv_le (by positivity)) _
      _ = Real.sqrt (V * targetVR r) + (10 ^ 8 : ℝ) / 3 * n ^ (-(1 : ℝ) / 40) := by ring
  have hr_err : ((r : ℝ) + 1) * δ / 2 ≤ 1000 * n ^ (-(1 : ℝ) / 40) := by
    have hM_le : (M : ℝ) ≤ n ^ ((3 : ℝ) / 20) := Nat.floor_le (by positivity)
    have hr_le : (r : ℝ) + 1 ≤ 3 * n ^ ((3 : ℝ) / 20) := by
      have h1 : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hr_small
      have h2 : (1 : ℝ) ≤ n ^ ((3 : ℝ) / 20) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hδ_nn : 0 ≤ δ := totalVariation_nonneg _ _
    have h1 : ((r : ℝ) + 1) * δ ≤ (3 * n ^ ((3 : ℝ) / 20)) * (203 / Real.sqrt n) :=
      mul_le_mul hr_le hδ_le hδ_nn (by positivity)
    have h2 : (3 * n ^ ((3 : ℝ) / 20)) * (203 / Real.sqrt n) = 609 * n ^ (-(7 : ℝ) / 20) := by
      have hsq : 203 / Real.sqrt n = 203 * n ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      rw [hsq]
      have hadd : n ^ ((3 : ℝ) / 20) * n ^ (-(1 / 2 : ℝ)) = n ^ (-(7 : ℝ) / 20) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith [show (3 * n ^ ((3 : ℝ) / 20)) * (203 * n ^ (-(1 / 2 : ℝ))) =
        609 * (n ^ ((3 : ℝ) / 20) * n ^ (-(1 / 2 : ℝ))) by ring]
    have h3 : n ^ (-(7 : ℝ) / 20) ≤ n ^ (-(1 : ℝ) / 40) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : (0 : ℝ) ≤ n ^ (-(1 : ℝ) / 40) := by positivity
    linarith [h1.trans_eq h2, mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 609)]
  have hround := reflected_grid_rounding_expansion hr' p hp
  have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
  linarith

/-! ### Part 2: Orbit decomposition and Case 2 (`r > 2 M`) -/

/-- Radius `b(x) = min(x, r - x) / r ∈ [0, 1/2]` of a grid point `x ∈ {0, ..., r}`. -/
def gridRadius (r : ℕ) (x : Fin (r + 1)) : ℝ :=
  ((min x.val (r - x.val) : ℕ) : ℝ) / (r : ℝ)

theorem gridRadius_bounds {r : ℕ} (hr : 0 < r) (x : Fin (r + 1)) :
    0 ≤ gridRadius r x ∧ gridRadius r x ≤ 1 / 2 := by
  unfold gridRadius
  have hr_pos : (0 : ℝ) < r := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hr_pos]
  have hmin : 2 * min x.val (r - x.val) ≤ r := by omega
  have hmin' : (2 : ℝ) * ((min x.val (r - x.val) : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmin
  linarith

private theorem signMean_nil (f : ℝ → ℝ) : signMean [] f = f 0 := by
  simp [signMean, signValues]

private theorem signMean_mono (w : List ℝ) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) :
    signMean w f ≤ signMean w g := by
  induction w generalizing f g with
  | nil => rw [signMean_nil, signMean_nil]; exact h 0
  | cons a w ih =>
    rw [signMean_cons, signMean_cons]
    have h1 := ih (f := fun z => f (z + a)) (g := fun z => g (z + a)) (fun z => h _)
    have h2 := ih (f := fun z => f (z - a)) (g := fun z => g (z - a)) (fun z => h _)
    linarith

private theorem orbitPoly_isLaw {r : ℕ} (x : Fin (r + 1)) : IsLaw r (orbitPoly x) := by
  unfold orbitPoly
  refine IsLaw.reflectMean ⟨?_, ?_, ?_⟩
  · rw [natDegree_X_pow]; exact Nat.le_of_lt_succ x.isLt
  · intro k; rw [coeff_X_pow]; split_ifs <;> norm_num
  · simp

private theorem list_prod_orbitPoly_isLaw {r : ℕ} (l : List (Fin (r + 1))) :
    IsLaw (l.length * r) (l.map orbitPoly).prod := by
  induction l with
  | nil => simp; exact ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> norm_num, by simp⟩
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, add_mul, one_mul, add_comm (l.length * r) r]
    exact (orbitPoly_isLaw x).mul ih

/-- `signMean` is invariant under negating the first weight. -/
private theorem signMean_neg_head (a : ℝ) (w : List ℝ) (f : ℝ → ℝ) :
    signMean ((-a) :: w) f = signMean (a :: w) f := by
  simp only [signMean_cons, sub_neg_eq_add]
  have h1 : (fun z : ℝ => f (z + -a)) = fun z => f (z - a) := by funext z; rw [sub_eq_add_neg]
  rw [h1]; ring

private theorem signMean_abs_head (a : ℝ) (w : List ℝ) (f : ℝ → ℝ) :
    signMean (|a| :: w) f = signMean (a :: w) f := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, signMean_neg_head]

/-- Evaluating `polynomialScore f` on `∏ i, orbitPoly (xs i)` equals `signMean` on shifted weights. -/
private theorem orbitProd_eq_signMean {m r : ℕ} (hr : 0 < r) (xs : Fin (m + 1) → Fin (r + 1))
    (f : ℝ → ℝ) :
    polynomialScore (fun s => f ((s : ℝ) / r)) (∏ i : Fin (m + 1), orbitPoly (xs i)) =
      signMean (List.ofFn (fun i => 1 - 2 * gridRadius r (xs i)))
        (fun z => f ((z + ((m + 1 : ℕ) : ℝ)) / 2)) := by
  have hlist (l : List (Fin (r + 1))) (g : ℝ → ℝ) :
      polynomialScore (fun s => g ((s : ℝ) / r)) (l.map orbitPoly).prod =
        signMean (l.map (fun x => 1 - 2 * gridRadius r x))
          (fun z => g ((z + (l.length : ℝ)) / 2)) := by
    induction l generalizing g with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, add_zero,
        signMean_nil, zero_div]
      rw [polynomialScore_range _ (by simp : (1 : ℝ[X]).natDegree ≤ 0)]
      simp
    | cons x l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        signMean_cons]
      have hlaw_l : IsLaw (l.length * r) (l.map orbitPoly).prod := list_prod_orbitPoly_isLaw l
      have horb_eq : orbitPoly x = C (1 / 2 : ℝ) * (X ^ x.val + X ^ (r - x.val)) := orbitPoly_formula x
      have hdeg_prod : (C (1 / 2 : ℝ) * (X ^ x.val * (l.map orbitPoly).prod + X ^ (r - x.val) * (l.map orbitPoly).prod)).natDegree ≤
          (l.length + 1) * r := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
        · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := hlaw_l.degree_le; have := x.isLt; nlinarith)
        · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := hlaw_l.degree_le; have := Nat.sub_le r x.val; nlinarith)
      have hmul_score : polynomialScore (fun s => g ((s : ℝ) / r)) (orbitPoly x * (l.map orbitPoly).prod) =
          (1 / 2 : ℝ) * polynomialScore (fun s => g (((s + x.val : ℕ) : ℝ) / r)) (l.map orbitPoly).prod +
          (1 / 2 : ℝ) * polynomialScore (fun s => g (((s + (r - x.val) : ℕ) : ℝ) / r)) (l.map orbitPoly).prod := by
        rw [horb_eq, mul_assoc, add_mul, polynomialScore_range _ hdeg_prod]
        have hstep (c : ℕ) (hc : c ≤ r) :
            ∑ s ∈ range ((l.length + 1) * r + 1), (X ^ c * (l.map orbitPoly).prod).coeff s * g ((s : ℝ) / r) =
              polynomialScore (fun s => g (((s + c : ℕ) : ℝ) / r)) (l.map orbitPoly).prod := by
          rw [polynomialScore_range _ hlaw_l.degree_le]
          have hsub : ∀ s ∈ range ((l.length + 1) * r + 1),
              (X ^ c * (l.map orbitPoly).prod).coeff s * g ((s : ℝ) / r) =
                if c ≤ s ∧ s ≤ l.length * r + c then (l.map orbitPoly).prod.coeff (s - c) * g ((s : ℝ) / r) else 0 := by
            intro s _
            rw [coeff_X_pow_mul']
            by_cases h1 : c ≤ s
            · rw [ite_eq_left h1]
              by_cases h2 : s ≤ l.length * r + c
              · rw [ite_eq_left ⟨h1, h2⟩]
              · rw [ite_eq_right (fun h => h2 h.2),
                  coeff_eq_zero_of_natDegree_lt (hlaw_l.degree_le.trans_lt (by omega)), zero_mul]
            · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), zero_mul]
          rw [sum_congr rfl hsub, ← sum_filter]
          refine Finset.sum_nbij (· - c) ?_ ?_ ?_ ?_
          · intro s hs; simp only [mem_filter, mem_range] at hs ⊢; omega
          · intro a ha b hb hab; simp only [mem_coe, mem_filter] at ha hb; dsimp only at hab; omega
          · intro k hk
            simp only [mem_coe, mem_range] at hk
            refine ⟨k + c, ?_, by dsimp only; omega⟩
            simp only [mem_coe, mem_filter, mem_range]
            exact ⟨by rw [add_mul, one_mul]; omega, by omega, by omega⟩
          · intro s hs; simp only [mem_filter] at hs; congr 2; rw [Nat.sub_add_cancel hs.2.1]
        simp only [coeff_C_mul, coeff_add, mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
        have hmul_id : l.length * r + 1 * r = (l.length + 1) * r := by ring
        rw [hmul_id, hstep x.val (Nat.le_of_lt_succ x.isLt), hstep (r - x.val) (Nat.sub_le r x.val)]
      rw [hmul_score]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hx1 : ∀ s : ℕ, ((s + x.val : ℕ) : ℝ) / r = (s : ℝ) / r + (x.val : ℝ) / r := by
        intro s; push_cast; field_simp [hr0]
      have hx2 : ∀ s : ℕ, ((s + (r - x.val) : ℕ) : ℝ) / r = (s : ℝ) / r + (1 - (x.val : ℝ) / r) := by
        intro s; rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ x.isLt)]; field_simp [hr0]
      simp_rw [hx1, hx2]
      rw [ih (fun u => g (u + (x.val : ℝ) / r)), ih (fun u => g (u + (1 - (x.val : ℝ) / r)))]
      have hpair :
          ((x.val : ℝ) / r = gridRadius r x) ∨ ((x.val : ℝ) / r = 1 - gridRadius r x) := by
        unfold gridRadius
        by_cases hle : x.val ≤ r - x.val
        · left; rw [min_eq_left hle]
        · right; rw [min_eq_right (by omega : r - x.val ≤ x.val), Nat.cast_sub (Nat.le_of_lt_succ x.isLt)]
          field_simp [hr0]; ring
      rcases hpair with hp1 | hp1
      · rw [hp1]
        have heq1 : (fun z : ℝ => g ((z + (l.length : ℝ)) / 2 + gridRadius r x)) =
            fun z => g ((z - (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2) := by
          funext z; congr 1; ring
        have heq2 : (fun z : ℝ => g ((z + (l.length : ℝ)) / 2 + (1 - gridRadius r x))) =
            fun z => g ((z + (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2) := by
          funext z; congr 1; ring
        rw [heq1, heq2]; ring
      · rw [hp1, sub_sub_cancel]
        have heq1 : (fun z : ℝ => g ((z + (l.length : ℝ)) / 2 + (1 - gridRadius r x))) =
            fun z => g ((z + (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2) := by
          funext z; congr 1; ring
        have heq2 : (fun z : ℝ => g ((z + (l.length : ℝ)) / 2 + gridRadius r x)) =
            fun z => g ((z - (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2) := by
          funext z; congr 1; ring
        rw [heq1, heq2]; ring
  have hprod_eq : (∏ i : Fin (m + 1), orbitPoly (xs i)) = ((List.ofFn xs).map orbitPoly).prod := by
    rw [← List.prod_ofFn, List.map_ofFn]; rfl
  rw [hprod_eq, hlist (List.ofFn xs) f, List.map_ofFn, List.length_ofFn]; rfl

private theorem reflectMean_prod_eq_orbit_sum {m r : ℕ} (p : Fin (m + 1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) :
    ∏ i : Fin (m + 1), reflectMean r (p i) =
      ∑ xs : Fin (m + 1) → Fin (r + 1),
        C (∏ i, (p i).coeff (xs i).val) * ∏ i, orbitPoly (xs i) := by
  have hsingle (i : Fin (m + 1)) :
      reflectMean r (p i) = ∑ x : Fin (r + 1), C ((p i).coeff x.val) * orbitPoly x := by
    have hpi : p i = ∑ x : Fin (r + 1), C ((p i).coeff x.val) * X ^ x.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => C ((p i).coeff k) * X ^ k)]
      simp_rw [C_mul_X_pow_eq_monomial]
      exact (p i).as_sum_range' (r + 1) (Nat.lt_succ_of_le (hp i).degree_le)
    ext k
    conv_lhs => rw [reflectMean, coeff_C_mul, coeff_add, hpi]
    simp only [finsetSum_coeff, coeff_C_mul, orbitPoly_formula]
    have href_coeff : ((∑ x : Fin (r + 1), C ((p i).coeff x.val) * X ^ x.val).reflect r).coeff k =
        ∑ x : Fin (r + 1), (p i).coeff x.val * (X ^ (r - x.val)).coeff k := by
      rw [coeff_reflect]
      by_cases hk : k ≤ r
      · rw [revAt_le hk, finsetSum_coeff]
        apply sum_congr rfl; intro x _
        rw [coeff_C_mul, coeff_X_pow, coeff_X_pow]
        by_cases h1 : r - k = x.val
        · have h2 : k = r - x.val := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : k ≠ r - x.val := by have := x.isLt; omega
          rw [ite_eq_right h1, ite_eq_right h2]
      · rw [revAt_eq_self_of_lt (lt_of_not_ge hk), finsetSum_coeff]
        apply sum_congr rfl; intro x _
        rw [coeff_C_mul, coeff_X_pow, coeff_X_pow]
        have h1 : k ≠ x.val := by have := x.isLt; omega
        have h2 : k ≠ r - x.val := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [href_coeff, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro x _
    rw [coeff_add]; ring
  conv_lhs => arg 2; ext i; rw [hsingle i]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro xs _
  rw [prod_mul_distrib, map_prod]

private theorem polynomialScore_reflectMean_prod {m r : ℕ} (p : Fin (m + 1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (f : ℕ → ℝ) :
    polynomialScore f (∏ i, reflectMean r (p i)) =
      ∑ xs : Fin (m + 1) → Fin (r + 1),
        (∏ i, (p i).coeff (xs i).val) * polynomialScore f (∏ i, orbitPoly (xs i)) := by
  have hdeg (xs : Fin (m + 1) → Fin (r + 1)) :
      (∏ i : Fin (m + 1), orbitPoly (xs i)).natDegree ≤ (m + 1) * r := by
    have hlaw : IsLaw ((m + 1) * r) (∏ i : Fin (m + 1), orbitPoly (xs i)) := by
      simpa using IsLaw.prod (s := univ) (fun i _ => orbitPoly_isLaw (xs i))
    exact hlaw.degree_le
  have hP : IsLaw ((m + 1) * r) (∏ i, reflectMean r (p i)) := by
    simpa using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  rw [polynomialScore_range _ hP.degree_le, reflectMean_prod_eq_orbit_sum p hp]
  simp only [finsetSum_coeff, coeff_C_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro xs _
  rw [polynomialScore_range _ (hdeg xs), mul_sum]
  apply sum_congr rfl; intro s _; ring

private theorem totalResidueMoment_eq_orbit_sum {m r : ℕ} (hr : 0 < r) (p : Fin (m + 1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) :
    totalResidueMoment r p =
      ∑ xs : Fin (m + 1) → Fin (r + 1),
        (∏ i, (p i).coeff (xs i).val) * ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i)) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hrad (x : Fin (r + 1)) :
      gridRadius r x * (1 - gridRadius r x) = interiorMoment ((x.val : ℝ) / r) := by
    unfold gridRadius interiorMoment
    by_cases hle : x.val ≤ r - x.val
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega : r - x.val ≤ x.val), Nat.cast_sub (Nat.le_of_lt_succ x.isLt)]
      field_simp [hr0]; ring
  have hsum_coeff (i : Fin (m + 1)) : ∑ x : Fin (r + 1), (p i).coeff x.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (p i).coeff k)]; exact (hp i).sum_coeff
  have hsingle (i : Fin (m + 1)) :
      ∑ xs : Fin (m + 1) → Fin (r + 1),
        (∏ j, (p j).coeff (xs j).val) * (gridRadius r (xs i) * (1 - gridRadius r (xs i))) =
      residueMoment r (p i) := by
    have hsplit : ∀ xs : Fin (m + 1) → Fin (r + 1),
        (∏ j, (p j).coeff (xs j).val) * (gridRadius r (xs i) * (1 - gridRadius r (xs i))) =
          ∏ j : Fin (m + 1), (if j = i then (p j).coeff (xs j).val * (gridRadius r (xs j) * (1 - gridRadius r (xs j)))
            else (p j).coeff (xs j).val) := by
      intro xs
      rw [← mul_prod_erase univ (fun j => (p j).coeff (xs j).val) (mem_univ i),
        ← mul_prod_erase univ (fun j => if j = i then (p j).coeff (xs j).val * (gridRadius r (xs j) * (1 - gridRadius r (xs j))) else (p j).coeff (xs j).val) (mem_univ i)]
      simp only [ite_true]
      have her : ∏ j ∈ univ.erase i, (if j = i then (p j).coeff (xs j).val * (gridRadius r (xs j) * (1 - gridRadius r (xs j))) else (p j).coeff (xs j).val) =
          ∏ j ∈ univ.erase i, (p j).coeff (xs j).val :=
        prod_congr rfl (fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1])
      rw [her]; ring
    simp_rw [hsplit]
    rw [← Fintype.prod_sum (fun j x => if j = i then (p j).coeff x.val * (gridRadius r x * (1 - gridRadius r x)) else (p j).coeff x.val)]
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have her : ∏ j ∈ univ.erase i, ∑ x : Fin (r + 1),
        (if j = i then (p j).coeff x.val * (gridRadius r x * (1 - gridRadius r x)) else (p j).coeff x.val) = 1 := by
      refine prod_eq_one (fun j hj => ?_)
      simp only [ite_eq_right (mem_erase.mp hj).1, hsum_coeff j]
    rw [her, mul_one]
    simp only [ite_true, hrad]
    rw [residueMoment_singleton hr (hp i), polynomialScore_range _ (hp i).degree_le,
      Fin.sum_univ_eq_sum_range (fun k => (p i).coeff k * interiorMoment ((k : ℝ) / r))]
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold totalResidueMoment
  exact sum_congr rfl (fun i _ => (hsingle i).symm)

/-! ### Helper properties of `smoothAvg` for bounded measurable functions -/

private theorem unifAvg_even (f : ℝ → ℝ) : unifAvg (fun u => f (-u)) = unifAvg f := by
  unfold unifAvg
  rw [intervalIntegral.integral_comp_neg]
  norm_num

private theorem smoothAvg_even (η : ℝ) (f : ℝ → ℝ) : smoothAvg η (fun z => f (-z)) = smoothAvg η f := by
  unfold smoothAvg
  have h4 (u₁ u₂ u₃ : ℝ) :
      unifAvg (fun u₄ => f (-(η / 4 * (u₁ + u₂ + u₃ + u₄)))) =
        unifAvg (fun u₄ => f (η / 4 * ((-u₁) + (-u₂) + (-u₃) + u₄))) := by
    rw [← unifAvg_even]
    congr 1; funext u₄; congr 1; ring
  simp_rw [h4]
  have h3 (u₁ u₂ : ℝ) :
      unifAvg (fun u₃ => unifAvg (fun u₄ => f (η / 4 * ((-u₁) + (-u₂) + (-u₃) + u₄)))) =
        unifAvg (fun u₃ => unifAvg (fun u₄ => f (η / 4 * ((-u₁) + (-u₂) + u₃ + u₄)))) := by
    rw [← unifAvg_even]
    congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
  simp_rw [h3]
  have h2 (u₁ : ℝ) :
      unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => f (η / 4 * ((-u₁) + (-u₂) + u₃ + u₄))))) =
        unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => f (η / 4 * ((-u₁) + u₂ + u₃ + u₄))))) := by
    rw [← unifAvg_even]
    congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
  simp_rw [h2]
  rw [← unifAvg_even]
  congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring

private theorem smoothAvg_const (η c : ℝ) : smoothAvg η (fun _ => c) = c := by
  have hu (a : ℝ) : unifAvg (fun _ => a) = a := by unfold unifAvg; simp; ring
  unfold smoothAvg; simp only [hu]

private theorem unifAvg_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) :
    unifAvg (fun u => f u + g u) = unifAvg f + unifAvg g := by
  unfold unifAvg; rw [intervalIntegral.integral_add hf hg]; ring

private theorem unifAvg_mul_left (c : ℝ) (f : ℝ → ℝ) :
    unifAvg (fun u => c * f u) = c * unifAvg f := by
  unfold unifAvg; rw [intervalIntegral.integral_const_mul]; ring

private theorem unifAvg_mono_ae {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ᵐ u ∂volume, u ∈ Set.Icc (-1 : ℝ) 1 → f u ≤ g u) :
    unifAvg f ≤ unifAvg g := by
  unfold unifAvg
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hf hg ?_
  change ∀ᵐ u ∂volume.restrict (Set.Icc (-1 : ℝ) 1), f u ≤ g u
  rw [ae_restrict_iff' measurableSet_Icc]
  exact h

private theorem intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  constructor
  · refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable C ?_
    filter_upwards with x; simpa [Real.norm_eq_abs] using hb x
  · refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable C ?_
    filter_upwards with x; simpa [Real.norm_eq_abs] using hb x

private theorem measurable_sawtooth : Measurable sawtooth :=
  (measurable_id.sub (measurable_from_top.comp (Monotone.measurable (fun _ _ h => Int.floor_mono h)))).sub measurable_const

private theorem measurable_sawtoothSq : Measurable sawtoothSq :=
  measurable_sawtooth.pow_const 2

/-- For any finite `signMean` of `sawtooth` or `sawtoothSq` shifted by `z`, `smoothAvg` commutes with `signMean`. -/
private theorem smoothAvg_signMean_comm (η : ℝ) (w : List ℝ) (G : ℝ → ℝ → ℝ)
    (hG_meas : ∀ y, Measurable (fun z => G y z))
    (hG_bound : ∀ y, ∃ C, ∀ z, |G y z| ≤ C) :
    smoothAvg η (fun z => signMean w (fun y => G y z)) =
      signMean w (fun y => smoothAvg η (fun z => G y z)) := by
  -- Prove `unifAvg` commutes with `signMean` for bounded measurable functions, then apply 4 times
  have hu_comm (H : ℝ → ℝ → ℝ) (hHm : ∀ y, Measurable (fun u => H y u))
      (hHb : ∀ y, ∃ C, ∀ u, |H y u| ≤ C) :
      unifAvg (fun u => signMean w (fun y => H y u)) = signMean w (fun y => unifAvg (fun u => H y u)) := by
    induction w generalizing H with
    | nil => simp only [signMean_nil]
    | cons a w ih =>
      simp only [signMean_cons]
      have h1 : IntervalIntegrable (fun u => signMean w (fun y => H (y + a) u)) volume (-1) 1 := by
        have hm : Measurable (fun u => signMean w (fun y => H (y + a) u)) := by
          clear ih; induction w generalizing H with
          | nil => simpa only [signMean_nil, zero_add] using hHm a
          | cons b ws ihw =>
            simp only [signMean_cons]
            have hm1 := ihw (fun y u => H (y + b) u) (fun y => hHm (y + b)) (fun y => hHb (y + b))
            have hm2 := ihw (fun y u => H (y - b) u) (fun y => hHm (y - b)) (fun y => hHb (y - b))
            have hfun : (fun u => (signMean ws (fun x => H (x + b + a) u) + signMean ws (fun x => H (x - b + a) u)) / 2) =
                fun u => (signMean ws (fun x => H (x + a + b) u) + signMean ws (fun x => H (x + a - b) u)) / 2 := by
              funext u; congr 1; congr 1 <;> (apply signMean_congr; intro x _; congr 1; ring)
            rw [hfun]; exact (hm1.add hm2).div_const 2
        have hb : ∃ C, ∀ u, |signMean w (fun y => H (y + a) u)| ≤ C := by
          clear ih hm; induction w generalizing H with
          | nil => simpa only [signMean_nil, zero_add] using hHb a
          | cons b ws ihw =>
            obtain ⟨C1, hC1⟩ := ihw (fun y u => H (y + b) u) (fun y => hHm (y + b)) (fun y => hHb (y + b))
            obtain ⟨C2, hC2⟩ := ihw (fun y u => H (y - b) u) (fun y => hHm (y - b)) (fun y => hHb (y - b))
            refine ⟨(C1 + C2) / 2, fun u => ?_⟩
            simp only [signMean_cons, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1' : |signMean ws (fun z => H (z + b + a) u)| ≤ C1 := by simpa only [add_right_comm] using hC1 u
            have h2' : |signMean ws (fun z => H (z - b + a) u)| ≤ C2 := by simpa only [sub_add_eq_add_sub] using hC2 u
            exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1' h2')) (by norm_num)
        obtain ⟨C, hC⟩ := hb
        exact intervalIntegrable_of_measurable_bound hm hC
      have h2 : IntervalIntegrable (fun u => signMean w (fun y => H (y - a) u)) volume (-1) 1 := by
        have hm : Measurable (fun u => signMean w (fun y => H (y - a) u)) := by
          clear ih h1; induction w generalizing H with
          | nil => simpa only [signMean_nil, zero_sub] using hHm (-a)
          | cons b ws ihw =>
            simp only [signMean_cons]
            have hm1 := ihw (fun y u => H (y + b) u) (fun y => hHm (y + b)) (fun y => hHb (y + b))
            have hm2 := ihw (fun y u => H (y - b) u) (fun y => hHm (y - b)) (fun y => hHb (y - b))
            have hfun : (fun u => (signMean ws (fun x => H (x + b - a) u) + signMean ws (fun x => H (x - b - a) u)) / 2) =
                fun u => (signMean ws (fun x => H (x - a + b) u) + signMean ws (fun x => H (x - a - b) u)) / 2 := by
              funext u; congr 1; congr 1 <;> (apply signMean_congr; intro x _; congr 1; ring)
            rw [hfun]; exact (hm1.add hm2).div_const 2
        have hb : ∃ C, ∀ u, |signMean w (fun y => H (y - a) u)| ≤ C := by
          clear ih h1 hm; induction w generalizing H with
          | nil => simpa only [signMean_nil, zero_sub] using hHb (-a)
          | cons b ws ihw =>
            obtain ⟨C1, hC1⟩ := ihw (fun y u => H (y + b) u) (fun y => hHm (y + b)) (fun y => hHb (y + b))
            obtain ⟨C2, hC2⟩ := ihw (fun y u => H (y - b) u) (fun y => hHm (y - b)) (fun y => hHb (y - b))
            refine ⟨(C1 + C2) / 2, fun u => ?_⟩
            simp only [signMean_cons, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1' : |signMean ws (fun z => H (z + b - a) u)| ≤ C1 := by
              have heq : signMean ws (fun z => H (z + b - a) u) = signMean ws (fun z => H (z - a + b) u) :=
                signMean_congr _ (fun z _ => by congr 1; ring)
              rw [heq]; exact hC1 u
            have h2' : |signMean ws (fun z => H (z - b - a) u)| ≤ C2 := by
              have heq : signMean ws (fun z => H (z - b - a) u) = signMean ws (fun z => H (z - a - b) u) :=
                signMean_congr _ (fun z _ => by congr 1; ring)
              rw [heq]; exact hC2 u
            exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1' h2')) (by norm_num)
        obtain ⟨C, hC⟩ := hb
        exact intervalIntegrable_of_measurable_bound hm hC
      have hdiv : (fun u => (signMean w (fun y => H (y + a) u) + signMean w (fun y => H (y - a) u)) / 2) =
          fun u => (1 / 2 : ℝ) * (signMean w (fun y => H (y + a) u) + signMean w (fun y => H (y - a) u)) := by
        funext u; ring
      rw [hdiv, unifAvg_mul_left, unifAvg_add h1 h2,
        ih (fun y u => H (y + a) u) (fun y => hHm (y + a)) (fun y => hHb (y + a)),
        ih (fun y u => H (y - a) u) (fun y => hHm (y - a)) (fun y => hHb (y - a))]
      ring
  -- Helper: `u ↦ unifAvg (fun v => F (u + v))` is measurable and bounded when `F` is
  have hmeas_unif (F : ℝ → ℝ) (hFm : Measurable F) {C : ℝ} (hFb : ∀ x, |F x| ≤ C) (α : ℝ) :
      Measurable (fun x => unifAvg (fun u => F (x + α * u))) ∧
        ∀ x, |unifAvg (fun u => F (x + α * u))| ≤ C := by
    constructor
    · unfold unifAvg
      refine Measurable.const_mul ?_ _
      -- `∫ u in (-1)..1, F (x + α * u)` is `∫ u in Ioc (-1) 1, F (x + α * u)`, measurable by Tonelli
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact StronglyMeasurable.measurable
        (StronglyMeasurable.integral_prod_right
          ((hFm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).stronglyMeasurable))
    · intro x
      unfold unifAvg
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |∫ u in (-1 : ℝ)..1, F (x + α * u)| ≤ ∫ u in (-1 : ℝ)..1, |F (x + α * u)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      have h2 : ∫ u in (-1 : ℝ)..1, |F (x + α * u)| ≤ ∫ _ in (-1 : ℝ)..1, C :=
        intervalIntegral.integral_mono_on (by norm_num)
          (intervalIntegrable_of_measurable_bound (continuous_abs.measurable.comp (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))) (fun u => by rw [abs_abs]; exact hFb _))
          intervalIntegrable_const (fun u _ => hFb _)
      have h3 : ∫ _ in (-1 : ℝ)..1, C = 2 * C := by rw [intervalIntegral.integral_const]; norm_num
      linarith
  let α : ℝ := η / 4
  let G1 (y x : ℝ) := unifAvg (fun u₄ => G y (x + α * u₄))
  let G2 (y x : ℝ) := unifAvg (fun u₃ => G1 y (x + α * u₃))
  let G3 (y x : ℝ) := unifAvg (fun u₂ => G2 y (x + α * u₂))
  have hG1 (y : ℝ) : Measurable (G1 y) ∧ ∃ C, ∀ x, |G1 y x| ≤ C := by
    obtain ⟨C, hC⟩ := hG_bound y
    have h := hmeas_unif (G y) (hG_meas y) hC α
    exact ⟨h.1, C, h.2⟩
  have hG2 (y : ℝ) : Measurable (G2 y) ∧ ∃ C, ∀ x, |G2 y x| ≤ C := by
    obtain ⟨hm1, C, hC⟩ := hG1 y
    have h := hmeas_unif (G1 y) hm1 hC α
    exact ⟨h.1, C, h.2⟩
  have hG3 (y : ℝ) : Measurable (G3 y) ∧ ∃ C, ∀ x, |G3 y x| ≤ C := by
    obtain ⟨hm2, C, hC⟩ := hG2 y
    have h := hmeas_unif (G2 y) hm2 hC α
    exact ⟨h.1, C, h.2⟩
  have hstep4 (u₁ u₂ u₃ : ℝ) :
      unifAvg (fun u₄ => signMean w (fun y => G y (η / 4 * (u₁ + u₂ + u₃ + u₄)))) =
        signMean w (fun y => G1 y (α * (u₁ + u₂ + u₃))) := by
    have heq : ∀ u₄, η / 4 * (u₁ + u₂ + u₃ + u₄) = α * (u₁ + u₂ + u₃) + α * u₄ := fun _ => by dsimp [α]; ring
    simp_rw [heq]
    exact hu_comm (fun y u₄ => G y (α * (u₁ + u₂ + u₃) + α * u₄))
      (fun y => (hG_meas y).comp (measurable_const.add (measurable_const.mul measurable_id)))
      (fun y => let ⟨C, hC⟩ := hG_bound y; ⟨C, fun u₄ => hC _⟩)
  have hstep3 (u₁ u₂ : ℝ) :
      unifAvg (fun u₃ => signMean w (fun y => G1 y (α * (u₁ + u₂ + u₃)))) =
        signMean w (fun y => G2 y (α * (u₁ + u₂))) := by
    have heq : ∀ u₃, α * (u₁ + u₂ + u₃) = α * (u₁ + u₂) + α * u₃ := fun _ => by ring
    simp_rw [heq]
    exact hu_comm (fun y u₃ => G1 y (α * (u₁ + u₂) + α * u₃))
      (fun y => (hG1 y).1.comp (measurable_const.add (measurable_const.mul measurable_id)))
      (fun y => let ⟨C, hC⟩ := (hG1 y).2; ⟨C, fun u₃ => hC _⟩)
  have hstep2 (u₁ : ℝ) :
      unifAvg (fun u₂ => signMean w (fun y => G2 y (α * (u₁ + u₂)))) =
        signMean w (fun y => G3 y (α * u₁)) := by
    have heq : ∀ u₂, α * (u₁ + u₂) = α * u₁ + α * u₂ := fun _ => by ring
    simp_rw [heq]
    exact hu_comm (fun y u₂ => G2 y (α * u₁ + α * u₂))
      (fun y => (hG2 y).1.comp (measurable_const.add (measurable_const.mul measurable_id)))
      (fun y => let ⟨C, hC⟩ := (hG2 y).2; ⟨C, fun u₂ => hC _⟩)
  have hstep1 :
      unifAvg (fun u₁ => signMean w (fun y => G3 y (α * u₁))) =
        signMean w (fun y => unifAvg (fun u₁ => G3 y (α * u₁))) :=
    hu_comm (fun y u₁ => G3 y (α * u₁))
      (fun y => (hG3 y).1.comp (measurable_const.mul measurable_id))
      (fun y => let ⟨C, hC⟩ := (hG3 y).2; ⟨C, fun u₁ => hC _⟩)
  unfold smoothAvg
  simp_rw [hstep4, hstep3, hstep2]
  rw [hstep1]
  apply signMean_congr w
  intro y _
  unfold G3 G2 G1
  congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄
  congr 1; dsimp [α]; ring

/-- On an orbit with at least one radius `b i₀ ≥ η`, conditional rounding gives
`A_O + 2 E[X h_η(T̃) | O] ≥ 1/4 + E[h(T̃ + Z)^2 | O] - η`. -/
private theorem orbit_rounding_large_radius {m r : ℕ} (hr : 0 < r)
    (xs : Fin (m + 1) → Fin (r + 1)) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hlarge : ∃ i₀ : Fin (m + 1), η ≤ gridRadius r (xs i₀)) :
    let orb := ∏ i, orbitPoly (xs i)
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let A_O : ℝ := ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))
    1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) orb - η ≤
      A_O + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) orb := by
  intro orb n A_O
  obtain ⟨i₀, hi₀⟩ := hlarge
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨0, by omega⟩ i₀
  let xs' : Fin (m + 1) → Fin (r + 1) := xs ∘ σ
  have horb_eq : orb = ∏ i, orbitPoly (xs' i) := by
    dsimp [orb, xs']; exact (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
  have hA_eq : A_O = ∑ i, gridRadius r (xs' i) * (1 - gridRadius r (xs' i)) := by
    dsimp [A_O, xs']; exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  let w_rest : List ℝ := List.ofFn (fun i : Fin m => 1 - 2 * gridRadius r (xs' i.succ))
  let b₀ : ℝ := gridRadius r (xs' ⟨0, by omega⟩)
  let a₀ : ℝ := 1 - 2 * b₀
  have hb₀_ge : η ≤ b₀ := by dsimp [b₀, xs', σ]; simp [hi₀]
  have hb₀_le : b₀ ≤ 1 / 2 := (gridRadius_bounds hr _).2
  have hlist_eq : List.ofFn (fun i : Fin (m + 1) => 1 - 2 * gridRadius r (xs' i)) = a₀ :: w_rest := by
    rw [List.ofFn_succ]; rfl
  -- Square sum of `a₀ :: w_rest` equals `n - 4 A_O`
  have hsq_sum : ((a₀ :: w_rest).map (· ^ 2)).sum = n - 4 * A_O := by
    rw [← hlist_eq, List.map_ofFn, List.sum_ofFn, hA_eq]
    have hterm (i : Fin (m + 1)) : (1 - 2 * gridRadius r (xs' i)) ^ 2 =
        1 - 4 * (gridRadius r (xs' i) * (1 - gridRadius r (xs' i))) := by ring
    simp only [Function.comp_apply, hterm, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [n]
  -- Pointwise single-`z` rounding bound for `w_z = |a₀ - 2 z| :: w_rest`
  have hsingle_z (z : ℝ) (hz : |z| ≤ η)
      (hno : ∀ y ∈ signValues (|a₀ - 2 * z| :: w_rest), ∀ k : ℕ, (y + n) / 2 ≠ (k : ℝ)) :
      1 / 4 + signMean ((a₀ - 2 * z) :: w_rest) (fun y => sawtoothSq ((y + n) / 2)) ≤
        A_O + a₀ * z - z ^ 2 + signMean ((a₀ - 2 * z) :: w_rest) (fun y => y * sawtooth ((y + n) / 2)) := by
    have hlen : (|a₀ - 2 * z| :: w_rest).length = m + 1 := by simp [w_rest]
    have hbd : ∀ a ∈ (|a₀ - 2 * z| :: w_rest), 0 ≤ a ∧ a ≤ 1 := by
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
        · have hz_le : z ≤ η := (abs_le.mp hz).2
          dsimp [a₀]; linarith
        · have hz_ge : -η ≤ z := (abs_le.mp hz).1
          dsimp [a₀]; linarith
      · rw [List.mem_ofFn] at ha'
        obtain ⟨i, rfl⟩ := ha'
        have hb := gridRadius_bounds hr (xs' i.succ)
        exact ⟨by linarith, by linarith⟩
    have hsym : ∀ k ≤ m, centeredQuadratic m (m - k) = centeredQuadratic m k := by
      intro k hk; unfold centeredQuadratic; rw [Nat.cast_sub hk]; ring
    have hmono : ∀ j < m / 2, centeredQuadratic m j ≤ centeredQuadratic m (j + 1) := by
      intro j hj
      have h : 2 * (j : ℝ) + 2 ≤ m := by exact_mod_cast (show 2 * j + 2 ≤ m by omega)
      unfold centeredQuadratic; push_cast; nlinarith
    have hge := signMean_rounded_score_le m (|a₀ - 2 * z| :: w_rest) hlen hbd hno
      (centeredQuadratic m) hsym hmono
    rw [unit_centeredQuadratic, signMean_abs_head] at hge
    -- On `signValues (|a₀ - 2 z| :: w_rest)`, `y ∈ [-n, n]`, so `(y + n)/2 ≥ 0` and `⌊(y+n)/2⌋₊ = ⌊(y+n)/2⌋`
    have hval_eq (y : ℝ) (hy : y ∈ signValues ((a₀ - 2 * z) :: w_rest)) :
        (centeredQuadratic m ∘ roundedBin m) y =
          (n / 4 - y ^ 2 / 4) + y * sawtooth ((y + n) / 2) - 1 / 4 - sawtoothSq ((y + n) / 2) := by
      have hy_abs : |y| ≤ n := by
        have h1 := signValues_mem_abs_le ((a₀ - 2 * z) :: w_rest) (fun a ha => by
          rw [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact abs_le.mpr ⟨by have := (abs_le.mp hz).2; dsimp [a₀]; linarith,
              by have := (abs_le.mp hz).1; dsimp [a₀]; linarith⟩
          · rw [List.mem_ofFn] at ha'; obtain ⟨i, rfl⟩ := ha'
            have hb := gridRadius_bounds hr (xs' i.succ)
            rw [abs_of_nonneg (by linarith)]; linarith) hy
        simpa [w_rest, n] using h1
      have hnn : 0 ≤ (y + n) / 2 := by have := (abs_le.mp hy_abs).1; linarith
      have hfl : ((roundedBin m y : ℕ) : ℝ) = (⌊(y + n) / 2⌋ : ℝ) := by
        unfold roundedBin
        change ((⌊(y + n) / 2⌋₊ : ℕ) : ℝ) = (⌊(y + n) / 2⌋ : ℝ)
        rw [← Int.cast_natCast, Int.natCast_floor_eq_floor hnn]
      simp only [Function.comp_apply, centeredQuadratic, hfl]
      have hfr : (⌊(y + n) / 2⌋ : ℝ) = (y + n) / 2 - sawtooth ((y + n) / 2) - 1 / 2 := by
        unfold sawtooth Int.fract; ring
      rw [hfr]
      have hn_eq : (m : ℝ) = n - 1 := by dsimp [n]; push_cast; ring
      rw [hn_eq]; unfold sawtoothSq; ring
    rw [signMean_congr ((a₀ - 2 * z) :: w_rest) hval_eq] at hge
    have hsplit : signMean ((a₀ - 2 * z) :: w_rest)
        (fun y => (n / 4 - y ^ 2 / 4) + y * sawtooth ((y + n) / 2) - 1 / 4 - sawtoothSq ((y + n) / 2)) =
        (n / 4 - signMean ((a₀ - 2 * z) :: w_rest) (fun y => y ^ 2) / 4) +
          signMean ((a₀ - 2 * z) :: w_rest) (fun y => y * sawtooth ((y + n) / 2)) - 1 / 4 -
          signMean ((a₀ - 2 * z) :: w_rest) (fun y => sawtoothSq ((y + n) / 2)) := by
      have hsub1 : (fun y : ℝ => (n / 4 - y ^ 2 / 4) + y * sawtooth ((y + n) / 2) - 1 / 4 - sawtoothSq ((y + n) / 2)) =
          fun y => ((n / 4 - 1 / 4) + (-(1 / 4 : ℝ)) * y ^ 2) + (y * sawtooth ((y + n) / 2) + (-1 : ℝ) * sawtoothSq ((y + n) / 2)) := by
        funext y; ring
      rw [hsub1, signMean_add, signMean_add, signMean_add, signMean_const, signMean_mul_left, signMean_mul_left]
      ring
    rw [hsplit, signMean_square] at hge
    have hsq_z : (((a₀ - 2 * z) :: w_rest).map (· ^ 2)).sum = n - 4 * A_O - 4 * a₀ * z + 4 * z ^ 2 := by
      simp only [List.map_cons, List.sum_cons] at hsq_sum ⊢
      linarith [show (a₀ - 2 * z) ^ 2 = a₀ ^ 2 - 4 * a₀ * z + 4 * z ^ 2 by ring]
    rw [hsq_z] at hge
    linarith
  -- Pair `z` and `-z` to cancel `a₀ * z` and match `a₀ :: w_rest`!
  have hpaired_z (z : ℝ) (hz : |z| ≤ η)
      (hno1 : ∀ y ∈ signValues (|a₀ - 2 * z| :: w_rest), ∀ k : ℕ, (y + n) / 2 ≠ (k : ℝ))
      (hno2 : ∀ y ∈ signValues (|a₀ - 2 * (-z)| :: w_rest), ∀ k : ℕ, (y + n) / 2 ≠ (k : ℝ)) :
      1 / 4 + (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2 - η ≤
        A_O + (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2 := by
    have h1 := hsingle_z z hz hno1
    have h2 := hsingle_z (-z) (by rwa [abs_neg]) hno2
    have havg_sq :
        (signMean ((a₀ - 2 * z) :: w_rest) (fun y => sawtoothSq ((y + n) / 2)) +
          signMean ((a₀ - 2 * (-z)) :: w_rest) (fun y => sawtoothSq ((y + n) / 2))) / 2 =
        (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2 := by
      simp only [signMean_cons]
      have ha1 : (fun y : ℝ => sawtoothSq ((y + (a₀ - 2 * z) + n) / 2)) =
          fun y => sawtoothSq ((y + a₀ + n) / 2 - z) := by funext y; congr 1; ring
      have ha2 : (fun y : ℝ => sawtoothSq ((y - (a₀ - 2 * z) + n) / 2)) =
          fun y => sawtoothSq ((y - a₀ + n) / 2 + z) := by funext y; congr 1; ring
      have ha3 : (fun y : ℝ => sawtoothSq ((y + (a₀ - 2 * -z) + n) / 2)) =
          fun y => sawtoothSq ((y + a₀ + n) / 2 + z) := by funext y; congr 1; ring
      have ha4 : (fun y : ℝ => sawtoothSq ((y - (a₀ - 2 * -z) + n) / 2)) =
          fun y => sawtoothSq ((y - a₀ + n) / 2 - z) := by funext y; congr 1; ring
      rw [ha1, ha2, ha3, ha4]; ring
    have havg_cross :
        (signMean ((a₀ - 2 * z) :: w_rest) (fun y => y * sawtooth ((y + n) / 2)) +
          signMean ((a₀ - 2 * (-z)) :: w_rest) (fun y => y * sawtooth ((y + n) / 2))) / 2 ≤
        (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2 + η := by
      -- Pointwise bound on each of the 4 branches: `|± 2 z * sawtooth(...)| ≤ η`
      have hterm_le (s : ℝ) (f1 f2 : ℝ → ℝ) (hdiff : ∀ y, f1 y - f2 y ≤ η) :
          signMean w_rest f1 ≤ signMean w_rest f2 + η := by
        have := signMean_mono w_rest (f := f1) (g := fun y => f2 y + η) (fun y => by linarith [hdiff y])
        rw [signMean_add, signMean_const] at this; exact this
      have hb1 : signMean w_rest (fun y => (y + (a₀ - 2 * z)) * sawtooth ((y + (a₀ - 2 * z) + n) / 2)) ≤
          signMean w_rest (fun y => (y + a₀) * sawtooth ((y + a₀ + n) / 2 - z)) + η := by
        refine hterm_le 0 _ _ (fun y => ?_)
        rw [show (y + (a₀ - 2 * z) + n) / 2 = (y + a₀ + n) / 2 - z by ring]
        have h' := mul_le_mul hz (sawtooth_abs_le ((y + a₀ + n) / 2 - z)) (abs_nonneg _) hη0.le
        have h'' : -(2 * z * sawtooth ((y + a₀ + n) / 2 - z)) ≤ 2 * (|z| * |sawtooth ((y + a₀ + n) / 2 - z)|) := by
          rw [← abs_mul]; linarith [neg_le_abs (z * sawtooth ((y + a₀ + n) / 2 - z))]
        linarith
      have hb2 : signMean w_rest (fun y => (y - (a₀ - 2 * z)) * sawtooth ((y - (a₀ - 2 * z) + n) / 2)) ≤
          signMean w_rest (fun y => (y - a₀) * sawtooth ((y - a₀ + n) / 2 + z)) + η := by
        refine hterm_le 0 _ _ (fun y => ?_)
        rw [show (y - (a₀ - 2 * z) + n) / 2 = (y - a₀ + n) / 2 + z by ring]
        have h' := mul_le_mul hz (sawtooth_abs_le ((y - a₀ + n) / 2 + z)) (abs_nonneg _) hη0.le
        have h'' : 2 * z * sawtooth ((y - a₀ + n) / 2 + z) ≤ 2 * (|z| * |sawtooth ((y - a₀ + n) / 2 + z)|) := by
          rw [← abs_mul]; linarith [le_abs_self (z * sawtooth ((y - a₀ + n) / 2 + z))]
        linarith
      have hb3 : signMean w_rest (fun y => (y + (a₀ - 2 * -z)) * sawtooth ((y + (a₀ - 2 * -z) + n) / 2)) ≤
          signMean w_rest (fun y => (y + a₀) * sawtooth ((y + a₀ + n) / 2 + z)) + η := by
        refine hterm_le 0 _ _ (fun y => ?_)
        rw [show (y + (a₀ - 2 * -z) + n) / 2 = (y + a₀ + n) / 2 + z by ring]
        have h' := mul_le_mul hz (sawtooth_abs_le ((y + a₀ + n) / 2 + z)) (abs_nonneg _) hη0.le
        have h'' : 2 * z * sawtooth ((y + a₀ + n) / 2 + z) ≤ 2 * (|z| * |sawtooth ((y + a₀ + n) / 2 + z)|) := by
          rw [← abs_mul]; linarith [le_abs_self (z * sawtooth ((y + a₀ + n) / 2 + z))]
        linarith
      have hb4 : signMean w_rest (fun y => (y - (a₀ - 2 * -z)) * sawtooth ((y - (a₀ - 2 * -z) + n) / 2)) ≤
          signMean w_rest (fun y => (y - a₀) * sawtooth ((y - a₀ + n) / 2 - z)) + η := by
        refine hterm_le 0 _ _ (fun y => ?_)
        rw [show (y - (a₀ - 2 * -z) + n) / 2 = (y - a₀ + n) / 2 - z by ring]
        have h' := mul_le_mul hz (sawtooth_abs_le ((y - a₀ + n) / 2 - z)) (abs_nonneg _) hη0.le
        have h'' : -(2 * z * sawtooth ((y - a₀ + n) / 2 - z)) ≤ 2 * (|z| * |sawtooth ((y - a₀ + n) / 2 - z)|) := by
          rw [← abs_mul]; linarith [neg_le_abs (z * sawtooth ((y - a₀ + n) / 2 - z))]
        linarith
      simp only [signMean_cons]
      linarith
    have hsq_nn : 0 ≤ z ^ 2 := sq_nonneg z
    linarith
  -- Integrate `hpaired_z` over `smoothAvg η`!
  -- First, for fixed `u₁, u₂, u₃ ∈ [-1, 1]`, the bad set of `u₄` where `hno1` or `hno2` fails is countable (in fact finite!)
  have hbad_ae (u₁ u₂ u₃ : ℝ) (hu1 : u₁ ∈ Set.Icc (-1 : ℝ) 1) (hu2 : u₂ ∈ Set.Icc (-1 : ℝ) 1)
      (hu3 : u₃ ∈ Set.Icc (-1 : ℝ) 1) :
      ∀ᵐ u₄ ∂volume, u₄ ∈ Set.Icc (-1 : ℝ) 1 →
        let z := η / 4 * (u₁ + u₂ + u₃ + u₄)
        1 / 4 + (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
            signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2 - η ≤
          A_O + (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
            signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2 := by
    -- The set of `u₄` where `∃ y' ∈ signValues w_rest, ∃ s₁ ∈ {-1, 1}, ∃ s₂ ∈ {-1, 1}, ∃ k : ℕ, ...` is countable
    have havoid : ∀ (y' : ℝ) (k : ℕ) (s₁ s₂ : ℝ), s₂ ≠ 0 →
        ∀ᵐ u₄ ∂volume, (y' + s₁ * a₀ + s₂ * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ) := by
      intro y' k s₁ s₂ hs₂
      rw [ae_iff]
      have hsub : {u₄ : ℝ | ¬((y' + s₁ * a₀ + s₂ * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ))} ⊆
          {(2 * (k : ℝ) - n - y' - s₁ * a₀) / (s₂ * (η / 4)) - (u₁ + u₂ + u₃)} := by
        intro u₄ hu₄
        simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hu₄ ⊢
        have hden : s₂ * (η / 4) ≠ 0 := mul_ne_zero hs₂ (by positivity)
        field_simp [hden]; linarith
      exact measure_mono_null hsub (measure_singleton _)
    have hct : ∀ᵐ u₄ ∂volume, ∀ y' ∈ signValues w_rest, ∀ k : ℕ,
        (y' + a₀ - 2 * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ) ∧
        (y' - a₀ + 2 * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ) ∧
        (y' + a₀ + 2 * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ) ∧
        (y' - a₀ - 2 * (η / 4 * (u₁ + u₂ + u₃ + u₄)) + n) / 2 ≠ (k : ℝ) := by
      change ∀ᵐ u₄ ∂volume, ∀ y' ∈ ({x | x ∈ signValues w_rest} : Set ℝ), _
      rw [ae_ball_iff (List.finite_toSet (signValues w_rest)).countable]
      intro y' _
      rw [ae_all_iff]
      intro k
      filter_upwards [havoid y' k 1 (-2) (by norm_num), havoid y' k (-1) 2 (by norm_num),
        havoid y' k 1 2 (by norm_num), havoid y' k (-1) (-2) (by norm_num)] with u₄ h1 h2 h3 h4
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert h1 using 2; ring
      · convert h2 using 2; ring
      · convert h3 using 2; ring
      · convert h4 using 2; ring
    filter_upwards [hct] with u₄ hgood hu4
    let z := η / 4 * (u₁ + u₂ + u₃ + u₄)
    have hz : |z| ≤ η := by
      dsimp [z]
      rw [abs_mul, abs_of_pos (by positivity : 0 < η / 4)]
      have h1 : |u₁ + u₂ + u₃ + u₄| ≤ 4 := by
        have := abs_le.mpr hu1; have := abs_le.mpr hu2; have := abs_le.mpr hu3; have := abs_le.mpr hu4
        exact abs_le.mpr ⟨by linarith [hu1.1, hu2.1, hu3.1, hu4.1], by linarith [hu1.2, hu2.2, hu3.2, hu4.2]⟩
      nlinarith
    have hno_from (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ∀ y ∈ signValues (|a₀ - 2 * (s * z)| :: w_rest), ∀ k : ℕ, (y + n) / 2 ≠ (k : ℝ) := by
      intro y hy k
      simp only [signValues, List.mem_append, List.mem_map] at hy
      have hcases : ∃ y' ∈ signValues w_rest,
          y = y' + (a₀ - 2 * (s * z)) ∨ y = y' - (a₀ - 2 * (s * z)) := by
        rcases hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩
        · rcases le_or_gt 0 (a₀ - 2 * (s * z)) with h0 | h0
          · exact ⟨y', hy', Or.inl (by rw [abs_of_nonneg h0])⟩
          · exact ⟨y', hy', Or.inr (by rw [abs_of_neg h0]; ring)⟩
        · rcases le_or_gt 0 (a₀ - 2 * (s * z)) with h0 | h0
          · exact ⟨y', hy', Or.inr (by rw [abs_of_nonneg h0])⟩
          · exact ⟨y', hy', Or.inl (by rw [abs_of_neg h0]; ring)⟩
      obtain ⟨y', hy', hy_eq⟩ := hcases
      obtain ⟨g1, g2, g3, g4⟩ := hgood y' hy' k
      rcases hs with rfl | rfl <;> rcases hy_eq with rfl | rfl
      · convert g1 using 2; dsimp [z]; ring
      · convert g2 using 2; dsimp [z]; ring
      · convert g3 using 2; dsimp [z]; ring
      · convert g4 using 2; dsimp [z]; ring
    exact hpaired_z z hz (by simpa using hno_from 1 (Or.inl rfl)) (by simpa using hno_from (-1) (Or.inr rfl))
  -- Define LHS(z) and RHS(z) and integrate over `u₄, u₃, u₂, u₁`
  let L_fn (z : ℝ) : ℝ :=
    1 / 4 + (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
      signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2 - η
  let R_fn (z : ℝ) : ℝ :=
    A_O + (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
      signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2
  have hmeas_sm (G : ℝ → ℝ → ℝ) (hGm : ∀ y, Measurable (fun z => G y z))
      (hGb : ∀ y, ∃ C, ∀ z, |G y z| ≤ C) :
      Measurable (fun z => signMean (a₀ :: w_rest) (fun y => G y z)) ∧
        ∃ C, ∀ z, |signMean (a₀ :: w_rest) (fun y => G y z)| ≤ C := by
    generalize a₀ :: w_rest = W
    induction W generalizing G with
    | nil => simpa only [signMean_nil] using And.intro (hGm 0) (hGb 0)
    | cons a ws ih =>
      obtain ⟨hm1, C1, hC1⟩ := ih (fun y z => G (y + a) z) (fun y => hGm (y + a)) (fun y => hGb (y + a))
      obtain ⟨hm2, C2, hC2⟩ := ih (fun y z => G (y - a) z) (fun y => hGm (y - a)) (fun y => hGb (y - a))
      have hm12 : Measurable (fun z => signMean (a :: ws) (fun y => G y z)) := by
        have hfun : (fun z => signMean (a :: ws) (fun y => G y z)) =
            fun z => (signMean ws (fun y => G (y + a) z) + signMean ws (fun y => G (y - a) z)) / 2 := by
          funext z; exact signMean_cons a ws _
        rw [hfun]; exact (hm1.add hm2).div_const 2
      refine ⟨hm12, (C1 + C2) / 2, fun z => ?_⟩
      simp only [signMean_cons, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hC1 z) (hC2 z))) (by norm_num)
  have hL_mb : Measurable L_fn ∧ ∃ C, ∀ z, |L_fn z| ≤ C := by
    obtain ⟨hm1, C1, hC1⟩ := hmeas_sm (fun y z => sawtoothSq ((y + n) / 2 + z))
      (fun y => measurable_sawtoothSq.comp (measurable_const.add measurable_id))
      (fun y => ⟨1 / 4, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _⟩)
    obtain ⟨hm2, C2, hC2⟩ := hmeas_sm (fun y z => sawtoothSq ((y + n) / 2 - z))
      (fun y => measurable_sawtoothSq.comp (measurable_const.sub measurable_id))
      (fun y => ⟨1 / 4, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _⟩)
    refine ⟨((measurable_const.add ((hm1.add hm2).div_const 2)).sub measurable_const),
      1 / 4 + (C1 + C2) / 2 + |η|, fun z => ?_⟩
    dsimp [L_fn]
    have h1 := abs_add_le (1 / 4 : ℝ) ((signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
      signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2)
    have h2 := abs_sub (1 / 4 + (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
      signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2) η
    have h3 : |(signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
        signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) / 2| ≤ (C1 + C2) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hC1 z) (hC2 z))) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1; linarith
  have hR_mb : Measurable R_fn ∧ ∃ C, ∀ z, |R_fn z| ≤ C := by
    obtain ⟨hm1, C1, hC1⟩ := hmeas_sm (fun y z => y * sawtooth ((y + n) / 2 + z))
      (fun y => measurable_const.mul (measurable_sawtooth.comp (measurable_const.add measurable_id)))
      (fun y => ⟨|y| / 2, fun z => by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (sawtooth_abs_le ((y + n) / 2 + z)) (abs_nonneg y)]⟩)
    obtain ⟨hm2, C2, hC2⟩ := hmeas_sm (fun y z => y * sawtooth ((y + n) / 2 - z))
      (fun y => measurable_const.mul (measurable_sawtooth.comp (measurable_const.sub measurable_id)))
      (fun y => ⟨|y| / 2, fun z => by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (sawtooth_abs_le ((y + n) / 2 - z)) (abs_nonneg y)]⟩)
    refine ⟨measurable_const.add ((hm1.add hm2).div_const 2), |A_O| + (C1 + C2) / 2, fun z => ?_⟩
    dsimp [R_fn]
    have h1 := abs_add_le A_O ((signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
      signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2)
    have h3 : |(signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
        signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) / 2| ≤ (C1 + C2) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hC1 z) (hC2 z))) (by norm_num)
    linarith
  have hmeas_unif_aux (F : ℝ → ℝ) (hFm : Measurable F) {C : ℝ} (hFb : ∀ x, |F x| ≤ C) :
      Measurable (fun x => unifAvg (fun u => F (x + η / 4 * u))) ∧
        ∀ x, |unifAvg (fun u => F (x + η / 4 * u))| ≤ C := by
    constructor
    · unfold unifAvg; refine Measurable.const_mul ?_ _
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact StronglyMeasurable.measurable
        (StronglyMeasurable.integral_prod_right
          ((hFm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).stronglyMeasurable))
    · intro x; unfold unifAvg; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |∫ u in (-1 : ℝ)..1, F (x + η / 4 * u)| ≤ ∫ u in (-1 : ℝ)..1, |F (x + η / 4 * u)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      have h2 : ∫ u in (-1 : ℝ)..1, |F (x + η / 4 * u)| ≤ ∫ _ in (-1 : ℝ)..1, C :=
        intervalIntegral.integral_mono_on (by norm_num)
          (intervalIntegrable_of_measurable_bound (continuous_abs.measurable.comp (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))) (fun u => by rw [abs_abs]; exact hFb _))
          intervalIntegrable_const (fun u _ => hFb _)
      have h3 : ∫ _ in (-1 : ℝ)..1, C = 2 * C := by rw [intervalIntegral.integral_const]; norm_num
      linarith
  obtain ⟨hLm, CL, hCL⟩ := hL_mb
  obtain ⟨hRm, CR, hCR⟩ := hR_mb
  -- Integrate 4 times: `smoothAvg η L_fn ≤ smoothAvg η R_fn`
  have hsmooth_le : smoothAvg η L_fn ≤ smoothAvg η R_fn := by
    let L1 x := unifAvg (fun u => L_fn (x + η / 4 * u))
    let R1 x := unifAvg (fun u => R_fn (x + η / 4 * u))
    let L2 x := unifAvg (fun u => L1 (x + η / 4 * u))
    let R2 x := unifAvg (fun u => R1 (x + η / 4 * u))
    let L3 x := unifAvg (fun u => L2 (x + η / 4 * u))
    let R3 x := unifAvg (fun u => R2 (x + η / 4 * u))
    have hL1 := hmeas_unif_aux L_fn hLm hCL
    have hR1 := hmeas_unif_aux R_fn hRm hCR
    have hL2 := hmeas_unif_aux L1 hL1.1 hL1.2
    have hR2 := hmeas_unif_aux R1 hR1.1 hR1.2
    have hL3 := hmeas_unif_aux L2 hL2.1 hL2.2
    have hR3 := hmeas_unif_aux R2 hR2.1 hR2.2
    have hstep4 (u₁ u₂ u₃ : ℝ) (hu1 : u₁ ∈ Set.Icc (-1 : ℝ) 1) (hu2 : u₂ ∈ Set.Icc (-1 : ℝ) 1)
        (hu3 : u₃ ∈ Set.Icc (-1 : ℝ) 1) :
        L1 (η / 4 * (u₁ + u₂ + u₃)) ≤ R1 (η / 4 * (u₁ + u₂ + u₃)) := by
      refine unifAvg_mono_ae
        (intervalIntegrable_of_measurable_bound (hLm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hCL _))
        (intervalIntegrable_of_measurable_bound (hRm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hCR _)) ?_
      filter_upwards [hbad_ae u₁ u₂ u₃ hu1 hu2 hu3] with u₄ hu₄ hmem
      have harg : η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄ = η / 4 * (u₁ + u₂ + u₃ + u₄) := by ring
      rw [harg]; exact hu₄ hmem
    have hstep3 (u₁ u₂ : ℝ) (hu1 : u₁ ∈ Set.Icc (-1 : ℝ) 1) (hu2 : u₂ ∈ Set.Icc (-1 : ℝ) 1) :
        L2 (η / 4 * (u₁ + u₂)) ≤ R2 (η / 4 * (u₁ + u₂)) := by
      refine unifAvg_mono_ae
        (intervalIntegrable_of_measurable_bound (hL1.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hL1.2 _))
        (intervalIntegrable_of_measurable_bound (hR1.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hR1.2 _)) ?_
      filter_upwards with u₃ hu₃
      rw [show η / 4 * (u₁ + u₂) + η / 4 * u₃ = η / 4 * (u₁ + u₂ + u₃) by ring]
      exact hstep4 u₁ u₂ u₃ hu1 hu2 hu₃
    have hstep2 (u₁ : ℝ) (hu1 : u₁ ∈ Set.Icc (-1 : ℝ) 1) :
        L3 (η / 4 * u₁) ≤ R3 (η / 4 * u₁) := by
      refine unifAvg_mono_ae
        (intervalIntegrable_of_measurable_bound (hL2.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hL2.2 _))
        (intervalIntegrable_of_measurable_bound (hR2.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hR2.2 _)) ?_
      filter_upwards with u₂ hu₂
      rw [show η / 4 * u₁ + η / 4 * u₂ = η / 4 * (u₁ + u₂) by ring]
      exact hstep3 u₁ u₂ hu1 hu₂
    have hstep1 : unifAvg (fun u₁ => L3 (η / 4 * u₁)) ≤ unifAvg (fun u₁ => R3 (η / 4 * u₁)) := by
      refine unifAvg_mono_ae
        (intervalIntegrable_of_measurable_bound (hL3.1.comp (measurable_const.mul measurable_id)) (fun _ => hL3.2 _))
        (intervalIntegrable_of_measurable_bound (hR3.1.comp (measurable_const.mul measurable_id)) (fun _ => hR3.2 _)) ?_
      filter_upwards with u₁ hu₁
      exact hstep2 u₁ hu₁
    have hL_id : smoothAvg η L_fn = unifAvg (fun u₁ => L3 (η / 4 * u₁)) := by
      unfold smoothAvg L3 L2 L1; congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
    have hR_id : smoothAvg η R_fn = unifAvg (fun u₁ => R3 (η / 4 * u₁)) := by
      unfold smoothAvg R3 R2 R1; congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
    rw [hL_id, hR_id]; exact hstep1
  -- Evaluate `smoothAvg η L_fn` and `smoothAvg η R_fn` using `smoothAvg_even` and `smoothAvg_signMean_comm`
  have hsmooth_add (F G : ℝ → ℝ) (hFm : Measurable F) (hGm : Measurable G) {CF CG : ℝ}
      (hFb : ∀ x, |F x| ≤ CF) (hGb : ∀ x, |G x| ≤ CG) :
      smoothAvg η (fun z => F z + G z) = smoothAvg η F + smoothAvg η G := by
    have hF1 := hmeas_unif_aux F hFm hFb; have hG1 := hmeas_unif_aux G hGm hGb
    have hF2 := hmeas_unif_aux _ hF1.1 hF1.2; have hG2 := hmeas_unif_aux _ hG1.1 hG1.2
    have hF3 := hmeas_unif_aux _ hF2.1 hF2.2; have hG3 := hmeas_unif_aux _ hG2.1 hG2.2
    unfold smoothAvg
    have h4 (u₁ u₂ u₃ : ℝ) : unifAvg (fun u₄ => F (η / 4 * (u₁ + u₂ + u₃ + u₄)) + G (η / 4 * (u₁ + u₂ + u₃ + u₄))) =
        unifAvg (fun u₄ => F (η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄)) +
        unifAvg (fun u₄ => G (η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄)) := by
      have : ∀ u₄, η / 4 * (u₁ + u₂ + u₃ + u₄) = η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄ := fun _ => by ring
      simp_rw [this]
      exact unifAvg_add
        (intervalIntegrable_of_measurable_bound (hFm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hFb _))
        (intervalIntegrable_of_measurable_bound (hGm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hGb _))
    simp_rw [h4]
    have h3 (u₁ u₂ : ℝ) : unifAvg (fun u₃ =>
          unifAvg (fun u₄ => F (η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄)) +
          unifAvg (fun u₄ => G (η / 4 * (u₁ + u₂ + u₃) + η / 4 * u₄))) =
        unifAvg (fun u₃ => unifAvg (fun u₄ => F (η / 4 * (u₁ + u₂) + η / 4 * u₃ + η / 4 * u₄))) +
        unifAvg (fun u₃ => unifAvg (fun u₄ => G (η / 4 * (u₁ + u₂) + η / 4 * u₃ + η / 4 * u₄))) := by
      have : ∀ u₃, η / 4 * (u₁ + u₂ + u₃) = η / 4 * (u₁ + u₂) + η / 4 * u₃ := fun _ => by ring
      simp_rw [this]
      exact unifAvg_add
        (intervalIntegrable_of_measurable_bound (hF1.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hF1.2 _))
        (intervalIntegrable_of_measurable_bound (hG1.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hG1.2 _))
    simp_rw [h3]
    have h2 (u₁ : ℝ) : unifAvg (fun u₂ =>
          unifAvg (fun u₃ => unifAvg (fun u₄ => F (η / 4 * (u₁ + u₂) + η / 4 * u₃ + η / 4 * u₄))) +
          unifAvg (fun u₃ => unifAvg (fun u₄ => G (η / 4 * (u₁ + u₂) + η / 4 * u₃ + η / 4 * u₄)))) =
        unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => F (η / 4 * u₁ + η / 4 * u₂ + η / 4 * u₃ + η / 4 * u₄)))) +
        unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => G (η / 4 * u₁ + η / 4 * u₂ + η / 4 * u₃ + η / 4 * u₄)))) := by
      have : ∀ u₂, η / 4 * (u₁ + u₂) = η / 4 * u₁ + η / 4 * u₂ := fun _ => by ring
      simp_rw [this]
      exact unifAvg_add
        (intervalIntegrable_of_measurable_bound (hF2.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hF2.2 _))
        (intervalIntegrable_of_measurable_bound (hG2.1.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hG2.2 _))
    simp_rw [h2]
    have h1 := unifAvg_add
      (f := fun u₁ => unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => F (η / 4 * u₁ + η / 4 * u₂ + η / 4 * u₃ + η / 4 * u₄)))))
      (g := fun u₁ => unifAvg (fun u₂ => unifAvg (fun u₃ => unifAvg (fun u₄ => G (η / 4 * u₁ + η / 4 * u₂ + η / 4 * u₃ + η / 4 * u₄)))))
      (intervalIntegrable_of_measurable_bound (hF3.1.comp (measurable_const.mul measurable_id)) (fun _ => hF3.2 _))
      (intervalIntegrable_of_measurable_bound (hG3.1.comp (measurable_const.mul measurable_id)) (fun _ => hG3.2 _))
    rw [h1]
    congr 1 <;> (congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring)
  have hsmooth_mul (c : ℝ) (F : ℝ → ℝ) : smoothAvg η (fun z => c * F z) = c * smoothAvg η F := by
    unfold smoothAvg; simp_rw [unifAvg_mul_left]
  -- Simplify `smoothAvg η L_fn`
  have hL_eval : smoothAvg η L_fn =
      1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) orb - η := by
    obtain ⟨hm1, C1, hC1⟩ := hmeas_sm (fun y z => sawtoothSq ((y + n) / 2 + z))
      (fun y => measurable_sawtoothSq.comp (measurable_const.add measurable_id))
      (fun y => ⟨1 / 4, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _⟩)
    obtain ⟨hm2, C2, hC2⟩ := hmeas_sm (fun y z => sawtoothSq ((y + n) / 2 - z))
      (fun y => measurable_sawtoothSq.comp (measurable_const.sub measurable_id))
      (fun y => ⟨1 / 4, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _⟩)
    have hL_rew : L_fn = fun z => (1 / 4 - η) +
        (1 / 2 : ℝ) * (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) := by
      funext z; dsimp [L_fn]; ring
    rw [hL_rew, hsmooth_add (fun _ => 1 / 4 - η) (fun z => (1 / 2 : ℝ) * (signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z)))) measurable_const (measurable_const.mul (hm1.add hm2))
      (CF := |1 / 4 - η|) (fun _ => le_rfl)
      (CG := (C1 + C2) / 2) (fun z => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_add_le _ _).trans (add_le_add (hC1 z) (hC2 z))]),
      smoothAvg_const, hsmooth_mul, hsmooth_add _ _ hm1 hm2 hC1 hC2]
    have hev : smoothAvg η (fun z => signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 - z))) =
        smoothAvg η (fun z => signMean (a₀ :: w_rest) (fun y => sawtoothSq ((y + n) / 2 + z))) := by
      rw [← smoothAvg_even]; congr 1; funext z; simp [sub_eq_add_neg]
    rw [hev, smoothAvg_signMean_comm η (a₀ :: w_rest) (fun y z => sawtoothSq ((y + n) / 2 + z))
      (fun y => measurable_sawtoothSq.comp (measurable_const.add measurable_id))
      (fun y => ⟨1 / 4, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _⟩)]
    rw [horb_eq, orbitProd_eq_signMean hr xs' (fun x => smoothAvg η (fun z => sawtoothSq (x + z))), hlist_eq]
    ring
  -- Simplify `smoothAvg η R_fn`
  have hR_eval : smoothAvg η R_fn =
      A_O + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) orb := by
    obtain ⟨hm1, C1, hC1⟩ := hmeas_sm (fun y z => y * sawtooth ((y + n) / 2 + z))
      (fun y => measurable_const.mul (measurable_sawtooth.comp (measurable_const.add measurable_id)))
      (fun y => ⟨|y| / 2, fun z => by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (sawtooth_abs_le ((y + n) / 2 + z)) (abs_nonneg y)]⟩)
    obtain ⟨hm2, C2, hC2⟩ := hmeas_sm (fun y z => y * sawtooth ((y + n) / 2 - z))
      (fun y => measurable_const.mul (measurable_sawtooth.comp (measurable_const.sub measurable_id)))
      (fun y => ⟨|y| / 2, fun z => by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (sawtooth_abs_le ((y + n) / 2 - z)) (abs_nonneg y)]⟩)
    have hR_rew : R_fn = fun z => A_O +
        (1 / 2 : ℝ) * (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) := by
      funext z; dsimp [R_fn]; ring
    rw [hR_rew, hsmooth_add (fun _ => A_O) (fun z => (1 / 2 : ℝ) * (signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z)) +
          signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z)))) measurable_const (measurable_const.mul (hm1.add hm2))
      (CF := |A_O|) (fun _ => le_rfl)
      (CG := (C1 + C2) / 2) (fun z => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_add_le _ _).trans (add_le_add (hC1 z) (hC2 z))]),
      smoothAvg_const, hsmooth_mul, hsmooth_add _ _ hm1 hm2 hC1 hC2]
    have hev : smoothAvg η (fun z => signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 - z))) =
        smoothAvg η (fun z => signMean (a₀ :: w_rest) (fun y => y * sawtooth ((y + n) / 2 + z))) := by
      rw [← smoothAvg_even]; congr 1; funext z; simp [sub_eq_add_neg]
    rw [hev, smoothAvg_signMean_comm η (a₀ :: w_rest) (fun y z => y * sawtooth ((y + n) / 2 + z))
      (fun y => measurable_const.mul (measurable_sawtooth.comp (measurable_const.add measurable_id)))
      (fun y => ⟨|y| / 2, fun z => by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (sawtooth_abs_le ((y + n) / 2 + z)) (abs_nonneg y)]⟩)]
    simp_rw [hsmooth_mul]
    rw [horb_eq, orbitProd_eq_signMean hr xs' (fun x => (x - n / 2) * sawtoothSmooth η x), hlist_eq]
    have hfac : signMean (a₀ :: w_rest) (fun y => ((y + n) / 2 - n / 2) * sawtoothSmooth η ((y + n) / 2)) =
        (1 / 2 : ℝ) * signMean (a₀ :: w_rest) (fun y => y * sawtoothSmooth η ((y + n) / 2)) := by
      rw [← signMean_mul_left]; apply signMean_congr; intro y _; ring
    rw [hfac]; unfold sawtoothSmooth; ring
  rw [← hL_eval, ← hR_eval]
  exact hsmooth_le

/-- On ANY orbit (in particular when all `b_i < η`), `A_O + 2 E[X h_η(T̃) | O] ≥ 0`. -/
private theorem orbit_nonneg_always {m r : ℕ} (hr : 0 < r)
    (xs : Fin (m + 1) → Fin (r + 1)) (η : ℝ) :
    let orb := ∏ i, orbitPoly (xs i)
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let A_O : ℝ := ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))
    0 ≤ A_O + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) orb := by
  intro orb n A_O
  -- Fundamental 1D inequality: for `0 ≤ b ≤ 1/2`, `sawtooth (y - b) - sawtooth (y + b) ≥ -2 b`
  have hsaw_diff (y b : ℝ) (hb0 : 0 ≤ b) : -2 * b ≤ sawtooth (y - b) - sawtooth (y + b) := by
    unfold sawtooth Int.fract
    have hfl : (⌊y - b⌋ : ℝ) ≤ (⌊y + b⌋ : ℝ) := Int.cast_le.mpr (Int.floor_mono (by linarith))
    linarith
  -- Integrated version: `sawtoothSmooth η (y - b) - sawtoothSmooth η (y + b) ≥ -2 b`
  have hsmooth_diff (y b : ℝ) (hb0 : 0 ≤ b) :
      -2 * b ≤ sawtoothSmooth η (y - b) - sawtoothSmooth η (y + b) := by
    have hmeas_unif_aux (F : ℝ → ℝ) (hFm : Measurable F) {C : ℝ} (hFb : ∀ x, |F x| ≤ C) :
        Measurable (fun x => unifAvg (fun u => F (x + η / 4 * u))) ∧
          ∀ x, |unifAvg (fun u => F (x + η / 4 * u))| ≤ C := by
      constructor
      · unfold unifAvg; refine Measurable.const_mul ?_ _
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact StronglyMeasurable.measurable
          (StronglyMeasurable.integral_prod_right
            ((hFm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).stronglyMeasurable))
      · intro x; unfold unifAvg; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1' : |∫ u in (-1 : ℝ)..1, F (x + η / 4 * u)| ≤ ∫ u in (-1 : ℝ)..1, |F (x + η / 4 * u)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        have h2' : ∫ u in (-1 : ℝ)..1, |F (x + η / 4 * u)| ≤ ∫ _ in (-1 : ℝ)..1, C :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_of_measurable_bound (continuous_abs.measurable.comp (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))) (fun u => by rw [abs_abs]; exact hFb _))
            intervalIntegrable_const (fun u _ => hFb _)
        have h3' : ∫ _ in (-1 : ℝ)..1, C = 2 * C := by rw [intervalIntegral.integral_const]; norm_num
        linarith
    have hstep_avg {F G : ℝ → ℝ} (hFm : Measurable F) (hGm : Measurable G)
        {C : ℝ} (hFb : ∀ x, |F x| ≤ C) (hGb : ∀ x, |G x| ≤ C)
        (hle : ∀ x, -2 * b ≤ F x - G x) (x : ℝ) :
        -2 * b ≤ unifAvg (fun u => F (x + η / 4 * u)) - unifAvg (fun u => G (x + η / 4 * u)) := by
      have hintF : IntervalIntegrable (fun u => F (x + η / 4 * u)) volume (-1) 1 :=
        intervalIntegrable_of_measurable_bound
          (hFm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hFb _)
      have hintG : IntervalIntegrable (fun u => G (x + η / 4 * u)) volume (-1) 1 :=
        intervalIntegrable_of_measurable_bound
          (hGm.comp (measurable_const.add (measurable_const.mul measurable_id))) (fun _ => hGb _)
      have hsub : unifAvg (fun u => F (x + η / 4 * u) - G (x + η / 4 * u)) =
          unifAvg (fun u => F (x + η / 4 * u)) - unifAvg (fun u => G (x + η / 4 * u)) := by
        unfold unifAvg; rw [intervalIntegral.integral_sub hintF hintG]; ring
      have hc : -2 * b = unifAvg (fun _ => -2 * b) := by
        unfold unifAvg; rw [intervalIntegral.integral_const]; norm_num; ring
      rw [← hsub, hc]
      exact unifAvg_mono_ae intervalIntegrable_const (hintF.sub hintG)
        (Filter.Eventually.of_forall (fun u _ => hle _))
    let F0 : ℝ → ℝ := fun x => sawtooth (x - b)
    let G0 : ℝ → ℝ := fun x => sawtooth (x + b)
    let F1 : ℝ → ℝ := fun x => unifAvg (fun u => F0 (x + η / 4 * u))
    let G1 : ℝ → ℝ := fun x => unifAvg (fun u => G0 (x + η / 4 * u))
    let F2 : ℝ → ℝ := fun x => unifAvg (fun u => F1 (x + η / 4 * u))
    let G2 : ℝ → ℝ := fun x => unifAvg (fun u => G1 (x + η / 4 * u))
    let F3 : ℝ → ℝ := fun x => unifAvg (fun u => F2 (x + η / 4 * u))
    let G3 : ℝ → ℝ := fun x => unifAvg (fun u => G2 (x + η / 4 * u))
    have hF0m : Measurable F0 := measurable_sawtooth.comp (measurable_id.sub measurable_const)
    have hG0m : Measurable G0 := measurable_sawtooth.comp (measurable_id.add measurable_const)
    have hF0b : ∀ x, |F0 x| ≤ 1 / 2 := fun _ => sawtooth_abs_le _
    have hG0b : ∀ x, |G0 x| ≤ 1 / 2 := fun _ => sawtooth_abs_le _
    have hF1 := hmeas_unif_aux F0 hF0m hF0b
    have hG1 := hmeas_unif_aux G0 hG0m hG0b
    have hF2 := hmeas_unif_aux F1 hF1.1 hF1.2
    have hG2 := hmeas_unif_aux G1 hG1.1 hG1.2
    have hF3 := hmeas_unif_aux F2 hF2.1 hF2.2
    have hG3 := hmeas_unif_aux G2 hG2.1 hG2.2
    have hle0 : ∀ x, -2 * b ≤ F0 x - G0 x := fun x => hsaw_diff x b hb0
    have hle1 : ∀ x, -2 * b ≤ F1 x - G1 x := fun x => hstep_avg hF0m hG0m hF0b hG0b hle0 x
    have hle2 : ∀ x, -2 * b ≤ F2 x - G2 x := fun x => hstep_avg hF1.1 hG1.1 hF1.2 hG1.2 hle1 x
    have hle3 : ∀ x, -2 * b ≤ F3 x - G3 x := fun x => hstep_avg hF2.1 hG2.1 hF2.2 hG2.2 hle2 x
    have hle4 := hstep_avg hF3.1 hG3.1 hF3.2 hG3.2 hle3 y
    have hL : sawtoothSmooth η (y - b) = unifAvg (fun u => F3 (y + η / 4 * u)) := by
      unfold sawtoothSmooth smoothAvg
      dsimp only [F3, F2, F1, F0]
      congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
    have hR : sawtoothSmooth η (y + b) = unifAvg (fun u => G3 (y + η / 4 * u)) := by
      unfold sawtoothSmooth smoothAvg
      dsimp only [G3, G2, G1, G0]
      congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄; congr 1; ring
    rw [hL, hR]; exact hle4
  -- `sawtoothSmooth η` is 1-periodic
  have hsmooth_per (y : ℝ) : sawtoothSmooth η (y + 1) = sawtoothSmooth η y := by
    unfold sawtoothSmooth smoothAvg
    congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄
    dsimp only
    rw [show y + 1 + η / 4 * (u₁ + u₂ + u₃ + u₄) = (y + η / 4 * (u₁ + u₂ + u₃ + u₄)) + (1 : ℤ) by push_cast; ring,
      sawtooth_periodic]
  -- Now prove by induction on `l : List (Fin (r + 1))` that for ANY shift `c : ℝ`:
  -- `0 ≤ ∑ x ∈ l, b(x)(1 - b(x)) + signMean (l.map (1 - 2 b)) (fun y => y * sawtoothSmooth η ((y + c) / 2))`
  have hlist_nn (l : List (Fin (r + 1))) (c : ℝ) :
      0 ≤ (l.map (fun x => gridRadius r x * (1 - gridRadius r x))).sum +
        signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => y * sawtoothSmooth η ((y + c) / 2)) := by
    induction l generalizing c with
    | nil => simp only [List.map_nil, List.sum_nil, signMean_nil, zero_mul, add_zero, le_refl]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, signMean_cons]
      let b := gridRadius r x
      let a := 1 - 2 * b
      have hb := gridRadius_bounds hr x
      -- Split `(y + a) * h(…) + (y - a) * h(…)` into `y * h(…) + y * h(…)` plus `a * (h(… + a/2) - h(… - a/2))`
      have hsplit_p : signMean (l.map (fun x => 1 - 2 * gridRadius r x))
          (fun y => (y + a) * sawtoothSmooth η ((y + a + c) / 2)) =
          signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => y * sawtoothSmooth η ((y + (c + a)) / 2)) +
          signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => a * sawtoothSmooth η ((y + (c + a)) / 2)) := by
        rw [← signMean_add]; apply signMean_congr; intro y _; rw [show y + a + c = y + (c + a) by ring]; ring
      have hsplit_m : signMean (l.map (fun x => 1 - 2 * gridRadius r x))
          (fun y => (y - a) * sawtoothSmooth η ((y - a + c) / 2)) =
          signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => y * sawtoothSmooth η ((y + (c - a)) / 2)) +
          signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => -(a * sawtoothSmooth η ((y + (c - a)) / 2))) := by
        rw [← signMean_add]; apply signMean_congr; intro y _; rw [show y - a + c = y + (c - a) by ring]; ring
      rw [hsplit_p, hsplit_m]
      have hih1 := ih (c + a)
      have hih2 := ih (c - a)
      -- Bound the extra `a` term: `(a / 2) * (h_η((y + c)/2 + 1/2 - b) - h_η((y + c)/2 - 1/2 + b)) ≥ -a * b`
      have hextra : -(a * b) ≤
          (signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => a * sawtoothSmooth η ((y + (c + a)) / 2)) +
           signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => -(a * sawtoothSmooth η ((y + (c - a)) / 2)))) / 2 := by
        rw [← signMean_add]
        have hconst : -(a * b) = signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun _ => -(2 * a * b)) / 2 := by
          rw [signMean_const]; ring
        rw [hconst]
        refine div_le_div_of_nonneg_right (signMean_mono _ (fun y => ?_)) (by norm_num)
        have hper : sawtoothSmooth η ((y + (c - a)) / 2) = sawtoothSmooth η ((y + c) / 2 + 1 / 2 + b) := by
          rw [← hsmooth_per ((y + (c - a)) / 2)]
          congr 1; dsimp [a]; ring
        have harg : (y + (c + a)) / 2 = (y + c) / 2 + 1 / 2 - b := by dsimp [a]; ring
        rw [hper, harg]
        have hd := hsmooth_diff ((y + c) / 2 + 1 / 2) b hb.1
        have ha_nn : 0 ≤ a := by dsimp [a]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hd ha_nn]
      have hsq_nn : 0 ≤ b ^ 2 := sq_nonneg b
      have hb_id : b * (1 - b) - a * b = b ^ 2 := by dsimp [a]; ring
      linarith
  rw [orbitProd_eq_signMean hr xs (fun x => (x - n / 2) * sawtoothSmooth η x)]
  have hfac : 2 * signMean (List.ofFn (fun i => 1 - 2 * gridRadius r (xs i)))
      (fun y => ((y + n) / 2 - n / 2) * sawtoothSmooth η ((y + n) / 2)) =
      signMean (List.ofFn (fun i => 1 - 2 * gridRadius r (xs i))) (fun y => y * sawtoothSmooth η ((y + n) / 2)) := by
    rw [← signMean_mul_left]; apply signMean_congr; intro y _; ring
  rw [hfac]
  have h1 := hlist_nn (List.ofFn xs) n
  have hsum_eq : ((List.ofFn xs).map (fun x => gridRadius r x * (1 - gridRadius r x))).sum = A_O := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hsum_eq, List.map_ofFn] at h1
  exact h1

/-- Chebyshev bound on an exceptional orbit (`∀ i, b_i < η`):
`1 ≤ P(dist(T̃, ℤ) ≤ t | O) + 2 η A_O / t^2`. -/
private theorem orbit_chebyshev_small_radii {m r : ℕ} (hr : 0 < r)
    (xs : Fin (m + 1) → Fin (r + 1)) {η t : ℝ} (hη0 : 0 < η) (ht0 : 0 < t)
    (hsmall : ∀ i, gridRadius r (xs i) < η) :
    let orb := ∏ i, orbitPoly (xs i)
    let A_O : ℝ := ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))
    1 ≤ polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) orb +
      2 * η * A_O / t ^ 2 := by
  intro orb A_O
  -- Notice `distToInt ((y + n)/2)` under `signMean (List.ofFn (1 - 2 b))` equals `distToInt (y'/2)` under `signMean (List.ofFn (2 b))`!
  -- Because `(1 - 2 b) / 2 = 1/2 - b`, so adding `n/2` shifts each `±(1/2 - b)` by `1/2`, giving `{b, 1 - b} ≡ {b, -b} (mod 1)`!
  have hmod_eq (l : List (Fin (r + 1))) (c : ℝ) :
      signMean (l.map (fun x => 1 - 2 * gridRadius r x)) (fun y => if distToInt ((y + (l.length : ℝ)) / 2 + c) ≤ t then (1 : ℝ) else 0) =
      signMean (l.map (fun x => 2 * gridRadius r x)) (fun y => if distToInt (y / 2 + c) ≤ t then (1 : ℝ) else 0) := by
    induction l generalizing c with
    | nil => simp only [List.map_nil, List.length_nil, Nat.cast_zero, add_zero, signMean_nil]
    | cons x l ih =>
      simp only [List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one, signMean_cons]
      have h1 : ∀ y : ℝ, distToInt ((y + (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2 + c) =
          distToInt ((y + (l.length : ℝ)) / 2 + (c - gridRadius r x)) := by
        intro y
        rw [show (y + (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2 + c =
          ((y + (l.length : ℝ)) / 2 + (c - gridRadius r x)) + (1 : ℤ) by push_cast; ring, distToInt_periodic]
      have h2 : ∀ y : ℝ, distToInt ((y - (1 - 2 * gridRadius r x) + ((l.length : ℝ) + 1)) / 2 + c) =
          distToInt ((y + (l.length : ℝ)) / 2 + (c + gridRadius r x)) := by
        intro y; congr 1; ring
      have h3 : ∀ y : ℝ, distToInt ((y + 2 * gridRadius r x) / 2 + c) =
          distToInt (y / 2 + (c + gridRadius r x)) := fun y => by congr 1; ring
      have h4 : ∀ y : ℝ, distToInt ((y - 2 * gridRadius r x) / 2 + c) =
          distToInt (y / 2 + (c - gridRadius r x)) := fun y => by congr 1; ring
      simp_rw [h1, h2, h3, h4, ih]
      ring
  rw [orbitProd_eq_signMean hr xs (fun x => if distToInt x ≤ t then (1 : ℝ) else 0)]
  have hrew : signMean (List.ofFn (fun i => 1 - 2 * gridRadius r (xs i)))
      (fun y => if distToInt ((y + ((m + 1 : ℕ) : ℝ)) / 2) ≤ t then (1 : ℝ) else 0) =
      signMean (List.ofFn (fun i => 2 * gridRadius r (xs i)))
        (fun y => if distToInt (y / 2) ≤ t then (1 : ℝ) else 0) := by
    have h := hmod_eq (List.ofFn xs) 0
    simp only [List.map_ofFn, List.length_ofFn, add_zero] at h
    exact h
  rw [hrew]
  -- Pointwise Markov/Chebyshev: `1 ≤ (if distToInt (y/2) ≤ t then 1 else 0) + (y/2)^2 / t^2`
  have hpt (y : ℝ) : (1 : ℝ) ≤ (if distToInt (y / 2) ≤ t then (1 : ℝ) else 0) + (y / 2) ^ 2 / t ^ 2 := by
    by_cases h : distToInt (y / 2) ≤ t
    · rw [ite_eq_left h]; linarith [div_nonneg (sq_nonneg (y / 2)) (sq_nonneg t)]
    · rw [ite_eq_right h, zero_add, one_le_div (sq_pos_of_pos ht0)]
      have hlt : t < |y / 2| := (lt_of_not_ge h).trans_le (distToInt_le_abs (y / 2))
      nlinarith [sq_abs (y / 2)]
  have h1 := signMean_mono (List.ofFn (fun i => 2 * gridRadius r (xs i))) hpt
  rw [signMean_const, signMean_add] at h1
  have hvar : signMean (List.ofFn (fun i => 2 * gridRadius r (xs i))) (fun y => (y / 2) ^ 2 / t ^ 2) =
      (∑ i, gridRadius r (xs i) ^ 2) / t ^ 2 := by
    have hrew2 : (fun y : ℝ => (y / 2) ^ 2 / t ^ 2) = fun y => (1 / (4 * t ^ 2)) * y ^ 2 := by
      funext y; ring
    rw [hrew2, signMean_mul_left, signMean_square, List.map_ofFn, List.sum_ofFn]
    have h4 : ∑ i : Fin (m + 1), (2 * gridRadius r (xs i)) ^ 2 = 4 * ∑ i, gridRadius r (xs i) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    simp only [Function.comp_apply]; rw [h4]; field_simp [ht0.ne']
  rw [hvar] at h1
  have hsum_sq : ∑ i, gridRadius r (xs i) ^ 2 ≤ 2 * η * A_O := by
    unfold A_O; rw [mul_sum]
    apply sum_le_sum; intro i _
    have hb := gridRadius_bounds hr (xs i)
    have hlt := (hsmall i).le
    have h2 : gridRadius r (xs i) ≤ 2 * (gridRadius r (xs i) * (1 - gridRadius r (xs i))) := by nlinarith
    nlinarith [mul_le_mul hlt h2 hb.1 hη0.le]
  linarith [div_le_div_of_nonneg_right hsum_sq (sq_nonneg t)]

/-- Relating `Complex.exp (2π i k (s/r))` to `ZMod.stdAddChar (k * s)`. -/
private theorem exp_two_pi_I_div_eq_stdAddChar {r : ℕ} [NeZero r] (k : ℤ) (s : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((s : ℝ) / r : ℝ) : ℂ)) =
      ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r)) := by
  have h1 : (k : ZMod r) * (s : ZMod r) = ((k * (s : ℤ) : ℤ) : ZMod r) := by push_cast; rfl
  rw [h1, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

set_option maxHeartbeats 600000 in
/-- Case 2 of Lemma 6.2: `r > 2 * M` and `M ≥ 5000`. -/
private theorem uniform_variance_lower_large_r {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i))
    (hM_big : 5000 ≤ Nat.floor (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 20)))
    (hr_large : 2 * Nat.floor (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 20)) < r) :
    targetCR r + targetVR r - (10 ^ 9 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 40)) ≤
      totalResidueMoment r p + 2 * Real.sqrt (betweenRowVariance m r (∏ i, p i) * targetVR r) := by
  let P := ∏ i, p i
  let tildeP := ∏ i, reflectMean r (p i)
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℕ := Nat.floor (n ^ ((3 : ℝ) / 20))
  let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
  let V := betweenRowVariance m r P
  let A := totalResidueMoment r p
  let η : ℝ := (M : ℝ) ^ (-(1 : ℝ) / 2)
  let t : ℝ := η ^ ((1 : ℝ) / 3)
  have hr' : 0 < r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hn_pos : 0 < n := by linarith
  have hM_ge : (5000 : ℝ) ≤ M := by exact_mod_cast hM_big
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM_le : (M : ℝ) ≤ n ^ ((3 : ℝ) / 20) := Nat.floor_le (by positivity)
  have hM_ge_half : (1 / 2 : ℝ) * n ^ ((3 : ℝ) / 20) ≤ M := by
    have hlt : n ^ ((3 : ℝ) / 20) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 70 := by
    dsimp [η]
    rw [neg_div, Real.rpow_neg hM_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, one_div_le_one_div (Real.sqrt_pos.mpr hM_pos) (by norm_num)]
    rw [Real.le_sqrt (by norm_num) hM_pos.le]; linarith only [hM_ge]
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < 1 / 4 := by
    dsimp [t]
    have h1 : η ^ ((1 : ℝ) / 3) ≤ (1 / 70 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
    have h2 : (1 / 70 : ℝ) ^ ((1 : ℝ) / 3) < 1 / 4 := by
      have hlt : (1 / 70 : ℝ) < (1 / 4 : ℝ) ^ (3 : ℝ) := by norm_num
      have h3 := Real.rpow_lt_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by norm_num)] at h3; norm_num at h3; exact h3
    exact h1.trans_lt h2
  have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have htildeP : IsLaw ((m + 1) * r) tildeP := by
    simpa using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  obtain ⟨_, hδ_le, _, hA_le, _, hV_le⟩ := candidate_budget_consequences hm hr p hp hH
  have hA_nn : 0 ≤ A := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
  have hV_nn : 0 ≤ V := by
    unfold V betweenRowVariance massVariance
    exact sum_nonneg (fun _ _ => mul_nonneg (rowMass_nonneg (fun _ _ => hP.nonneg _) _) (sq_nonneg _))
  have hδ_nn : 0 ≤ δ := totalVariation_nonneg _ _
  -- Helper power comparisons with `n^{-1/40}`
  have hη_pow : η ≤ 2 * n ^ (-(3 : ℝ) / 40) := by
    dsimp [η]
    calc
      (M : ℝ) ^ (-(1 : ℝ) / 2) ≤ ((1 / 2 : ℝ) * n ^ ((3 : ℝ) / 20)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_half (by norm_num)
      _ = (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * n ^ (-(3 : ℝ) / 40) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ 2 * n ^ (-(3 : ℝ) / 40) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_eq_one_div,
            Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_div]
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          linarith
  have ht_pow : t ≤ 2 * n ^ (-(1 : ℝ) / 40) := by
    dsimp [t]
    calc
      η ^ ((1 : ℝ) / 3) ≤ (2 * n ^ (-(3 : ℝ) / 40)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hη_pos.le hη_pow (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 40) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ 2 * n ^ (-(1 : ℝ) / 40) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2)
  have hinv_M : 1 / (M : ℝ) ≤ 2 * n ^ (-(1 : ℝ) / 40) := by
    have h1 : 1 / (M : ℝ) ≤ 1 / ((1 / 2 : ℝ) * n ^ ((3 : ℝ) / 20)) :=
      one_div_le_one_div_of_le (by positivity) hM_ge_half
    have h2 : 1 / ((1 / 2 : ℝ) * n ^ ((3 : ℝ) / 20)) = 2 * n ^ (-(3 : ℝ) / 20) := by
      rw [neg_div, Real.rpow_neg hn_pos.le]; field_simp
    have h3 : n ^ (-(3 : ℝ) / 20) ≤ n ^ (-(1 : ℝ) / 40) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [h1.trans_eq h2, mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv_r : 1 / (r : ℝ) ≤ n ^ (-(1 : ℝ) / 40) := by
    have h1 : 2 * (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_large.le
    have h2 : 1 / (r : ℝ) ≤ 1 / (2 * (M : ℝ)) := one_div_le_one_div_of_le (by positivity) h1
    linarith [show 1 / (2 * (M : ℝ)) = (1 / 2 : ℝ) * (1 / (M : ℝ)) by ring]
  have hδ_pow : δ ≤ 203 * n ^ (-(1 : ℝ) / 40) := by
    have h1 : 1 / Real.sqrt n ≤ n ^ (-(1 : ℝ) / 40) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc
      δ ≤ 203 / Real.sqrt n := hδ_le
      _ = 203 * (1 / Real.sqrt n) := by ring
      _ ≤ 203 * n ^ (-(1 : ℝ) / 40) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hη_pow40 : η ≤ 2 * n ^ (-(1 : ℝ) / 40) := by
    have h1 : n ^ (-(3 : ℝ) / 40) ≤ n ^ (-(1 : ℝ) / 40) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
  -- Nonzero character bound for `tildeP`
  have hchar_nz (k : ℤ) (hk : (k : ZMod r) ≠ 0) : ‖residueChar (k : ZMod r) tildeP‖ ≤ 2 * δ := by
    calc
      ‖residueChar (k : ZMod r) tildeP‖ ≤ ‖residueChar (k : ZMod r) P‖ :=
        norm_residueChar_product_reflectMean_le (k : ZMod r) p (fun i => (hp i).degree_le)
      _ = ‖residueFourier (fun x => (residueLaw r P x : ℂ)) (k : ZMod r)‖ := by rw [residueChar_eq_fourier]
      _ ≤ 2 * totalVariation (residueLaw r P) (residueUniform r) := residueFourier_nonzero_tv _ _ hk
      _ = 2 * δ := by rw [residueLaw_totalVariation hP]
  -- Step 1: Cross-term upper bound (eq. (24))
  have hcross_upper :
      2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP ≤
        2 * Real.sqrt (V / 12) + (10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
    have hmean_tilde : scaledMean r tildeP = n / 2 := scaledMean_reflectMean_prod hr' p hp
    -- Express the cross expectation as `∑' k : ℤ, sawtoothSmoothCoeff η k * centeredResidueMoment k tildeP`
    have hhasSum : HasSum
        (fun k : ℤ => sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP)
        ((polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP : ℝ) : ℂ) := by
      have hs (s : ℕ) : HasSum
          (fun k : ℤ => sawtoothSmoothCoeff η k *
            (((tildeP.coeff s * ((s : ℝ) / r - scaledMean r tildeP) : ℝ) : ℂ) *
              ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r))))
          ((tildeP.coeff s * (((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) : ℝ) : ℂ) := by
        have h1 := (sawtoothSmooth_fourier_hasSum hη_pos ((s : ℝ) / r)).mul_left
          ((tildeP.coeff s * ((s : ℝ) / r - n / 2) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul] at h1
        rw [show ((tildeP.coeff s * ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r) : ℝ) : ℂ) = ((tildeP.coeff s * (((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) : ℝ) : ℂ) by push_cast; ring] at h1
        refine h1.congr_fun (fun k => ?_)
        rw [hmean_tilde, exp_two_pi_I_div_eq_stdAddChar]; ring
      have htot := hasSum_sum (s := range ((m + 1) * r + 1)) (fun s _ => hs s)
      rw [← Complex.ofReal_sum, ← polynomialScore_range _ htildeP.degree_le] at htot
      refine htot.congr_fun (fun k => ?_)
      rw [← mul_sum, centeredResidueMoment_range _ htildeP.degree_le]
    let K_low : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
    have hK_card : K_low.card ≤ 2 * M := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [card_erase_of_mem h0, Int.card_Icc]; omega
    have hK_nz : ∀ k ∈ K_low, (k : ZMod r) ≠ 0 := by
      intro k hk
      have hk0 : k ≠ 0 := (mem_erase.mp hk).1
      have hk_bd := mem_Icc.mp (mem_erase.mp hk).2
      intro hdiv
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
      have habs : (r : ℤ) ∣ |k| := by
        rcases hdiv with ⟨q, hq⟩; exact ⟨|q|, by rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg r)]⟩
      have hle := Int.le_of_dvd (abs_pos.mpr hk0) habs
      have habs_le : |k| ≤ M := abs_le.mpr hk_bd
      dsimp [M, n] at *; omega
    have hK_abs : ∀ k ∈ K_low, |(k : ℝ)| ≤ 2 * (M : ℝ) := by
      intro k hk
      have hk_bd := mem_Icc.mp (mem_erase.mp hk).2
      have h1 : |(k : ℝ)| ≤ (M : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk_bd.1, by exact_mod_cast hk_bd.2⟩
      linarith
    have hK_inj : ∀ k₁ ∈ K_low, ∀ k₂ ∈ K_low, (k₁ : ZMod r) = (k₂ : ZMod r) → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := mem_Icc.mp (mem_erase.mp hk₁).2
      have h2 := mem_Icc.mp (mem_erase.mp hk₂).2
      have hsub : ((k₁ - k₂ : ℤ) : ZMod r) = 0 := by push_cast; exact sub_eq_zero.mpr heq
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
      by_contra hne
      have hpos : 0 < |k₁ - k₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have habs_sub : (r : ℤ) ∣ |k₁ - k₂| := by
        rcases hsub with ⟨q, hq⟩; exact ⟨|q|, by rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg r)]⟩
      have hle := Int.le_of_dvd hpos habs_sub
      have hbd : |k₁ - k₂| ≤ 2 * (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      dsimp [M, n] at *; omega
    -- Split `hhasSum` into `K_low` and `K_lowᶜ` (i.e. `M < k.natAbs`, since `k = 0` has coeff `0`)
    have hterm_tail (k : ℤ) (hk : k ∉ K_low) :
        ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ ≤
          (4 * Real.pi * A) * (if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [sawtoothSmoothCoeff]
      · have hgt : M < k.natAbs := by
          by_contra hle; push Not at hle
          apply hk; rw [mem_erase, mem_Icc]
          exact ⟨hk0, by omega, by omega⟩
        rw [ite_eq_left hgt, norm_mul]
        have hb := norm_centeredResidueMoment_prod_le hr' (fun i => reflectMean r (p i))
          (fun i => (hp i).reflectMean) k
        have hA_rm : totalResidueMoment r (fun i => reflectMean r (p i)) = A := by
          unfold totalResidueMoment A
          apply sum_congr rfl; intro i _
          have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
          rw [residueMoment_singleton hr' (hp i).reflectMean, residueMoment_singleton hr' (hp i),
            polynomialScore_range _ (hp i).reflectMean.degree_le, polynomialScore_range _ (hp i).degree_le]
          have href : ∑ s ∈ range (r + 1), ((p i).reflect r).coeff s * interiorMoment ((s : ℝ) / r) =
              ∑ s ∈ range (r + 1), (p i).coeff s * interiorMoment ((s : ℝ) / r) := by
            rw [← sum_range_reflect (fun s => (p i).coeff s * interiorMoment ((s : ℝ) / r)) (r + 1)]
            apply sum_congr rfl; intro s hs
            have hs' : s ≤ r := Nat.le_of_lt_succ (mem_range.mp hs)
            rw [coeff_reflect, revAt_le hs', show r + 1 - 1 - s = r - s by omega]
            congr 1; unfold interiorMoment; rw [Nat.cast_sub hs']; field_simp [hr0]; ring
          have hexp : ∀ s ∈ range (r + 1), (reflectMean r (p i)).coeff s * interiorMoment ((s : ℝ) / r) =
              (1 / 2 : ℝ) * ((p i).coeff s * interiorMoment ((s : ℝ) / r)) +
                (1 / 2 : ℝ) * (((p i).reflect r).coeff s * interiorMoment ((s : ℝ) / r)) := by
            intro s _; simp only [reflectMean, coeff_C_mul, coeff_add]; ring
          rw [sum_congr rfl hexp, sum_add_distrib, ← mul_sum, ← mul_sum, href]; ring
        rw [hA_rm] at hb
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [habs] at hb
        calc
          ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖
            ≤ ‖sawtoothSmoothCoeff η k‖ * (4 * Real.pi * (k.natAbs : ℝ) * A) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = (4 * Real.pi * A) * ((k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖) := by ring
    obtain ⟨htail_sum, htail_le⟩ := sawtoothSmoothCoeff_tail_le hη_pos (by dsimp [M, n] at *; omega : 1 ≤ M)
    have hnorm_sum : Summable (fun k : ℤ => ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖) := by
      have hdom : Summable (fun k : ℤ =>
          (if k ∈ K_low then ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ else 0) +
          (4 * Real.pi * A) * (if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0)) :=
        (summable_of_ne_finset_zero (s := K_low) (fun k hk => by rw [ite_eq_right hk])).add
          (htail_sum.mul_left _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      by_cases hk : k ∈ K_low
      · rw [ite_eq_left hk]; linarith [show 0 ≤ (4 * Real.pi * A) * (if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) by split_ifs <;> positivity]
      · rw [ite_eq_right hk, zero_add]; exact hterm_tail k hk
    have hnorm_total :
        polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP ≤
          (∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖) +
            (4 * Real.pi * A) * (1 / (η ^ 4 * (M : ℝ) ^ 3)) := by
      have h1 : polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP ≤
          ∑' k : ℤ, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ := by
        calc
          _ ≤ ‖((polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
          _ = ‖∑' k : ℤ, sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ := by rw [hhasSum.tsum_eq]
          _ ≤ ∑' k : ℤ, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
      have hsplit_tsum : ∑' k : ℤ, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ ≤
          (∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖) +
          ∑' k : ℤ, (4 * Real.pi * A) * (if M < k.natAbs then (k.natAbs : ℝ) * ‖sawtoothSmoothCoeff η k‖ else 0) := by
        have hdom_sum : Summable (fun k : ℤ => if k ∈ K_low then ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ else 0) :=
          summable_of_ne_finset_zero (s := K_low) (fun k hk => by rw [ite_eq_right hk])
        have h2 := Summable.tsum_le_tsum (fun k => by
          by_cases hk : k ∈ K_low
          · rw [ite_eq_left hk]
            exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by split_ifs <;> positivity))
          · rw [ite_eq_right hk, zero_add]; exact hterm_tail k hk) hnorm_sum (hdom_sum.add (htail_sum.mul_left (4 * Real.pi * A)))
        have htsum_K : (∑' k : ℤ, if k ∈ K_low then ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ else 0) =
            ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ := by
          rw [tsum_eq_sum (s := K_low) (fun k hk => by rw [ite_eq_right hk])]
          apply sum_congr rfl; intro k hk; rw [ite_eq_left hk]
        rw [hdom_sum.tsum_add (htail_sum.mul_left (4 * Real.pi * A)), htsum_K] at h2
        exact h2
      rw [tsum_mul_left] at hsplit_tsum
      exact h1.trans (hsplit_tsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left htail_le (by positivity)) _))
    -- Bound the `K_low` sum via Cauchy–Schwarz + Lemma 6.1
    have hlow_cs :
        ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k * centeredResidueMoment (k : ZMod r) tildeP‖ ≤
          Real.sqrt (V / 12) + (1 / Real.sqrt 12) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) := by
      simp_rw [norm_mul]
      have hl2_sum : Summable (fun k : ℤ => ‖sawtoothSmoothCoeff η k‖ ^ 2) := by
        have hdom : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
          have h1 := (Real.summable_one_div_nat_pow.mpr one_lt_two)
          have h2 : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
            refine (summable_int_iff_summable_nat_and_neg (f := fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)).mpr ?_
            exact ⟨Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp) h1,
              Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp) h1⟩
          exact (h2.mul_left (1 / (4 * Real.pi ^ 2))).congr (fun k => by split_ifs <;> ring)
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hdom
        by_cases hk : k = 0
        · subst hk; simp [sawtoothSmoothCoeff]
        · simp only [sawtoothSmoothCoeff, hk, ite_false, norm_mul, norm_div, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, abs_pow, Complex.norm_ofNat, Complex.norm_intCast, abs_of_pos Real.pi_pos]
          have h1 : 1 / (2 * Real.pi * |(k : ℝ)|) * |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 ≤ 1 / (2 * Real.pi * |(k : ℝ)|) :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (realSinc_abs_le_one _))
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [div_pow, one_pow, mul_pow, mul_pow, sq_abs]; norm_num)
      have hK_l2 : ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ ^ 2 ≤ 1 / 12 :=
        (hl2_sum.sum_le_tsum K_low (fun _ _ => sq_nonneg _)).trans (sawtoothSmoothCoeff_l2_le η)
      have hcs2 := sum_mul_sq_le_sq_mul_sq K_low
        (fun k => ‖sawtoothSmoothCoeff η k‖) (fun k => ‖centeredResidueMoment (k : ZMod r) tildeP‖)
      have hcs_sqrt : ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖ ≤
          Real.sqrt (1 / 12) * Real.sqrt (∑ k ∈ K_low, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) := by
        have h1 : (∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖) ^ 2 ≤
            (Real.sqrt (1 / 12) * Real.sqrt (∑ k ∈ K_low, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
          exact hcs2.trans (mul_le_mul_of_nonneg_right hK_l2 (sum_nonneg (fun _ _ => sq_nonneg _)))
        have hnn1 : 0 ≤ ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖ :=
          sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hnn2 : 0 ≤ Real.sqrt (1 / 12) * Real.sqrt (∑ k ∈ K_low, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) :=
          by positivity
        nlinarith [sq_nonneg ((∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖) -
          Real.sqrt (1 / 12) * Real.sqrt (∑ k ∈ K_low, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2))]
      have h61 := low_frequency_reflection hm hr p hp hH K_low hK_card hK_nz hK_abs hK_inj
      calc
        ∑ k ∈ K_low, ‖sawtoothSmoothCoeff η k‖ * ‖centeredResidueMoment (k : ZMod r) tildeP‖
          ≤ Real.sqrt (1 / 12) * (Real.sqrt V + (10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) :=
            hcs_sqrt.trans (mul_le_mul_of_nonneg_left h61 (Real.sqrt_nonneg _))
        _ = Real.sqrt (V / 12) + (1 / Real.sqrt 12) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) := by
            rw [mul_add, ← Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
            congr 1; ring_nf
    -- Simplify `1 / (η^4 * M^3) = 1 / M ≤ 2 * n^{-1/40}`
    have hη4M3 : η ^ 4 * (M : ℝ) ^ 3 = (M : ℝ) := by
      have hη4 : η ^ 4 = (M : ℝ) ^ (-(2 : ℝ)) := by
        dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
      rw [hη4, Real.rpow_neg hM_pos.le, Real.rpow_two]; field_simp [hM_pos.ne']
    have htail_num : (4 * Real.pi * A) * (1 / (η ^ 4 * (M : ℝ) ^ 3)) ≤ (10 ^ 6 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
      rw [hη4M3]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h1 : 4 * Real.pi * A ≤ 4 * 4 * 20488 := by nlinarith [hA_le, hA_nn, hpi]
      calc
        (4 * Real.pi * A) * (1 / (M : ℝ)) ≤ (4 * 4 * 20488) * (2 * n ^ (-(1 : ℝ) / 40)) :=
          mul_le_mul h1 hinv_M (by positivity) (by norm_num)
        _ ≤ (10 ^ 6 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
          have : (0 : ℝ) ≤ n ^ (-(1 : ℝ) / 40) := by positivity
          linarith only [this]
    have hsqrt12 : (1 : ℝ) / Real.sqrt 12 ≤ 1 / 3 := by
      rw [one_div_le_one_div (Real.sqrt_pos.mpr (by norm_num)) (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
    have h2 : (1 / Real.sqrt 12) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) ≤ (1 / 3 : ℝ) * ((10 ^ 8 : ℝ) * n ^ (-(1 : ℝ) / 40)) :=
      mul_le_mul_of_nonneg_right hsqrt12 (by positivity)
    linarith
  -- Step 2: Lower bound on `E[h(T̃ + Z)^2]`
  have hsq_lower :
      1 / 12 - 100 * n ^ (-(1 : ℝ) / 40) ≤
        polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP := by
    have hhasSum : HasSum
        (fun k : ℤ =>
          (if k = 0 then (1 / 12 : ℂ)
           else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ)) *
            residueChar (k : ZMod r) tildeP)
        ((polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP : ℝ) : ℂ) := by
      have hs (s : ℕ) : HasSum
          (fun k : ℤ =>
            (if k = 0 then (1 / 12 : ℂ)
             else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ)) *
              ((tildeP.coeff s : ℂ) * ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r))))
          ((tildeP.coeff s * smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z)) : ℝ) : ℂ) := by
        have h1 := (sawtoothSqSmooth_fourier_hasSum (η := η) ((s : ℝ) / r)).mul_left (tildeP.coeff s : ℂ)
        rw [← Complex.ofReal_mul] at h1
        refine h1.congr_fun (fun k => ?_)
        rw [exp_two_pi_I_div_eq_stdAddChar]; ring
      have htot := hasSum_sum (s := range ((m + 1) * r + 1)) (fun s _ => hs s)
      rw [← Complex.ofReal_sum, ← polynomialScore_range _ htildeP.degree_le] at htot
      refine htot.congr_fun (fun k => ?_)
      rw [← mul_sum, residueChar_range _ htildeP.degree_le]
    have h0_char : residueChar (0 : ZMod r) tildeP = 1 := by
      rw [residueChar, AddChar.map_zero_eq_one, eval₂_at_one, htildeP.eval_one]; simp
    have hsub0 : HasSum
        (fun k : ℤ =>
          (if k = 0 then (0 : ℂ)
           else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ) *
              residueChar (k : ZMod r) tildeP))
        (((polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - 1 / 12 : ℝ) : ℂ)) := by
      have h1 := hasSum_ite_eq (0 : ℤ) ((1 / 12 : ℝ) : ℂ)
      have h2 := hhasSum.sub h1
      rw [Complex.ofReal_sub]
      refine h2.congr_fun (fun k => ?_)
      by_cases hk : k = 0
      · subst hk; simp [h0_char]
      · simp [hk]
    -- Bound norm of each `k ≠ 0` term by `((if (k : ZMod r) = 0 then 1 else 2 δ) * (1 / (2 π^2 k^2)))`
    have hdom_nz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
      have hnat := Real.summable_one_div_nat_pow.mpr one_lt_two
      have hint : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) :=
        (summable_int_iff_summable_nat_and_neg (f := fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)).mpr
          ⟨Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp) hnat,
           Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp) hnat⟩
      exact (hint.mul_left (1 / (2 * Real.pi ^ 2))).congr (fun k => by split_ifs <;> ring)
    have hdiv_sum : Summable (fun k : ℤ => if k ≠ 0 ∧ (k : ZMod r) = 0 then 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun k => by by_cases hk : k = 0 <;> simp [hk]; split_ifs; exact le_rfl; positivity) hdom_nz
    have hdiv_le : (∑' k : ℤ, if k ≠ 0 ∧ (k : ZMod r) = 0 then 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) else 0) ≤
        1 / (6 * (r : ℝ) ^ 2) := by
      have h1 : (∑' q : ℤ, (1 / (r : ℝ) ^ 2) * (if q = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (q : ℝ) ^ 2))) =
          1 / (6 * (r : ℝ) ^ 2) := by
        rw [tsum_mul_left, tsum_inv_two_pi_sq_k_sq]; ring
      rw [← h1]
      refine hdiv_sum.tsum_le_of_sum_le (fun s => ?_)
      let s_div := s.filter (fun k : ℤ => k ≠ 0 ∧ (k : ZMod r) = 0)
      have hfilt : (∑ k ∈ s, if k ≠ 0 ∧ (k : ZMod r) = 0 then 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) else 0) =
          ∑ k ∈ s_div, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
        rw [sum_filter]
      rw [hfilt]
      let q_set : Finset ℤ := s_div.image (fun k => k / (r : ℤ))
      have hinj : Set.InjOn (fun k : ℤ => k / (r : ℤ)) (s_div : Set ℤ) := by
        intro a ha b hb hab
        have ha' := (mem_filter.mp (mem_coe.mp ha)).2.2
        have hb' := (mem_filter.mp (mem_coe.mp hb)).2.2
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha' hb'
        have ha_eq := Int.mul_ediv_cancel' ha'
        have hb_eq := Int.mul_ediv_cancel' hb'
        dsimp only at hab
        calc a = (r : ℤ) * (a / (r : ℤ)) := ha_eq.symm
          _ = (r : ℤ) * (b / (r : ℤ)) := by rw [hab]
          _ = b := hb_eq
      have hrewrite : (∑ k ∈ s_div, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) =
          ∑ q ∈ q_set, (1 / (r : ℝ) ^ 2) * (if q = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (q : ℝ) ^ 2)) := by
        rw [Finset.sum_image hinj]
        apply sum_congr rfl; intro k hk
        have hk' := (mem_filter.mp hk).2
        have hdvd : (r : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k r).mp hk'.2
        have hk_eq : (r : ℤ) * (k / (r : ℤ)) = k := Int.mul_ediv_cancel' hdvd
        have hq_ne : k / (r : ℤ) ≠ 0 := fun h0 => hk'.1 (by rw [← hk_eq, h0, mul_zero])
        rw [ite_eq_right hq_ne]
        have hk_cast : (k : ℝ) = (r : ℝ) * ((k / (r : ℤ) : ℤ) : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hk_eq.symm; push_cast at this; exact this
        rw [hk_cast]; field_simp [hr_pos.ne', Real.pi_ne_zero, Int.cast_ne_zero.mpr hq_ne]
      rw [hrewrite]
      exact (hdom_nz.mul_left (1 / (r : ℝ) ^ 2)).sum_le_tsum q_set (fun _ _ => by split_ifs <;> positivity)
    have hpt_bd (k : ℤ) :
        ‖(if k = 0 then (0 : ℂ)
          else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ) *
            residueChar (k : ZMod r) tildeP)‖ ≤
        (2 * δ) * (if k = 0 then (0 : ℝ) else 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) +
        (if k ≠ 0 ∧ (k : ZMod r) = 0 then 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) else 0) := by
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ite_eq_right hk, ite_eq_right hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hsinc : (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 ≤ 1 := by
          have h1 : |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 ≤ 1 :=
            pow_le_one₀ (abs_nonneg _) (realSinc_abs_le_one _)
          rwa [show |realSinc (Real.pi * (k : ℝ) * η / 2)| ^ 4 = (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h1
        have hcoef : (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 ≤
            1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := mul_le_of_le_one_right (by positivity) hsinc
        by_cases hmod : (k : ZMod r) = 0
        · rw [ite_eq_left ⟨hk, hmod⟩]
          have hch := norm_residueChar_le_one (k : ZMod r) htildeP
          have hnn : 0 ≤ (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 :=
            mul_nonneg (by positivity) (Even.pow_nonneg (by decide : Even 4) _)
          have h1 := mul_le_of_le_one_right hnn hch
          linarith only [h1, hcoef, show 0 ≤ 2 * δ * (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) by positivity]
        · rw [ite_eq_right (fun h => hmod h.2), add_zero]
          have hch := hchar_nz k hmod
          calc
            _ ≤ (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (2 * δ) :=
                mul_le_mul hcoef hch (norm_nonneg _) (by positivity)
            _ = (2 * δ) * (1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by ring
    have hnorm_sum : Summable (fun k : ℤ => ‖(if k = 0 then (0 : ℂ)
        else (((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (realSinc (Real.pi * (k : ℝ) * η / 2)) ^ 4 : ℝ) : ℂ) *
          residueChar (k : ZMod r) tildeP)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_bd ((hdom_nz.mul_left (2 * δ)).add hdiv_sum)
    have herr_abs : |polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - 1 / 12| ≤
        (2 * δ) * (1 / 6) + 1 / (6 * (r : ℝ) ^ 2) := by
      have h1 : |polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - 1 / 12| =
          ‖(((polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - 1 / 12 : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h1, ← hsub0.tsum_eq]
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
      have h2 := Summable.tsum_le_tsum hpt_bd hnorm_sum ((hdom_nz.mul_left (2 * δ)).add hdiv_sum)
      rw [(hdom_nz.mul_left (2 * δ)).tsum_add hdiv_sum, tsum_mul_left, tsum_inv_two_pi_sq_k_sq] at h2
      linarith
    have hr2 : 1 / (6 * (r : ℝ) ^ 2) ≤ 1 * n ^ (-(1 : ℝ) / 40) := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      have h1 : 1 / (r : ℝ) ^ 2 ≤ 1 / (r : ℝ) :=
        one_div_le_one_div_of_le hr_pos (by nlinarith only [hr1])
      have h6 : 1 / (6 * (r : ℝ) ^ 2) = (1 / 6 : ℝ) * (1 / (r : ℝ) ^ 2) := by ring
      linarith only [h1, hinv_r, h6, show (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2 by positivity]
    have hlow := (abs_le.mp herr_abs).1
    linarith
  -- Step 3: Triangle probability bound: `P(dist(T̃, ℤ) ≤ t) ≤ 8 t + 2 / r + 4 δ`
  have htri_prob :
      polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) tildeP ≤
        8 * t + 2 / (r : ℝ) + 4 * δ := by
    -- Pointwise: `(if distToInt y ≤ t then 1 else 0) ≤ 2 * periodicTriangle t y`
    have hpt_tri (s : ℕ) : (if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) ≤
        2 * periodicTriangle t ((s : ℝ) / r) := by
      unfold periodicTriangle
      by_cases h : distToInt ((s : ℝ) / r) ≤ t
      · rw [ite_eq_left h]
        have h1 : distToInt ((s : ℝ) / r) / (2 * t) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [le_max_right (0 : ℝ) (1 - distToInt ((s : ℝ) / r) / (2 * t))]
      · rw [ite_eq_right h]; linarith [le_max_left (0 : ℝ) (1 - distToInt ((s : ℝ) / r) / (2 * t))]
    have hle2 : polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) tildeP ≤
        2 * polynomialScore (fun s => periodicTriangle t ((s : ℝ) / r)) tildeP := by
      rw [polynomialScore_range _ htildeP.degree_le, polynomialScore_range _ htildeP.degree_le, mul_sum]
      apply sum_le_sum; intro s _
      have := mul_le_mul_of_nonneg_left (hpt_tri s) (htildeP.nonneg s)
      linarith
    -- Fourier expansion of `polynomialScore (periodicTriangle t) tildeP`
    have hhasSum : HasSum
        (fun k : ℤ => (periodicTriangleCoeff t k : ℂ) * residueChar (k : ZMod r) tildeP)
        ((polynomialScore (fun s => periodicTriangle t ((s : ℝ) / r)) tildeP : ℝ) : ℂ) := by
      have hs (s : ℕ) : HasSum
          (fun k : ℤ => (periodicTriangleCoeff t k : ℂ) *
            ((tildeP.coeff s : ℂ) * ZMod.stdAddChar ((k : ZMod r) * (s : ZMod r))))
          ((tildeP.coeff s * periodicTriangle t ((s : ℝ) / r) : ℝ) : ℂ) := by
        have h1 := (periodicTriangle_fourier_hasSum ht_pos ht_lt ((s : ℝ) / r)).mul_left (tildeP.coeff s : ℂ)
        rw [← Complex.ofReal_mul] at h1
        refine h1.congr_fun (fun k => ?_)
        rw [exp_two_pi_I_div_eq_stdAddChar]; ring
      have htot := hasSum_sum (s := range ((m + 1) * r + 1)) (fun s _ => hs s)
      rw [← Complex.ofReal_sum, ← polynomialScore_range _ htildeP.degree_le] at htot
      refine htot.congr_fun (fun k => ?_)
      rw [← mul_sum, residueChar_range _ htildeP.degree_le]
    -- Grid Poisson summation: `∑' k with r ∣ k, periodicTriangleCoeff t k = (1/r) ∑ j : Fin r, periodicTriangle t (j/r)`
    have hgrid_hasSum : HasSum
        (fun k : ℤ => if (k : ZMod r) = 0 then periodicTriangleCoeff t k else 0)
        ((1 / (r : ℝ)) * ∑ j : Fin r, periodicTriangle t ((j.val : ℝ) / r)) := by
      have hj (j : Fin r) : HasSum
          (fun k : ℤ => (periodicTriangleCoeff t k : ℂ) * ZMod.stdAddChar ((k : ZMod r) * (j.val : ZMod r)))
          (periodicTriangle t ((j.val : ℝ) / r) : ℂ) := by
        refine (periodicTriangle_fourier_hasSum ht_pos ht_lt ((j.val : ℝ) / r)).congr_fun (fun k => ?_)
        rw [exp_two_pi_I_div_eq_stdAddChar]
      have hsum_j := (hasSum_sum (s := (univ : Finset (Fin r))) (fun j _ => hj j)).mul_left (1 / (r : ℂ))
      have hre := hsum_j.map Complex.reCLM Complex.reCLM.continuous
      have hrhs_re : Complex.reCLM ((1 / (r : ℂ)) * ∑ j : Fin r, (periodicTriangle t ((j.val : ℝ) / r) : ℂ)) =
          (1 / (r : ℝ)) * ∑ j : Fin r, periodicTriangle t ((j.val : ℝ) / r) := by
        rw [← Complex.ofReal_sum, show (1 / (r : ℂ)) = ((1 / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hrhs_re] at hre
      refine hre.congr_fun (fun k => ?_)
      simp only [Function.comp_apply, Complex.reCLM_apply, ← mul_sum]
      have hchar_sum : (∑ j : Fin r, ZMod.stdAddChar ((k : ZMod r) * (j.val : ZMod r))) =
          if (k : ZMod r) = 0 then (r : ℂ) else 0 := by
        have hbij : (∑ j : Fin r, ZMod.stdAddChar ((k : ZMod r) * (j.val : ZMod r))) =
            ∑ x : ZMod r, ZMod.stdAddChar ((k : ZMod r) * x) := by
          refine Fintype.sum_equiv (ZMod.finEquiv r).toEquiv _ _ (fun j => ?_)
          congr 2
          cases r with
          | zero => exact absurd rfl (NeZero.ne 0)
          | succ r' => let j' : ZMod (r' + 1) := j; exact ZMod.natCast_zmod_val j'
        rw [hbij]; simp_rw [mul_comm (k : ZMod r)]; exact residue_char_sum (k : ZMod r)
      rw [hchar_sum]
      by_cases hk : (k : ZMod r) = 0
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
        rw [show (1 / (r : ℂ)) * ((periodicTriangleCoeff t k : ℂ) * (r : ℂ)) = (periodicTriangleCoeff t k : ℂ) by
          field_simp [hrC], Complex.ofReal_re]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero, Complex.zero_re]
    have htri_sum := (periodicTriangleCoeff_hasSum_one ht_pos ht_lt).summable
    have hpt_bd (k : ℤ) :
        ‖(periodicTriangleCoeff t k : ℂ) * residueChar (k : ZMod r) tildeP‖ ≤
          (if (k : ZMod r) = 0 then periodicTriangleCoeff t k else 0) +
            (2 * δ) * periodicTriangleCoeff t k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicTriangleCoeff_nonneg ht_pos k)]
      by_cases hk : (k : ZMod r) = 0
      · rw [ite_eq_left hk]
        have := mul_le_of_le_one_right (periodicTriangleCoeff_nonneg ht_pos k) (norm_residueChar_le_one (k : ZMod r) htildeP)
        linarith [show 0 ≤ 2 * δ * periodicTriangleCoeff t k by have := periodicTriangleCoeff_nonneg ht_pos k; positivity]
      · rw [ite_eq_right hk, zero_add]
        have := mul_le_mul_of_nonneg_left (hchar_nz k hk) (periodicTriangleCoeff_nonneg ht_pos k)
        linarith
    have hnorm_sum : Summable (fun k : ℤ => ‖(periodicTriangleCoeff t k : ℂ) * residueChar (k : ZMod r) tildeP‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_bd (hgrid_hasSum.summable.add (htri_sum.mul_left _))
    have htri_le : polynomialScore (fun s => periodicTriangle t ((s : ℝ) / r)) tildeP ≤
        4 * t + 1 / (r : ℝ) + 2 * δ := by
      have h1 : polynomialScore (fun s => periodicTriangle t ((s : ℝ) / r)) tildeP ≤
          ∑' k : ℤ, ‖(periodicTriangleCoeff t k : ℂ) * residueChar (k : ZMod r) tildeP‖ := by
        calc
          _ ≤ ‖((polynomialScore (fun s => periodicTriangle t ((s : ℝ) / r)) tildeP : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
          _ = ‖∑' k : ℤ, (periodicTriangleCoeff t k : ℂ) * residueChar (k : ZMod r) tildeP‖ := by rw [hhasSum.tsum_eq]
          _ ≤ _ := norm_tsum_le_tsum_norm hnorm_sum
      have h2 := Summable.tsum_le_tsum hpt_bd hnorm_sum (hgrid_hasSum.summable.add (htri_sum.mul_left _))
      rw [hgrid_hasSum.summable.tsum_add (htri_sum.mul_left _), hgrid_hasSum.tsum_eq,
        tsum_mul_left, (periodicTriangleCoeff_hasSum_one ht_pos ht_lt).tsum_eq, mul_one] at h2
      have hgrid := periodicTriangle_grid_avg_le (by omega : 1 ≤ r) ht_pos
      linarith only [h1, h2, hgrid]
    have h2r : 2 * (1 / (r : ℝ)) = 2 / (r : ℝ) := by ring
    linarith only [hle2, htri_le, h2r]
  -- Step 4: Average the orbit inequalities over all `xs : Fin (m + 1) → Fin (r + 1)`
  have horbit_avg :
      1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - η -
        (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) tildeP +
          2 * η * A / t ^ 2) ≤
      A + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP := by
    let wt (xs : Fin (m + 1) → Fin (r + 1)) : ℝ := ∏ i, (p i).coeff (xs i).val
    have hwt_nn (xs : Fin (m + 1) → Fin (r + 1)) : 0 ≤ wt xs :=
      prod_nonneg (fun i _ => (hp i).nonneg _)
    have hwt_sum : ∑ xs : Fin (m + 1) → Fin (r + 1), wt xs = 1 := by
      dsimp [wt]; rw [← Fintype.prod_sum (fun i (x : Fin (r + 1)) => (p i).coeff x.val)]
      refine prod_eq_one (fun i _ => ?_)
      rw [Fin.sum_univ_eq_sum_range (fun k => (p i).coeff k)]; exact (hp i).sum_coeff
    -- For every `xs`, prove the unified orbit inequality
    have hper_orbit (xs : Fin (m + 1) → Fin (r + 1)) :
        let orb := ∏ i, orbitPoly (xs i)
        let A_O := ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))
        1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) orb - η -
          (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) orb +
            2 * η * A_O / t ^ 2) ≤
        A_O + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) orb := by
      intro orb A_O
      have hA_O_nn : 0 ≤ A_O := sum_nonneg (fun i _ => by have := gridRadius_bounds hr' (xs i); nlinarith)
      have horb_law : IsLaw ((m + 1) * r) orb := by
        simpa using IsLaw.prod (s := univ) (fun i _ => orbitPoly_isLaw (xs i))
      have hprob_nn : 0 ≤ polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) orb := by
        rw [polynomialScore_range _ horb_law.degree_le]
        exact sum_nonneg (fun s _ => mul_nonneg (horb_law.nonneg s) (by split_ifs <;> norm_num))
      by_cases hlarge : ∃ i₀ : Fin (m + 1), η ≤ gridRadius r (xs i₀)
      · have h1 := orbit_rounding_large_radius hr' xs hη_pos (by linarith) hlarge
        have hpen_nn : 0 ≤ (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) orb +
            2 * η * A_O / t ^ 2) := by positivity
        linarith
      · push Not at hlarge
        have h1 := orbit_nonneg_always hr' xs η
        have h2 := orbit_chebyshev_small_radii hr' xs hη_pos ht_pos hlarge
        -- On any orbit, `smoothAvg η (sawtoothSq) ≤ 1/4`
        have hsq_le : polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) orb ≤ 1 / 4 := by
          rw [polynomialScore_range _ horb_law.degree_le]
          calc
            ∑ s ∈ range ((m + 1) * r + 1), orb.coeff s * smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))
              ≤ ∑ s ∈ range ((m + 1) * r + 1), orb.coeff s * (1 / 4) := by
                apply sum_le_sum; intro s _
                refine mul_le_mul_of_nonneg_left ?_ (horb_law.nonneg s)
                -- `smoothAvg η` of a function `≤ 1/4` is `≤ 1/4`
                have hle4 : ∀ x : ℝ, unifAvg (fun u => sawtoothSq (x + η / 4 * u)) ≤ 1 / 4 := fun x => by
                  rw [show (1 / 4 : ℝ) = unifAvg (fun _ => 1 / 4) by unfold unifAvg; simp; ring]
                  exact unifAvg_mono_ae
                    (intervalIntegrable_of_measurable_bound (measurable_sawtoothSq.comp (measurable_const.add (measurable_const.mul measurable_id)))
                      (fun _ => by rw [abs_of_nonneg (sq_nonneg _)]; exact sawtoothSq_le _))
                    intervalIntegrable_const (Filter.Eventually.of_forall (fun _ _ => sawtoothSq_le _))
                -- Apply 3 more times via `abs` bound
                have hmeas_u (F : ℝ → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1 / 4) :
                    Measurable (fun x => unifAvg (fun u => F (x + η / 4 * u))) ∧
                    (∀ x, 0 ≤ unifAvg (fun u => F (x + η / 4 * u))) ∧
                    (∀ x, unifAvg (fun u => F (x + η / 4 * u)) ≤ 1 / 4) := by
                  refine ⟨?_, ?_, ?_⟩
                  · unfold unifAvg; refine Measurable.const_mul ?_ _
                    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
                    exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
                      ((hFm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).stronglyMeasurable))
                  · intro x; rw [show (0 : ℝ) = unifAvg (fun _ => 0) by unfold unifAvg; simp]
                    exact unifAvg_mono_ae intervalIntegrable_const
                      (intervalIntegrable_of_measurable_bound (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))
                        (fun u => by rw [abs_of_nonneg (hF0 _)]; exact hF1 _))
                      (Filter.Eventually.of_forall (fun _ _ => hF0 _))
                  · intro x; rw [show (1 / 4 : ℝ) = unifAvg (fun _ => 1 / 4) by unfold unifAvg; simp; ring]
                    exact unifAvg_mono_ae
                      (intervalIntegrable_of_measurable_bound (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))
                        (fun u => by rw [abs_of_nonneg (hF0 _)]; exact hF1 _))
                      intervalIntegrable_const (Filter.Eventually.of_forall (fun _ _ => hF1 _))
                have hu1 := hmeas_u sawtoothSq measurable_sawtoothSq (fun _ => sq_nonneg _) sawtoothSq_le
                have hu2 := hmeas_u _ hu1.1 hu1.2.1 hu1.2.2
                have hu3 := hmeas_u _ hu2.1 hu2.2.1 hu2.2.2
                have hu4 := hmeas_u _ hu3.1 hu3.2.1 hu3.2.2
                have h4 := hu4.2.2 ((s : ℝ) / r)
                convert h4 using 1
                unfold smoothAvg
                congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃; congr 1; funext u₄
                ring_nf
            _ = 1 / 4 := by rw [← sum_mul, horb_law.sum_coeff, one_mul]
        linarith
    have hsum_le := sum_le_sum (s := univ) (fun xs _ => mul_le_mul_of_nonneg_left (hper_orbit xs) (hwt_nn xs))
    -- Expand both sides using `polynomialScore_reflectMean_prod`, `totalResidueMoment_eq_orbit_sum`, `hwt_sum`
    have hlhs_eq :
        (∑ xs : Fin (m + 1) → Fin (r + 1), wt xs *
          (1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) (∏ i, orbitPoly (xs i)) - η -
            (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) (∏ i, orbitPoly (xs i)) +
              2 * η * (∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) / t ^ 2))) =
        1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) tildeP - η -
          (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) tildeP +
            2 * η * A / t ^ 2) := by
      have hterm (xs : Fin (m + 1) → Fin (r + 1)) :
          wt xs * (1 / 4 + polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) (∏ i, orbitPoly (xs i)) - η -
            (1 / 2 : ℝ) * (polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) (∏ i, orbitPoly (xs i)) +
              2 * η * (∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) / t ^ 2)) =
          wt xs * (1 / 4 - η) +
          wt xs * polynomialScore (fun s => smoothAvg η (fun z => sawtoothSq ((s : ℝ) / r + z))) (∏ i, orbitPoly (xs i)) -
          (1 / 2 : ℝ) * (wt xs * polynomialScore (fun s => if distToInt ((s : ℝ) / r) ≤ t then (1 : ℝ) else 0) (∏ i, orbitPoly (xs i))) -
          (η / t ^ 2) * (wt xs * ∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) := by ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hwt_sum, one_mul]
      rw [← polynomialScore_reflectMean_prod p hp, ← polynomialScore_reflectMean_prod p hp,
        ← totalResidueMoment_eq_orbit_sum hr' p hp]
      ring
    have hrhs_eq :
        (∑ xs : Fin (m + 1) → Fin (r + 1), wt xs *
          ((∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) +
            2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) (∏ i, orbitPoly (xs i)))) =
        A + 2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) tildeP := by
      have hterm (xs : Fin (m + 1) → Fin (r + 1)) :
          wt xs * ((∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) +
            2 * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) (∏ i, orbitPoly (xs i))) =
          wt xs * (∑ i, gridRadius r (xs i) * (1 - gridRadius r (xs i))) +
          2 * (wt xs * polynomialScore (fun s => ((s : ℝ) / r - n / 2) * sawtoothSmooth η ((s : ℝ) / r)) (∏ i, orbitPoly (xs i))) := by ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      rw [← totalResidueMoment_eq_orbit_sum hr' p hp, ← polynomialScore_reflectMean_prod p hp]
    rw [hlhs_eq, hrhs_eq] at hsum_le
    exact hsum_le
  -- Step 5: Assemble everything!
  -- `η / t^2 = η^{1/3} = t ≤ 2 n^{-1/40}`
  have hη_t2 : η / t ^ 2 = t := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le, div_eq_mul_inv, ← Real.rpow_neg hη_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one η]
    rw [← Real.rpow_add hη_pos]; norm_num
  have hpen_le : (1 / 2 : ℝ) * (8 * t + 2 / (r : ℝ) + 4 * δ + 2 * η * A / t ^ 2) ≤
      (10 ^ 6 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
    have h1 : 2 * η * A / t ^ 2 = 2 * A * t := by
      rw [show 2 * η * A / t ^ 2 = 2 * A * (η / t ^ 2) by ring, hη_t2]
    rw [h1]
    have h2 : 2 * A * t ≤ 2 * 20488 * (2 * n ^ (-(1 : ℝ) / 40)) :=
      mul_le_mul (by linarith) ht_pow ht_pos.le (by norm_num)
    have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
    have h2r : 2 / (r : ℝ) = 2 * (1 / (r : ℝ)) := by ring
    linarith only [h2, ht_pow, hinv_r, hδ_pow, h2r, hpos_rpow]
  -- Compare `2 √(V / 12)` with `2 √(V * v_r)`: `√(1/12) - √(v_r) ≤ 1 / r`
  have hsqrt_diff : 2 * Real.sqrt (V / 12) - 2 * Real.sqrt (V * targetVR r) ≤ 300 * n ^ (-(1 : ℝ) / 40) := by
    have hv_diff : 1 / 12 - targetVR r ≤ 1 / (4 * (r : ℝ)) := by
      unfold targetVR
      rw [div_sub_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hsq_le : Real.sqrt (1 / 12) - Real.sqrt (targetVR r) ≤ 1 / (r : ℝ) := by
      have h1 : 1 / 12 - targetVR r = (Real.sqrt (1 / 12) - Real.sqrt (targetVR r)) *
          (Real.sqrt (1 / 12) + Real.sqrt (targetVR r)) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (targetVR_nonneg hr)]
      have hsum_ge : 1 / 4 ≤ Real.sqrt (1 / 12) + Real.sqrt (targetVR r) := by
        have h12 : 1 / 4 ≤ Real.sqrt (1 / 12) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith only [h12, Real.sqrt_nonneg (targetVR r)]
      have hdiff_nn : 0 ≤ Real.sqrt (1 / 12) - Real.sqrt (targetVR r) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (targetVR_le_one_twelfth hr))
      have hmul : (Real.sqrt (1 / 12) - Real.sqrt (targetVR r)) * (1 / 4) ≤ 1 / (4 * (r : ℝ)) := by
        nlinarith only [h1, hv_diff, hsum_ge, hdiff_nn]
      have h4r : 1 / (4 * (r : ℝ)) = (1 / 4 : ℝ) * (1 / (r : ℝ)) := by ring
      linarith only [hmul, h4r]
    have hsqrtV_le : Real.sqrt V ≤ 144 := by rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith only [hV_le]⟩
    rw [show V / 12 = V * (1 / 12) by ring, Real.sqrt_mul hV_nn, Real.sqrt_mul hV_nn]
    have h1 : 2 * (Real.sqrt V * Real.sqrt (1 / 12)) - 2 * (Real.sqrt V * Real.sqrt (targetVR r)) =
        2 * Real.sqrt V * (Real.sqrt (1 / 12) - Real.sqrt (targetVR r)) := by ring
    rw [h1]
    have h2 : 2 * Real.sqrt V * (Real.sqrt (1 / 12) - Real.sqrt (targetVR r)) ≤ 2 * 144 * (1 / (r : ℝ)) :=
      mul_le_mul (by linarith only [hsqrtV_le]) hsq_le (sub_nonneg.mpr (Real.sqrt_le_sqrt (targetVR_le_one_twelfth hr))) (by norm_num)
    have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
    linarith only [h2, hinv_r, hpos_rpow]
  have hcrvr : targetCR r + targetVR r ≤ 1 / 3 := targetCR_add_targetVR_le hr
  have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
  linarith only [horbit_avg, hcross_upper, hsq_lower, htri_prob, hη_pow40, hpen_le, hsqrt_diff, hcrvr, hpos_rpow]

/-- **Lemma 6.2 (uniform lower bound on the variance deficit, eq. (23))**.
For all `m ≥ 1` (`n = m + 1 ≥ 2`) and `r ≥ 2`, if `H(S) ≥ log Z_{n,r}`, then
`A + 2 √(V v_r) ≥ c_r + v_r - C₆₂ n^{-1/40}` uniformly in `r`. -/
theorem uniform_variance_lower {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i)) :
    targetCR r + targetVR r - (10 ^ 9 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 40)) ≤
      totalResidueMoment r p + 2 * Real.sqrt (betweenRowVariance m r (∏ i, p i) * targetVR r) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℕ := Nat.floor (n ^ ((3 : ℝ) / 20))
  have hr' : 0 < r := by omega
  have hn_pos : 0 < n := by dsimp [n]; positivity
  by_cases hr_small : r ≤ 2 * M
  · have h1 := uniform_variance_lower_small_r hm hr p hp hH hr_small
    have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
    linarith
  · push Not at hr_small
    by_cases hM_big : 5000 ≤ M
    · exact uniform_variance_lower_large_r hm hr p hp hH hM_big hr_small
    · -- For `M < 5000`, `n^{3/20} < 5000`, so `n^{1/40} = (n^{3/20})^{1/6} < 5000 < 10^9`,
      -- hence `10^9 * n^{-1/40} > 1 ≥ c_r + v_r`, while RHS ≥ 0.
      push Not at hM_big
      have hM_lt : n ^ ((3 : ℝ) / 20) < 5000 := by
        have h1 : n ^ ((3 : ℝ) / 20) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (M : ℝ) + 1 ≤ 5000 := by exact_mod_cast hM_big
        linarith
      have hn40_lt : n ^ ((1 : ℝ) / 40) < 5000 := by
        have h1 : n ^ ((1 : ℝ) / 40) ≤ n ^ ((3 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by dsimp [n]; exact_mod_cast (show 1 ≤ m + 1 by omega)) (by norm_num)
        linarith
      have hbig : (1 : ℝ) ≤ (10 ^ 9 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
        rw [neg_div, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        linarith
      have hcrvr : targetCR r + targetVR r ≤ 1 / 3 := targetCR_add_targetVR_le hr
      have hA_nn : 0 ≤ totalResidueMoment r p := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
      have hsqrt_nn : 0 ≤ Real.sqrt (betweenRowVariance m r (∏ i, p i) * targetVR r) := Real.sqrt_nonneg _
      linarith

end BoundedSumEntropy
