import BoundedSumEntropy.ProductFrequencyBounds
import BoundedSumEntropy.ResidueMoments
import BoundedSumEntropy.FiniteGram
import BoundedSumEntropy.ShannonNormalizer

/-!
# Low-frequency reflection estimate (Lemma 6.1)

This file formalizes Lemma 6.1 (equations (21)–(22)) of the paper:
for any input tuple with `H(S) ≥ log Z_{n,r}`, the low-frequency centered
residue moments of the independently reflected product are controlled by the
between-row variance `V` up to an `O(n^{-1/40})` additive error uniform in `r`.
-/

noncomputable section

open Finset Polynomial Complex
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

/-- Normalized total interior moment `A = ∑ i, E[g(U_i)]`. -/
def totalResidueMoment {n : ℕ} (r : ℕ) (p : Fin n → ℝ[X]) : ℝ :=
  ∑ i, residueMoment r (p i)

/-- Total squared mean bias `B = ∑ i, (E[U_i] - 1/2)^2`. -/
def totalMeanBias {n : ℕ} (r : ℕ) (p : Fin n → ℝ[X]) : ℝ :=
  ∑ i, (scaledMean r (p i) - 1 / 2) ^ 2

/-- Between-row variance `V = Var(E[T | Y])` of the product law. -/
def betweenRowVariance (m r : ℕ) (P : ℝ[X]) : ℝ :=
  massVariance (rowMass (gridRows (m + 1) r P))
    (rowMean (gridRows (m + 1) r P) (gridTotal r))

/-- Centered residue moment of a product satisfies the Leibniz rule. -/
theorem centeredResidueMoment_mul {r a b : ℕ} [NeZero r] (k : ZMod r)
    {p q : ℝ[X]} (hp : IsLaw a p) (hq : IsLaw b q) :
    centeredResidueMoment k (p * q) =
      centeredResidueMoment k p * residueChar k q +
        residueChar k p * centeredResidueMoment k q := by
  unfold centeredResidueMoment
  change residueChar k (firstMomentPoly r (p * q)) -
      (scaledMean r (p * q) : ℂ) * residueChar k (p * q) =
    (residueChar k (firstMomentPoly r p) - (scaledMean r p : ℂ) * residueChar k p) *
      residueChar k q +
    residueChar k p *
      (residueChar k (firstMomentPoly r q) - (scaledMean r q : ℂ) * residueChar k q)
  rw [firstMomentPoly_mul, scaledMean_mul hp hq, residueChar_mul]
  have hadd : residueChar k (firstMomentPoly r p * q + p * firstMomentPoly r q) =
      residueChar k (firstMomentPoly r p) * residueChar k q +
        residueChar k p * residueChar k (firstMomentPoly r q) := by
    simp only [residueChar, eval₂_add, eval₂_mul]
  rw [hadd]
  push_cast
  ring

private theorem centeredResidueMoment_finset_prod {ι : Type*} [DecidableEq ι]
    {r : ℕ} [NeZero r] (k : ZMod r) (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, IsLaw r (p i)) :
    centeredResidueMoment k (∏ i ∈ s, p i) =
      ∑ i ∈ s, centeredResidueMoment k (p i) * ∏ j ∈ s.erase i, residueChar k (p j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    unfold centeredResidueMoment
    change residueChar k (firstMomentPoly r 1) - (scaledMean r 1 : ℂ) * residueChar k 1 = 0
    have h1 : firstMomentPoly r (1 : ℝ[X]) = 0 := by simp [firstMomentPoly]
    have h2 : scaledMean r (1 : ℝ[X]) = 0 := by
      simp [scaledMean, polynomialScore_range _ (by simp : (1 : ℝ[X]).natDegree ≤ 0)]
    simp [h1, h2, residueChar]
  | insert a s ha ih =>
    have hpa : IsLaw r (p a) := hp a (mem_insert_self _ _)
    have hps : ∀ j ∈ s, IsLaw r (p j) := fun j hj => hp j (mem_insert_of_mem hj)
    have hQ : IsLaw (s.card * r) (∏ j ∈ s, p j) := IsLaw.prod hps
    rw [prod_insert ha, centeredResidueMoment_mul k hpa hQ, ih hps]
    have hcharQ : residueChar k (∏ j ∈ s, p j) = ∏ j ∈ s, residueChar k (p j) :=
      map_prod (Polynomial.eval₂RingHom Complex.ofRealHom (ZMod.stdAddChar k)) p s
    rw [hcharQ, sum_insert ha, erase_insert ha]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hia : a ∉ s.erase i := fun h => ha (mem_of_mem_erase h)
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext j
      simp only [mem_erase, mem_insert]
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      by_cases hj : j = a <;> simp [hj, hne]
    rw [herase, prod_insert hia]
    ring

/-- Centered residue moment of a product equals `productFrequencyMoment`. -/
theorem centeredResidueMoment_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (k : ZMod r) (p : ι → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    centeredResidueMoment k (∏ i, p i) =
      productFrequencyMoment (fun i => residueChar k (p i))
        (fun i => centeredResidueMoment k (p i)) := by
  exact centeredResidueMoment_finset_prod k univ p (fun i _ => hp i)

/-- The residue characteristic function of any probability polynomial has modulus at most 1. -/
theorem norm_residueChar_le_one {r d : ℕ} [NeZero r] (k : ZMod r)
    {p : ℝ[X]} (hp : IsLaw d p) : ‖residueChar k p‖ ≤ 1 := by
  rw [residueChar_range k hp.degree_le]
  calc
    ‖∑ s ∈ range (d + 1), (p.coeff s : ℂ) * ZMod.stdAddChar (k * (s : ZMod r))‖
      ≤ ∑ s ∈ range (d + 1), ‖(p.coeff s : ℂ) * ZMod.stdAddChar (k * (s : ZMod r))‖ :=
        norm_sum_le _ _
    _ = ∑ s ∈ range (d + 1), p.coeff s := by
        apply sum_congr rfl; intro s _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg s),
          residue_char_norm, mul_one]
    _ = 1 := hp.sum_coeff

/-- Reflection preserves `residueMoment`. -/
private theorem residueMoment_reflectMean_aux {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    residueMoment r (reflectMean r p) = residueMoment r p := by
  have hrm : IsLaw r (reflectMean r p) := IsLaw.reflectMean hp
  rw [residueMoment_singleton hr hrm, residueMoment_singleton hr hp,
    polynomialScore_range _ hrm.degree_le, polynomialScore_range _ hp.degree_le]
  have href : ∑ k ∈ range (r + 1), (p.reflect r).coeff k * interiorMoment ((k : ℝ) / r) =
      ∑ k ∈ range (r + 1), p.coeff k * interiorMoment ((k : ℝ) / r) := by
    rw [← sum_range_reflect (fun k => p.coeff k * interiorMoment ((k : ℝ) / r)) (r + 1)]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [coeff_reflect, revAt_le hk']
    have hsub : r + 1 - 1 - k = r - k := by omega
    rw [hsub]
    congr 1
    unfold interiorMoment
    rw [Nat.cast_sub hk']
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    field_simp [hr0]
    ring
  have hexp : ∀ k ∈ range (r + 1), (reflectMean r p).coeff k * interiorMoment ((k : ℝ) / r) =
      (1 / 2 : ℝ) * (p.coeff k * interiorMoment ((k : ℝ) / r)) +
        (1 / 2 : ℝ) * ((p.reflect r).coeff k * interiorMoment ((k : ℝ) / r)) := by
    intro k _
    simp only [reflectMean, coeff_C_mul, coeff_add]
    ring
  rw [sum_congr rfl hexp, sum_add_distrib, ← mul_sum, ← mul_sum, href]
  ring

/-- Universal high-frequency bound `|b̃'_k| ≤ 4π|k|A` (holds for all integers `k`). -/
theorem norm_centeredResidueMoment_prod_le {n r : ℕ} [NeZero r] (hr : 0 < r)
    (p : Fin n → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (k : ℤ) :
    ‖centeredResidueMoment (k : ZMod r) (∏ i, p i)‖ ≤
      4 * Real.pi * |(k : ℝ)| * totalResidueMoment r p := by
  rw [centeredResidueMoment_prod (k : ZMod r) p hp, productFrequencyMoment]
  calc
    ‖∑ i, centeredResidueMoment (k : ZMod r) (p i) *
        ∏ j ∈ univ.erase i, residueChar (k : ZMod r) (p j)‖
      ≤ ∑ i, ‖centeredResidueMoment (k : ZMod r) (p i) *
          ∏ j ∈ univ.erase i, residueChar (k : ZMod r) (p j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, 4 * Real.pi * |(k : ℝ)| * residueMoment r (p i) := by
        apply sum_le_sum; intro i _
        rw [norm_mul, norm_prod]
        have hprod : ∏ j ∈ univ.erase i, ‖residueChar (k : ZMod r) (p j)‖ ≤ 1 :=
          prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_residueChar_le_one _ (hp j))
        exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
          (norm_centeredResidueMoment_le hr (hp i) k)
    _ = 4 * Real.pi * |(k : ℝ)| * totalResidueMoment r p := by
        rw [← mul_sum, totalResidueMoment]

/-- Equation (22): pointwise reflection comparison for the centered residue moment. -/
theorem norm_centeredResidueMoment_reflectMean_prod_le {n r : ℕ} [NeZero r] (hr : 0 < r)
    (p : Fin n → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (k : ℤ) :
    ‖centeredResidueMoment (k : ZMod r) (∏ i, reflectMean r (p i))‖ ≤
      ‖centeredResidueMoment (k : ZMod r) (∏ i, p i)‖ +
        (8 * Real.pi * |(k : ℝ)| * totalResidueMoment r p + 1 / 2) *
          Real.sqrt ‖residueChar (k : ZMod r) (∏ i, p i)‖ := by
  let f : Fin n → ℂ := fun i => residueChar (k : ZMod r) (p i)
  let g : Fin n → ℂ := fun i => residueChar (k : ZMod r) (reflectMean r (p i))
  let a : Fin n → ℂ := fun i => centeredResidueMoment (k : ZMod r) (p i)
  let b : Fin n → ℂ := fun i => centeredResidueMoment (k : ZMod r) (reflectMean r (p i))
  have hrm : ∀ i, IsLaw r (reflectMean r (p i)) := fun i => IsLaw.reflectMean (hp i)
  rw [centeredResidueMoment_prod (k : ZMod r) (fun i => reflectMean r (p i)) hrm,
    centeredResidueMoment_prod (k : ZMod r) p hp]
  have hf : ∀ i, ‖f i‖ ≤ 1 := fun i => norm_residueChar_le_one _ (hp i)
  have hg : ∀ i, ‖g i‖ ≤ ‖f i‖ := by
    intro i
    dsimp [f, g]
    rw [residueChar_reflectMean _ (hp i).degree_le, Complex.norm_real, Real.norm_eq_abs]
    exact abs_re_le_norm _
  have hb : ∀ i, ‖b i‖ ≤ ‖a i‖ + ‖f i‖ / 2 :=
    fun i => norm_centeredResidueMoment_reflectMean_le hr _ (hp i)
  have hmain := productFrequencyMoment_le f g a b hf hg hb
  have hF_eq : ∏ i, ‖f i‖ = ‖residueChar (k : ZMod r) (∏ i, p i)‖ := by
    have hprod : residueChar (k : ZMod r) (∏ i, p i) = ∏ i, f i :=
      map_prod (Polynomial.eval₂RingHom Complex.ofRealHom (ZMod.stdAddChar (k : ZMod r))) p univ
    rw [hprod, norm_prod]
  have hA_sum : ∑ i, ‖a i‖ ≤ 4 * Real.pi * |(k : ℝ)| * totalResidueMoment r p := by
    unfold totalResidueMoment
    rw [mul_sum]
    exact sum_le_sum (fun i _ => norm_centeredResidueMoment_le hr (hp i) k)
  have hB_sum : ∑ i, ‖b i‖ ≤ 4 * Real.pi * |(k : ℝ)| * totalResidueMoment r p := by
    unfold totalResidueMoment
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    exact (norm_centeredResidueMoment_le hr (hrm i) k).trans_eq
      (by rw [residueMoment_reflectMean_aux hr (hp i)])
  rw [hF_eq] at hmain
  refine hmain.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Express `centeredResidueMoment k P` as a weighted inner product on `Fin r`. -/
theorem centeredResidueMoment_eq_weightedInner {m r : ℕ} [NeZero r] (hr : 0 < r)
    {P : ℝ[X]} (hP : IsLaw ((m + 1) * r) P) (k : ZMod r) :
    weightedInner (rowMass (gridRows (m + 1) r P))
        (fun j : Fin r => ZMod.stdAddChar (-(k * (j.val : ZMod r))))
        (fun j : Fin r => ((rowMean (gridRows (m + 1) r P) (gridTotal r) j - scaledMean r P : ℝ) : ℂ)) =
      centeredResidueMoment k P := by
  let w := rowMass (gridRows (m + 1) r P)
  let μ := scaledMean r P
  have hP_nonneg : ∀ j k', 0 ≤ gridRows (m + 1) r P j k' := fun _ _ => hP.nonneg _
  rw [centeredResidueMoment_range k hP.degree_le]
  -- Rewrite RHS using the quotient-residue decomposition `rowSum_eq_range`
  have hrhs_split :
      (∑ s ∈ range ((m + 1) * r + 1),
        ((P.coeff s * ((s : ℝ) / r - μ) : ℝ) : ℂ) * ZMod.stdAddChar (k * (s : ZMod r))) =
      ∑ j : Fin r, ∑ q : Fin (m + 2),
        ((P.coeff (q.val * r + j.val) * (((q.val * r + j.val : ℕ) : ℝ) / r - μ) : ℝ) : ℂ) *
          ZMod.stdAddChar (k * ((q.val * r + j.val : ℕ) : ZMod r)) := by
    have hzero : ∀ s, (m + 1) * r < s →
        ((P.coeff s * ((s : ℝ) / r - μ) : ℝ) : ℂ) * ZMod.stdAddChar (k * (s : ZMod r)) = 0 := by
      intro s hs
      rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hs)]
      simp
    -- Use `rowSum_eq_range` on real and imaginary parts, or directly via `Finset.sum_bijective`
    apply Complex.ext
    · simp only [Complex.re_sum]
      exact (rowSum_eq_range (m := m) hr
        (fun s => (((P.coeff s * ((s : ℝ) / r - μ) : ℝ) : ℂ) *
          ZMod.stdAddChar (k * (s : ZMod r))).re)
        (fun s hs => by rw [hzero s hs]; simp)).symm
    · simp only [Complex.im_sum]
      exact (rowSum_eq_range (m := m) hr
        (fun s => (((P.coeff s * ((s : ℝ) / r - μ) : ℝ) : ℂ) *
          ZMod.stdAddChar (k * (s : ZMod r))).im)
        (fun s hs => by rw [hzero s hs]; simp)).symm
  rw [hrhs_split]
  unfold weightedInner
  apply sum_congr rfl
  intro j _
  have hconj : conj (ZMod.stdAddChar (-(k * (j.val : ZMod r)))) =
      ZMod.stdAddChar (k * (j.val : ZMod r)) := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
      starRingEnd_self_apply]
  rw [hconj]
  have hchar (q : Fin (m + 2)) :
      ZMod.stdAddChar (k * ((q.val * r + j.val : ℕ) : ZMod r)) =
        ZMod.stdAddChar (k * (j.val : ZMod r)) := by
    congr 2
    push_cast
    simp
  simp_rw [hchar, ← sum_mul, ← Complex.ofReal_sum]
  have hreal :
      w j * (rowMean (gridRows (m + 1) r P) (gridTotal r) j - μ) =
      ∑ q : Fin (m + 2), P.coeff (q.val * r + j.val) * (((q.val * r + j.val : ℕ) : ℝ) / r - μ) := by
    have hrow_eq : w j * rowMean (gridRows (m + 1) r P) (gridTotal r) j =
        ∑ q : Fin (m + 2), P.coeff (q.val * r + j.val) * (((q.val * r + j.val : ℕ) : ℝ) / r) := by
      unfold rowMean massMean
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [← mul_assoc, row_mass_mul_conditional hP_nonneg j q]
      unfold gridRows gridTotal
      congr 1
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hr0]
    rw [mul_sub, hrow_eq]
    have hw_def : w j * μ = ∑ q : Fin (m + 2), P.coeff (q.val * r + j.val) * μ := by
      unfold w rowMass gridRows
      rw [sum_mul]
    rw [hw_def, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    ring
  rw [← hreal]
  push_cast
  ring

/-- The Gram matrix entry of residue characters under `rowMass` is `residueChar (k₁ - k₂) P`. -/
theorem weightedInner_residueChar {m r : ℕ} [NeZero r]
    {P : ℝ[X]} (hP : IsLaw ((m + 1) * r) P) (k₁ k₂ : ZMod r) :
    weightedInner (rowMass (gridRows (m + 1) r P))
        (fun j : Fin r => ZMod.stdAddChar (-(k₁ * (j.val : ZMod r))))
        (fun j : Fin r => ZMod.stdAddChar (-(k₂ * (j.val : ZMod r)))) =
      residueChar (k₁ - k₂) P := by
  rw [residueChar_eq_fourier, residueFourier]
  unfold weightedInner
  refine Fintype.sum_equiv (ZMod.finEquiv r).toEquiv _ _ (fun j => ?_)
  have hrow := residueLaw_eq_rows (m := m) (r := r) hP (ZMod.finEquiv r j)
  simp only [RingEquiv.symm_apply_apply] at hrow
  change _ = (residueLaw r P (ZMod.finEquiv r j) : ℂ) * ZMod.stdAddChar ((k₁ - k₂) * ZMod.finEquiv r j)
  rw [hrow]
  have hval : ZMod.finEquiv r j = (j.val : ZMod r) := by
    cases r with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ r' =>
      change j = (j.val : ZMod (r' + 1))
      exact (@ZMod.natCast_zmod_val (r' + 1) _ j).symm
  rw [hval, mul_assoc]
  congr 1
  have hconj : conj (ZMod.stdAddChar (-(k₁ * (j.val : ZMod r)))) =
      ZMod.stdAddChar (k₁ * (j.val : ZMod r)) := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
      starRingEnd_self_apply]
  rw [hconj]
  change ZMod.stdAddChar (k₁ * (j.val : ZMod r)) * ZMod.stdAddChar (-(k₂ * (j.val : ZMod r))) = _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Summary of uniform budget consequences when `H(S) ≥ log Z_{n,r}`. -/
theorem candidate_budget_consequences {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i)) :
    let P := ∏ i, p i
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let w := rowMass (gridRows (m + 1) r P)
    residueEntropyDeficit r w ≤ 40976 / n ∧
    totalVariation w (uniformMass r) ≤ 203 / Real.sqrt n ∧
    gridVarianceLoss (m + 1) r P ≤ 1 / 4 + 40975 / (2 * n) ∧
    totalResidueMoment r p ≤ 20488 ∧
    totalMeanBias r p ≤ 20488 ∧
    betweenRowVariance m r P ≤ 20488 := by
  intro P n w
  have hr' : 0 < r := by omega
  have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hbud := entropy_budget_of_candidate hm hr hP hH
  have hdecomp := gridVarianceLoss_decomposition hr' p hp
  have hA_nn : 0 ≤ totalResidueMoment r p :=
    sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
  have hB_nn : 0 ≤ totalMeanBias r p := sum_nonneg (fun _ _ => sq_nonneg _)
  have hV_nn : 0 ≤ betweenRowVariance m r P := by
    unfold betweenRowVariance massVariance
    exact sum_nonneg (fun _ _ => mul_nonneg (rowMass_nonneg (fun _ _ => hP.nonneg _) _) (sq_nonneg _))
  have hL_eq : gridVarianceLoss (m + 1) r P =
      totalResidueMoment r p + totalMeanBias r p + betweenRowVariance m r P := hdecomp
  have hL_nn : 0 ≤ gridVarianceLoss (m + 1) r P := by linarith
  have hD_nn : 0 ≤ residueEntropyDeficit r w :=
    residueEntropyDeficit_nonneg r w (fun j => rowMass_nonneg (fun _ _ => hP.nonneg _) j)
      (gridRows_sum hr' hP)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hn_pos : 0 < n := by linarith
  have hθ_le : (1 - 1 / (r : ℝ)) / 2 ≤ 1 / 2 := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hD_le : residueEntropyDeficit r w ≤ 40976 / n := by
    have h1 : n * residueEntropyDeficit r w ≤ 1 / 2 + 40975 / n := by linarith
    have h2 : (1 / 2 : ℝ) + 40975 / n ≤ 40976 := by
      have : 40975 / n ≤ 40975 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_ge2
      linarith
    rw [le_div_iff₀ hn_pos]
    nlinarith
  have hδ_le : totalVariation w (uniformMass r) ≤ 203 / Real.sqrt n := by
    have hpin := residue_totalVariation_sq_le r w
      (fun j => rowMass_nonneg (fun _ _ => hP.nonneg _) j) (gridRows_sum hr' hP)
    have hsq : totalVariation w (uniformMass r) ^ 2 ≤ (203 / Real.sqrt n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      have : (40976 : ℝ) / n ≤ 203 ^ 2 / n :=
        div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      linarith
    have htv_nn : 0 ≤ totalVariation w (uniformMass r) := totalVariation_nonneg _ _
    have hrhs_nn : 0 ≤ 203 / Real.sqrt n := by positivity
    nlinarith [sq_nonneg (totalVariation w (uniformMass r) - 203 / Real.sqrt n)]
  have hL_le : gridVarianceLoss (m + 1) r P ≤ 1 / 4 + 40975 / (2 * n) := by
    have h1 : 2 * gridVarianceLoss (m + 1) r P ≤ 1 / 2 + 40975 / n := by
      nlinarith [mul_nonneg hn_pos.le hD_nn]
    have h2 : (1 / 2 + 40975 / n) / 2 = 1 / 4 + 40975 / (2 * n) := by ring
    linarith
  have hL_num : gridVarianceLoss (m + 1) r P ≤ 20488 := by
    have : 40975 / (2 * n) ≤ 40975 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  exact ⟨hD_le, hδ_le, hL_le, by linarith, by linarith, by linarith⟩

/-- **Lemma 6.1 (reflection at low frequencies, eq. (21))**.
Let `M = ⌊n^{3/20}⌋`. For any set `K ⊆ ℤ` of at most `2 M` integers with `|k| ≤ 2 M`
representing distinct nonzero residue classes modulo `r`, the `ℓ²` norm of the
reflected centered residue moments over `K` is bounded by `√V + C₆₁ n^{-1/40}`
uniformly in `r ≥ 2` and `n = m + 1 ≥ 2`. -/
theorem low_frequency_reflection {m r : ℕ} [NeZero r] (hm : 1 ≤ m) (hr : 2 ≤ r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    (hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i))
    (K : Finset ℤ)
    (hK_card : K.card ≤ 2 * Nat.floor (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 20)))
    (hK_nz : ∀ k ∈ K, (k : ZMod r) ≠ 0)
    (hK_abs : ∀ k ∈ K, |(k : ℝ)| ≤ 2 * (Nat.floor (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 20)) : ℝ))
    (hK_inj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, (k₁ : ZMod r) = (k₂ : ZMod r) → k₁ = k₂) :
    Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) (∏ i, reflectMean r (p i))‖ ^ 2) ≤
      Real.sqrt (betweenRowVariance m r (∏ i, p i)) +
        (10 ^ 8 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 40)) := by
  let P := ∏ i, p i
  let tildeP := ∏ i, reflectMean r (p i)
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℕ := Nat.floor (n ^ ((3 : ℝ) / 20))
  let w := rowMass (gridRows (m + 1) r P)
  let V := betweenRowVariance m r P
  let A := totalResidueMoment r p
  have hr' : 0 < r := by omega
  have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hn_pos : 0 < n := by linarith
  have hV_nn : 0 ≤ V := by
    unfold V betweenRowVariance massVariance
    exact sum_nonneg (fun _ _ => mul_nonneg (rowMass_nonneg (fun _ _ => hP.nonneg _) _) (sq_nonneg _))
  -- Trivial case: M = 0 implies K = ∅
  by_cases hM0 : M = 0
  · have hK_empty : K = ∅ := by
      have h0 : K.card ≤ 0 := by dsimp [M] at hM0; rw [hM0] at hK_card; simpa using hK_card
      exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    rw [hK_empty, sum_empty, Real.sqrt_zero]
    positivity
  have hM_ge1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hM_le : (M : ℝ) ≤ n ^ ((3 : ℝ) / 20) := Nat.floor_le (by positivity)
  obtain ⟨_, hδ_le, _, hA_le, _, hV_le⟩ := candidate_budget_consequences hm hr p hp hH
  let δ := totalVariation w (uniformMass r)
  have hδ_nn : 0 ≤ δ := totalVariation_nonneg _ _
  -- Step 1: Bound `‖residueChar c P‖ ≤ 2 δ` for all nonzero `c : ZMod r`
  have hchar_nz (c : ZMod r) (hc : c ≠ 0) : ‖residueChar c P‖ ≤ 2 * δ := by
    rw [residueChar_eq_fourier]
    have h1 := residueFourier_nonzero_tv (residueLaw r P) c hc
    rw [residueLaw_totalVariation hP] at h1
    exact h1
  -- Step 2: Weighted Gram / Bessel bound on `∑ k ∈ K, ‖b'_k‖^2`
  let f : ℤ → Fin r → ℂ := fun k j => ZMod.stdAddChar (-((k : ZMod r) * (j.val : ZMod r)))
  let u : Fin r → ℂ := fun j =>
    ((rowMean (gridRows (m + 1) r P) (gridTotal r) j - scaledMean r P : ℝ) : ℂ)
  have hgram : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
      ‖weightedInner w (f k₁) (f k₂)‖ ≤ if k₁ = k₂ then 1 else 2 * δ := by
    intro k₁ hk₁ k₂ hk₂
    rw [weightedInner_residueChar hP]
    by_cases heq : k₁ = k₂
    · subst heq
      rw [ite_eq_left rfl, sub_self]
      have h0 : residueChar (0 : ZMod r) P = 1 := by
        rw [residueChar, AddChar.map_zero_eq_one, eval₂_at_one, hP.eval_one]; simp
      rw [h0, norm_one]
    · rw [ite_eq_right heq]
      have hne : (k₁ : ZMod r) - (k₂ : ZMod r) ≠ 0 := by
        intro hsub
        exact heq (hK_inj k₁ hk₁ k₂ hk₂ (sub_eq_zero.mp hsub))
      exact hchar_nz _ hne
  have hbessel := finite_gram_bound w (fun j => rowMass_nonneg (fun _ _ => hP.nonneg _) j)
    K f u (2 * δ) (by positivity) hgram
  have hwu : weightedSquare w u = V := by
    unfold weightedSquare u V betweenRowVariance massVariance
    apply sum_congr rfl; intro j _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hmean : massMean w (rowMean (gridRows (m + 1) r P) (gridTotal r)) = scaledMean r P := by
      rw [← gridJointMean_eq_scaledMean hr' hP]
      exact (jointMean_rows (p := gridRows (m + 1) r P) (f := gridTotal r) (fun _ _ => hP.nonneg _)).symm
    rw [hmean]
  have hinner_eq (k : ℤ) : weightedInner w (f k) u = centeredResidueMoment (k : ZMod r) P :=
    centeredResidueMoment_eq_weightedInner hr' hP (k : ZMod r)
  simp_rw [hinner_eq] at hbessel
  rw [hwu] at hbessel
  -- Step 3: Pointwise triangle inequality (eq. (22)) and Minkowski in ℓ²(K)
  let B_err : ℝ := (16 * Real.pi * A * (M : ℝ) + 1 / 2) * Real.sqrt (2 * δ)
  have hB_nn : 0 ≤ B_err := by
    have hA_nn : 0 ≤ A := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
    positivity
  have hpt (k : ℤ) (hk : k ∈ K) :
      ‖centeredResidueMoment (k : ZMod r) tildeP‖ ≤
        ‖centeredResidueMoment (k : ZMod r) P‖ + B_err := by
    have h22 := norm_centeredResidueMoment_reflectMean_prod_le hr' p hp k
    refine h22.trans (add_le_add_right ?_ _)
    have hF : Real.sqrt ‖residueChar (k : ZMod r) P‖ ≤ Real.sqrt (2 * δ) :=
      Real.sqrt_le_sqrt (hchar_nz (k : ZMod r) (hK_nz k hk))
    have hk_le : |(k : ℝ)| ≤ 2 * (M : ℝ) := hK_abs k hk
    have hA_nn : 0 ≤ A := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
    have hcoef : 8 * Real.pi * |(k : ℝ)| * A + 1 / 2 ≤ 16 * Real.pi * A * (M : ℝ) + 1 / 2 := by
      have : 8 * Real.pi * |(k : ℝ)| * A ≤ 8 * Real.pi * (2 * (M : ℝ)) * A := by
        have h1 : 0 ≤ 8 * Real.pi := by positivity
        have h2 := mul_le_mul_of_nonneg_left hk_le h1
        exact mul_le_mul_of_nonneg_right h2 hA_nn
      linarith
    exact mul_le_mul hcoef hF (Real.sqrt_nonneg _) (by positivity)
  -- Apply ℓ² triangle inequality: √(∑ (x_k + B_err)^2) ≤ √(∑ x_k^2) + √(K.card) * B_err
  let S_orig := Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2)
  have hmink :
      Real.sqrt (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2) ≤
        S_orig + Real.sqrt (K.card : ℝ) * B_err := by
    have hS_nn : 0 ≤ S_orig := Real.sqrt_nonneg _
    have hR_nn : 0 ≤ S_orig + Real.sqrt (K.card : ℝ) * B_err := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hR_nn, ?_⟩
    have hsq_pt : ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2 ≤
        ∑ k ∈ K, (‖centeredResidueMoment (k : ZMod r) P‖ + B_err) ^ 2 :=
      sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hpt k hk) 2)
    have hexp : ∑ k ∈ K, (‖centeredResidueMoment (k : ZMod r) P‖ + B_err) ^ 2 =
        (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2) +
          2 * B_err * (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖) +
          (K.card : ℝ) * B_err ^ 2 := by
      have h1 : ∀ k ∈ K, (‖centeredResidueMoment (k : ZMod r) P‖ + B_err) ^ 2 =
          ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2 +
            2 * B_err * ‖centeredResidueMoment (k : ZMod r) P‖ + B_err ^ 2 := fun _ _ => by ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hcs : ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ≤
        Real.sqrt (K.card : ℝ) * S_orig := by
      have hcs2 := sum_mul_sq_le_sq_mul_sq K
        (fun _ => (1 : ℝ)) (fun k => ‖centeredResidueMoment (k : ZMod r) P‖)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs2
      have hnn1 : 0 ≤ ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ :=
        sum_nonneg (fun _ _ => norm_nonneg _)
      have hnn2 : 0 ≤ Real.sqrt (K.card : ℝ) * S_orig := by positivity
      have hsq2 : (Real.sqrt (K.card : ℝ) * S_orig) ^ 2 =
          (K.card : ℝ) * ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
      nlinarith [sq_nonneg ((∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖) -
        Real.sqrt (K.card : ℝ) * S_orig)]
    have hS_sq : S_orig ^ 2 = ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2 :=
      Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
    have hK_sq : (Real.sqrt (K.card : ℝ) * B_err) ^ 2 = (K.card : ℝ) * B_err ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcross : 2 * B_err * (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖) ≤
        2 * S_orig * (Real.sqrt (K.card : ℝ) * B_err) := by
      have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * B_err)
      linarith
    calc
      ∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) tildeP‖ ^ 2
        ≤ (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖ ^ 2) +
            2 * B_err * (∑ k ∈ K, ‖centeredResidueMoment (k : ZMod r) P‖) +
            (K.card : ℝ) * B_err ^ 2 := hsq_pt.trans_eq hexp
      _ ≤ S_orig ^ 2 + 2 * S_orig * (Real.sqrt (K.card : ℝ) * B_err) +
            (Real.sqrt (K.card : ℝ) * B_err) ^ 2 := by linarith
      _ = (S_orig + Real.sqrt (K.card : ℝ) * B_err) ^ 2 := by ring
  -- Step 4: Bound `S_orig ≤ √V + (K.card * δ) * √V`
  have hS_le : S_orig ≤ Real.sqrt V + (K.card : ℝ) * δ * Real.sqrt V := by
    have h1 : S_orig ≤ Real.sqrt ((1 + (K.card : ℝ) * (2 * δ)) * V) := Real.sqrt_le_sqrt hbessel
    rw [Real.sqrt_mul (by positivity)] at h1
    have hsqrt1 : Real.sqrt (1 + (K.card : ℝ) * (2 * δ)) ≤ 1 + (K.card : ℝ) * δ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg ((K.card : ℝ) * δ)]
    calc
      S_orig ≤ Real.sqrt (1 + (K.card : ℝ) * (2 * δ)) * Real.sqrt V := h1
      _ ≤ (1 + (K.card : ℝ) * δ) * Real.sqrt V :=
          mul_le_mul_of_nonneg_right hsqrt1 (Real.sqrt_nonneg _)
      _ = Real.sqrt V + (K.card : ℝ) * δ * Real.sqrt V := by ring
  -- Step 5: Combine the two error terms into `10^8 * n^{-1/40}`
  have hK_le_M : (K.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hK_card
  have hM_ge1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
  have hsqrtV_le : Real.sqrt V ≤ 144 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith⟩
  have hn_rpow_neg1 : n ^ (-(7 : ℝ) / 20) ≤ n ^ (-(1 : ℝ) / 40) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have herr1 : (K.card : ℝ) * δ * Real.sqrt V ≤ 58464 * n ^ (-(1 : ℝ) / 40) := by
    have h1 : (K.card : ℝ) * δ ≤ (2 * n ^ ((3 : ℝ) / 20)) * (203 / Real.sqrt n) :=
      mul_le_mul (hK_le_M.trans (by linarith)) hδ_le hδ_nn (by positivity)
    have h2 : (2 * n ^ ((3 : ℝ) / 20)) * (203 / Real.sqrt n) = 406 * n ^ (-(7 : ℝ) / 20) := by
      have hsqn : 203 / Real.sqrt n = 203 * n ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      rw [hsqn]
      have : n ^ ((3 : ℝ) / 20) * n ^ (-(1 / 2 : ℝ)) = n ^ (-(7 : ℝ) / 20) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith [show (2 * n ^ ((3 : ℝ) / 20)) * (203 * n ^ (-(1 / 2 : ℝ))) =
        406 * (n ^ ((3 : ℝ) / 20) * n ^ (-(1 / 2 : ℝ))) by ring]
    calc
      (K.card : ℝ) * δ * Real.sqrt V
        ≤ (406 * n ^ (-(7 : ℝ) / 20)) * 144 :=
          mul_le_mul (h1.trans_eq h2) hsqrtV_le (Real.sqrt_nonneg _) (by positivity)
      _ = 58464 * n ^ (-(7 : ℝ) / 20) := by ring
      _ ≤ 58464 * n ^ (-(1 : ℝ) / 40) := mul_le_mul_of_nonneg_left hn_rpow_neg1 (by norm_num)
  have herr2 : Real.sqrt (K.card : ℝ) * B_err ≤ (9 * 10 ^ 7 : ℝ) * n ^ (-(1 : ℝ) / 40) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hA_nn : 0 ≤ A := sum_nonneg (fun i _ => residueMoment_nonneg hr' (hp i))
    have hcoef : 16 * Real.pi * A * (M : ℝ) + 1 / 2 ≤ (2 * 10 ^ 6 : ℝ) * (M : ℝ) := by
      have h1 : 16 * Real.pi * A ≤ 16 * 4 * 20488 := by nlinarith
      nlinarith
    have h2δ : Real.sqrt (2 * δ) ≤ 21 * n ^ (-(1 : ℝ) / 4) := by
      have h1 : 2 * δ ≤ 406 / Real.sqrt n := by
        have h' : 2 * δ ≤ 2 * (203 / Real.sqrt n) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
        linarith [show 2 * (203 / Real.sqrt n) = 406 / Real.sqrt n by ring]
      have h2 : Real.sqrt (2 * δ) ≤ Real.sqrt (406 / Real.sqrt n) := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (406 / Real.sqrt n) = Real.sqrt 406 * n ^ (-(1 : ℝ) / 4) := by
        rw [Real.sqrt_div (by norm_num)]
        have hden : Real.sqrt (Real.sqrt n) = n ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [hden, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        norm_num
      have h406 : Real.sqrt 406 ≤ 21 := by rw [Real.sqrt_le_iff]; norm_num
      exact h2.trans (h3.le.trans (mul_le_mul_of_nonneg_right h406 (by positivity)))
    have hsqrtK : Real.sqrt (K.card : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : Real.sqrt (K.card : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt hK_le_M
      rw [Real.sqrt_mul (by norm_num)] at h1
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      rw [← Real.sqrt_eq_rpow]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    have hM32 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ≤ n ^ ((9 : ℝ) / 40) := by
      have h1 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]; norm_num
      rw [h1]
      calc
        (M : ℝ) ^ ((3 : ℝ) / 2) ≤ (n ^ ((3 : ℝ) / 20)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
        _ = n ^ ((9 : ℝ) / 40) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hprod_n : n ^ ((9 : ℝ) / 40) * n ^ (-(1 : ℝ) / 4) = n ^ (-(1 : ℝ) / 40) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hB_le : B_err ≤ (42 * 10 ^ 6 : ℝ) * (M : ℝ) * n ^ (-(1 : ℝ) / 4) := by
      dsimp [B_err]
      calc
        (16 * Real.pi * A * (M : ℝ) + 1 / 2) * Real.sqrt (2 * δ)
          ≤ ((2 * 10 ^ 6 : ℝ) * (M : ℝ)) * (21 * n ^ (-(1 : ℝ) / 4)) :=
            mul_le_mul hcoef h2δ (Real.sqrt_nonneg _) (by positivity)
        _ = (42 * 10 ^ 6 : ℝ) * (M : ℝ) * n ^ (-(1 : ℝ) / 4) := by ring
    calc
      Real.sqrt (K.card : ℝ) * B_err
        ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * ((42 * 10 ^ 6 : ℝ) * (M : ℝ) * n ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul hsqrtK hB_le hB_nn (by positivity)
      _ = (84 * 10 ^ 6 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ)) * n ^ (-(1 : ℝ) / 4) := by ring
      _ ≤ (84 * 10 ^ 6 : ℝ) * n ^ ((9 : ℝ) / 40) * n ^ (-(1 : ℝ) / 4) := by
          gcongr
      _ = (84 * 10 ^ 6 : ℝ) * (n ^ ((9 : ℝ) / 40) * n ^ (-(1 : ℝ) / 4)) := by ring
      _ = (84 * 10 ^ 6 : ℝ) * n ^ (-(1 : ℝ) / 40) := by rw [hprod_n]
      _ ≤ (9 * 10 ^ 7 : ℝ) * n ^ (-(1 : ℝ) / 40) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpos_rpow : 0 ≤ n ^ (-(1 : ℝ) / 40) := by positivity
  linarith [hmink, hS_le, herr1, herr2]

end BoundedSumEntropy
