import BoundedSumEntropy.ReflectionSecondDerivative
import BoundedSumEntropy.ReflectionTaylorLower
import BoundedSumEntropy.Independent

/-! # Conditional variance deviation and Lemma 3.1 (finite-grid reflection estimate) -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

private theorem massVariance_eq_half_double_sum {κ : Type*} [Fintype κ]
    (q f : κ → ℝ) (hq : ∑ k, q k = 1) :
    massVariance q f = (1 / 2 : ℝ) * ∑ k, ∑ k', q k * q k' * (f k - f k') ^ 2 := by
  let μ := massMean q f
  have h0 : ∑ k, q k * (f k - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul, μ, massMean, sub_self]
  have hexp (k k' : κ) :
      q k * q k' * (f k - f k') ^ 2 =
        q k * (f k - μ) ^ 2 * q k' + q k * (q k' * (f k' - μ) ^ 2) -
          2 * (q k * (f k - μ)) * (q k' * (f k' - μ)) := by ring
  simp_rw [hexp, sum_sub_distrib, sum_add_distrib]
  have h1 : (∑ k, ∑ k', q k * (f k - μ) ^ 2 * q k') = massVariance q f := by
    simp_rw [← mul_sum, hq, mul_one]; rfl
  have h2 : (∑ k, ∑ k', q k * (q k' * (f k' - μ) ^ 2)) = massVariance q f := by
    simp_rw [← mul_sum, ← sum_mul, hq, one_mul]; rfl
  have h3 : (∑ k, ∑ k', 2 * (q k * (f k - μ)) * (q k' * (f k' - μ))) = 0 := by
    simp_rw [mul_assoc, ← mul_sum, h0, mul_zero, sum_const_zero, mul_zero]
  rw [h1, h2, h3]
  ring

/-- The quadratic Taylor coefficient of `reflectionFrequencySum` in terms of row masses
and conditional row variances. -/
theorem reflectionFrequencySum_second_coefficient_rows {m r : ℕ} (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    (iteratedDeriv 2 (reflectionFrequencySum r p) 0 / 2).re =
      (r : ℝ) * ∑ j : Fin r,
        rowMass (gridRows (m + 1) r (∏ i, p i)) j ^ 2 *
          (((m + 1 : ℕ) : ℝ) / 4 -
            massVariance (rowConditional (gridRows (m + 1) r (∏ i, p i)) j)
              (fun k => (k.val : ℝ))) := by
  classical
  let P : ℝ[X] := ∏ i, p i
  have hP : IsLaw ((m + 1) * r) P := by
    simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  rw [reflectionFrequencySum_second_coefficient hr p]
  congr 1
  have hsub : P.support ⊆ range ((m + 1) * r + 1) := fun s hs =>
    mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_natDegree_of_mem_supp s hs) hP.degree_le))
  have hsupp :
      (∑ s ∈ P.support,
        ∑ t ∈ P.support.filter (fun t : ℕ => (s : ZMod r) = (t : ZMod r)),
          P.coeff s * P.coeff t * (((Fintype.card (Fin (m + 1)) : ℝ) / 4) - (((s : ℝ) - t) / r) ^ 2 / 2)) =
      ∑ s ∈ range ((m + 1) * r + 1),
        ∑ t ∈ range ((m + 1) * r + 1),
          if (s : ZMod r) = (t : ZMod r) then
            P.coeff s * P.coeff t * (((m + 1 : ℕ) : ℝ) / 4 - (((s : ℝ) - t) / r) ^ 2 / 2)
          else 0 := by
    simp_rw [Fintype.card_fin, sum_filter]
    rw [sum_subset hsub]
    · apply sum_congr rfl
      intro s _
      rw [sum_subset hsub]
      intro t _ ht
      simp [notMem_support_iff.mp ht]
    · intro s _ hs
      exact sum_eq_zero fun t _ => by simp [notMem_support_iff.mp hs]
  change (∑ s ∈ P.support, _) = _
  rw [hsupp]
  let f (s t : ℕ) : ℝ :=
    if (s : ZMod r) = (t : ZMod r) then
      P.coeff s * P.coeff t * (((m + 1 : ℕ) : ℝ) / 4 - (((s : ℝ) - t) / r) ^ 2 / 2)
    else 0
  have hf_zero_s (s : ℕ) (hs : (m + 1) * r < s) : (∑ t ∈ range ((m + 1) * r + 1), f s t) = 0 :=
    sum_eq_zero fun t _ => by
      dsimp [f]
      rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hs)]
      simp
  have hf_zero_t (s t : ℕ) (ht : (m + 1) * r < t) : f s t = 0 := by
    dsimp [f]
    rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt ht)]
    simp
  change (∑ s ∈ range ((m + 1) * r + 1), ∑ t ∈ range ((m + 1) * r + 1), f s t) = _
  rw [← rowSum_eq_range (m := m) hr (fun s => ∑ t ∈ range ((m + 1) * r + 1), f s t) hf_zero_s]
  apply sum_congr rfl
  intro j _
  have hinner (k : Fin (m + 2)) :
      (∑ t ∈ range ((m + 1) * r + 1), f (k.val * r + j.val) t) =
        ∑ k' : Fin (m + 2),
          gridRows (m + 1) r P j k * gridRows (m + 1) r P j k' *
            (((m + 1 : ℕ) : ℝ) / 4 - ((k.val : ℝ) - k'.val) ^ 2 / 2) := by
    rw [← rowSum_eq_range (m := m) hr (fun t => f (k.val * r + j.val) t) (hf_zero_t _)]
    rw [sum_eq_single j]
    · apply sum_congr rfl
      intro k' _
      dsimp [f, gridRows]
      have hmod : ((k.val * r + j.val : ℕ) : ZMod r) = ((k'.val * r + j.val : ℕ) : ZMod r) := by
        simp [Nat.cast_add, Nat.cast_mul]
      rw [ite_eq_left hmod]
      congr 1
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hdiff : ((((k.val * r + j.val : ℕ) : ℝ) - ((k'.val * r + j.val : ℕ) : ℝ)) / (r : ℝ)) =
          (k.val : ℝ) - k'.val := by
        push_cast
        field_simp [hr0]
        ring
      rw [hdiff]
    · intro j' _ hj'
      apply sum_eq_zero
      intro k' _
      dsimp [f]
      have hne : ((k.val * r + j.val : ℕ) : ZMod r) ≠ ((k'.val * r + j'.val : ℕ) : ZMod r) := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        intro heq
        apply hj'
        apply Fin.ext
        have h1 : ((j.val : ZMod r)).val = j.val := ZMod.val_natCast_of_lt j.isLt
        have h2 : ((j'.val : ZMod r)).val = j'.val := ZMod.val_natCast_of_lt j'.isLt
        rw [← h1, ← h2, heq]
      rw [ite_eq_right hne]
    · intro hj; exact (hj (mem_univ j)).elim
  simp_rw [hinner]
  let w := rowMass (gridRows (m + 1) r P) j
  let q := rowConditional (gridRows (m + 1) r P) j
  by_cases hw : w = 0
  · have hz (k : Fin (m + 2)) : gridRows (m + 1) r P j k = 0 :=
      row_zero (p := gridRows (m + 1) r P) (fun _ _ => hP.nonneg _) hw k
    dsimp [w] at hw
    simp [hz]; left; exact hw
  · have hq : ∑ k, q k = 1 := rowConditional_sum hw
    have hmul (k : Fin (m + 2)) : gridRows (m + 1) r P j k = w * q k :=
      (row_mass_mul_conditional (p := gridRows (m + 1) r P) (fun _ _ => hP.nonneg _) j k).symm
    simp_rw [hmul]
    have hfactor (k k' : Fin (m + 2)) :
        w * q k * (w * q k') * (((m + 1 : ℕ) : ℝ) / 4 - ((k.val : ℝ) - k'.val) ^ 2 / 2) =
          w ^ 2 * (q k * q k' * (((m + 1 : ℕ) : ℝ) / 4) -
            (1 / 2 : ℝ) * (q k * q k' * ((k.val : ℝ) - k'.val) ^ 2)) := by ring
    simp_rw [hfactor, ← mul_sum, sum_sub_distrib]
    congr 1
    have hconst :
        (∑ k : Fin (m + 2), ∑ k' : Fin (m + 2), q k * q k' * (((m + 1 : ℕ) : ℝ) / 4)) =
          ((m + 1 : ℕ) : ℝ) / 4 := by
      have hrw (k k' : Fin (m + 2)) : q k * q k' * (((m + 1 : ℕ) : ℝ) / 4) = (q k * (((m + 1 : ℕ) : ℝ) / 4)) * q k' := by ring
      simp_rw [hrw, ← mul_sum, hq, mul_one, ← sum_mul, hq, one_mul]
    rw [hconst]
    simp_rw [← mul_sum]
    rw [← massVariance_eq_half_double_sum q (fun k => (k.val : ℝ)) hq]

/-- Tuple-space weight for independent inputs on `Fin (r + 1)`. -/
private def tupleWeight {m r : ℕ} (p : Fin (m + 1) → ℝ[X])
    (x : Fin (m + 1) → Fin (r + 1)) : ℝ :=
  ∏ i, (p i).coeff (x i).val

private theorem tupleWeight_nonneg {m r : ℕ} {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) (x : Fin (m + 1) → Fin (r + 1)) :
    0 ≤ tupleWeight p x :=
  prod_nonneg fun i _ => (hp i).nonneg _

private theorem tupleWeight_sum_eq_coeff {m r : ℕ} {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) (s : ℕ) :
    (∑ x : Fin (m + 1) → Fin (r + 1), if (∑ i, (x i).val) = s then tupleWeight p x else 0) =
      (∏ i, p i).coeff s := by
  have h := independentSumMass_eq_coeff (fun i (k : Fin (r + 1)) => (p i).coeff k.val) s
  simp_rw [massPoly_of_law (hp _)] at h
  exact h.symm

private theorem tupleWeight_row_sum {m r : ℕ} (hr : 0 < r) {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) (j : Fin r) (f : ℕ → ℝ) :
    (∑ k : Fin (m + 2), gridRows (m + 1) r (∏ i, p i) j k * f (k.val * r + j.val)) =
      ∑ x : Fin (m + 1) → Fin (r + 1),
        if (∑ i, (x i).val) % r = j.val then tupleWeight p x * f (∑ i, (x i).val) else 0 := by
  have hcoeff (k : Fin (m + 2)) :
      gridRows (m + 1) r (∏ i, p i) j k * f (k.val * r + j.val) =
        ∑ x : Fin (m + 1) → Fin (r + 1),
          if (∑ i, (x i).val) = k.val * r + j.val then
            tupleWeight p x * f (∑ i, (x i).val)
          else 0 := by
    unfold gridRows
    rw [← tupleWeight_sum_eq_coeff hp, sum_mul]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  simp_rw [hcoeff]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let s := ∑ i, (x i).val
  have hs_le : s ≤ (m + 1) * r := by
    calc
      s = ∑ i : Fin (m + 1), (x i).val := rfl
      _ ≤ ∑ _i : Fin (m + 1), r := sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
      _ = (m + 1) * r := by simp
  by_cases hmod : s % r = j.val
  · rw [ite_eq_left hmod]
    have hq_lt : s / r < m + 2 := by
      have : s / r ≤ m + 1 := Nat.div_le_of_le_mul (by simpa [mul_comm] using hs_le)
      omega
    rw [sum_eq_single ⟨s / r, hq_lt⟩]
    · have hdiv : s = (s / r) * r + j.val := by
        rw [← hmod, mul_comm]
        exact (Nat.div_add_mod s r).symm
      rw [ite_eq_left hdiv]
    · intro k _ hk
      have hne : s ≠ k.val * r + j.val := by
        intro heq
        apply hk
        apply Fin.ext
        have hdiv : s / r = k.val := by
          rw [heq, mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
        exact hdiv.symm
      rw [ite_eq_right hne]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · rw [ite_eq_right hmod]
    apply sum_eq_zero
    intro k _
    have hne : s ≠ k.val * r + j.val := by
      intro heq
      apply hmod
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    rw [ite_eq_right hne]

private theorem sum_update_factor {m r : ℕ} (p : Fin (m + 1) → ℝ[X]) (i : Fin (m + 1))
    (g : (Fin (m + 1) → Fin (r + 1)) → ℝ) :
    (∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * g x) =
      ∑ y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1),
        (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
          ∑ u : Fin (r + 1), (p i).coeff u.val *
            g (fun l => if h : l = i then u else y ⟨l, h⟩) := by
  classical
  let e : (Fin (m + 1) → Fin (r + 1)) ≃
      (({l : Fin (m + 1) // l ≠ i} → Fin (r + 1)) × Fin (r + 1)) :=
    { toFun := fun x => (fun l => x l.1, x i)
      invFun := fun p => fun l => if h : l = i then p.2 else p.1 ⟨l, h⟩
      left_inv := fun x => by
        funext l
        by_cases h : l = i <;> simp [h]
      right_inv := fun ⟨y, u⟩ => by
        ext l
        · simp [l.2]
        · simp }
  rw [Fintype.sum_equiv e _ (fun q =>
      (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (q.1 l).val) *
        ((p i).coeff q.2.val * g (fun l => if h : l = i then q.2 else q.1 ⟨l, h⟩)))]
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
  · intro x
    have hprod : tupleWeight p x =
        (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (x l.1).val) * (p i).coeff (x i).val := by
      unfold tupleWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun l : Fin (m + 1) => l ≠ i)]
      have hsing : (∏ l : {l : Fin (m + 1) // ¬l ≠ i}, (p l.1).coeff (x l.1).val) = (p i).coeff (x i).val := by
        rw [prod_eq_single ⟨i, not_not.mpr rfl⟩]
        · intro b _ hb
          exfalso; apply hb; apply Subtype.ext; exact not_not.mp b.2
        · intro hm; exact (hm (mem_univ _)).elim
      rw [hsing]
    have hgx : g x = g (fun l => if l = i then x i else x l) := by
      congr 1; funext l; by_cases h : l = i <;> simp [h]
    dsimp [e]
    rw [hprod, hgx, mul_assoc]

private theorem sum_fin_succ_endpoints_interior {r : ℕ} (hr : 0 < r) (f : Fin (r + 1) → ℝ) :
    (∑ u : Fin (r + 1), f u) =
      f ⟨0, Nat.succ_pos r⟩ + f ⟨r, Nat.lt_succ_self r⟩ +
        ∑ u : Fin (r + 1), if 0 < u.val ∧ u.val < r then f u else 0 := by
  have h (u : Fin (r + 1)) : f u =
      (if u.val = 0 then f u else 0) + (if u.val = r then f u else 0) +
        (if 0 < u.val ∧ u.val < r then f u else 0) := by
    have hu : u.val ≤ r := Nat.le_of_lt_succ u.isLt
    split_ifs <;> first | omega | ring
  calc
    (∑ u : Fin (r + 1), f u) =
        ∑ u : Fin (r + 1),
          ((if u.val = 0 then f u else 0) + (if u.val = r then f u else 0) +
            (if 0 < u.val ∧ u.val < r then f u else 0)) := sum_congr rfl fun u _ => h u
    _ = (∑ u : Fin (r + 1), if u.val = 0 then f u else 0) +
        (∑ u : Fin (r + 1), if u.val = r then f u else 0) +
        (∑ u : Fin (r + 1), if 0 < u.val ∧ u.val < r then f u else 0) := by
      simp [sum_add_distrib]
    _ = _ := by
      congr 1
      congr 1
      · rw [sum_eq_single ⟨0, Nat.succ_pos r⟩]
        · simp
        · intro u _ hu; rw [ite_eq_right]; intro hv; exact hu (Fin.ext hv)
        · intro hm; exact (hm (mem_univ _)).elim
      · rw [sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
        · simp
        · intro u _ hu; rw [ite_eq_right]; intro hv; exact hu (Fin.ext hv)
        · intro hm; exact (hm (mem_univ _)).elim

private theorem endpoint_mod_eq {m r : ℕ} (i : Fin (m + 1))
    (y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1)) :
    (∑ l : Fin (m + 1), (if h : l = i then (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) else y ⟨l, h⟩).val) % r =
      (∑ l : Fin (m + 1), (if h : l = i then (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) else y ⟨l, h⟩).val) % r := by
  have hdiff :
      (∑ l : Fin (m + 1), (if h : l = i then (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) else y ⟨l, h⟩).val) =
        r + ∑ l : Fin (m + 1), (if h : l = i then (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) else y ⟨l, h⟩).val := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    simp only [dite_true, zero_add]
    congr 1
    apply sum_congr rfl
    intro l hl
    have hne : l ≠ i := (mem_erase.mp hl).1
    simp [hne]
  rw [hdiff, Nat.add_mod_left]

private theorem endpoint_centered_sum_zero {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    p.coeff 0 * ((0 : ℝ) / r - endpointBias r p) +
      p.coeff r * ((r : ℝ) / r - endpointBias r p) = 0 := by
  have h := endpointBias_matches_endpoints hr hp
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [h.1, h.2, zero_div, div_self hr0]
  ring

private theorem endpoint_centered_sq_deficit {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    p.coeff 0 * (1 / 4 - ((0 : ℝ) / r - endpointBias r p) ^ 2) +
      p.coeff r * (1 / 4 - ((r : ℝ) / r - endpointBias r p) ^ 2) =
        (1 - interiorMass r p) * (endpointBias r p - 1 / 2) ^ 2 := by
  have h := endpointBias_matches_endpoints hr hp
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [h.1, h.2, zero_div, div_self hr0]
  ring

private theorem subtype_prod_sum_one {m r : ℕ} {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) (i : Fin (m + 1)) :
    (∑ y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1),
      ∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) = 1 := by
  rw [← Fintype.prod_sum (fun (l : {l : Fin (m + 1) // l ≠ i}) (u : Fin (r + 1)) => (p l.1).coeff u.val)]
  apply prod_eq_one
  intro l _
  rw [Fin.sum_univ_eq_sum_range (fun k => (p l.1).coeff k)]
  exact (hp l.1).sum_coeff

private theorem interior_indicator_sum {m r : ℕ} {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) (i : Fin (m + 1)) :
    (∑ x : Fin (m + 1) → Fin (r + 1),
      tupleWeight p x * (if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0)) =
        interiorMass r (p i) := by
  rw [sum_update_factor p i]
  have hinner :
      (∑ u : Fin (r + 1), (p i).coeff u.val * (if 0 < u.val ∧ u.val < r then (1 : ℝ) else 0)) =
        interiorMass r (p i) := by
    unfold interiorMass
    rw [Fin.sum_univ_eq_sum_range (fun k => (p i).coeff k * if 0 < k ∧ k < r then (1 : ℝ) else 0)]
    apply sum_congr rfl
    intro k _
    split_ifs <;> ring
  simp only [↓reduceDIte, hinner, ← sum_mul, subtype_prod_sum_one hp i, one_mul]

private theorem interior_pair_indicator_sum {m r : ℕ} {p : Fin (m + 1) → ℝ[X]}
    (hp : ∀ i, IsLaw r (p i)) {i k : Fin (m + 1)} (hik : i ≠ k) :
    (∑ x : Fin (m + 1) → Fin (r + 1),
      tupleWeight p x *
        ((if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0) *
          (if 0 < (x k).val ∧ (x k).val < r then (1 : ℝ) else 0))) =
        interiorMass r (p i) * interiorMass r (p k) := by
  let f (l : Fin (m + 1)) (u : Fin (r + 1)) : ℝ :=
    if l = i ∨ l = k then
      (p l).coeff u.val * (if 0 < u.val ∧ u.val < r then (1 : ℝ) else 0)
    else (p l).coeff u.val
  have hrew (x : Fin (m + 1) → Fin (r + 1)) :
      tupleWeight p x *
        ((if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0) *
          (if 0 < (x k).val ∧ (x k).val < r then (1 : ℝ) else 0)) =
        ∏ l : Fin (m + 1), f l (x l) := by
    unfold tupleWeight f
    have hprod_ind :
        (∏ l : Fin (m + 1),
          if l = i ∨ l = k then (if 0 < (x l).val ∧ (x l).val < r then (1 : ℝ) else 0) else 1) =
        (if 0 < (x i).val ∧ (x i).val < r then (1 : ℝ) else 0) *
          (if 0 < (x k).val ∧ (x k).val < r then (1 : ℝ) else 0) := by
      rw [← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ _ (mem_erase.mpr ⟨hik.symm, mem_univ k⟩)]
      simp only [true_or, or_true, ite_true]
      have hrest :
          (∏ l ∈ (univ.erase i).erase k,
            if l = i ∨ l = k then (if 0 < (x l).val ∧ (x l).val < r then (1 : ℝ) else 0) else 1) = 1 :=
        prod_eq_one fun l hl => by
          have hlk : l ≠ k := (mem_erase.mp hl).1
          have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
          simp [hli, hlk]
      rw [hrest, mul_one]
    rw [← hprod_ind, ← prod_mul_distrib]
    apply prod_congr rfl
    intro l _
    by_cases h : l = i ∨ l = k <;> simp [h]
  simp_rw [hrew, ← Fintype.prod_sum f]
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hik.symm, mem_univ k⟩)]
  have hsum_ind (l : Fin (m + 1)) (hl : l = i ∨ l = k) :
      (∑ u : Fin (r + 1), f l u) = interiorMass r (p l) := by
    unfold f interiorMass
    simp only [hl, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun u => (p l).coeff u * if 0 < u ∧ u < r then (1 : ℝ) else 0)]
    apply sum_congr rfl
    intro u _
    split_ifs <;> ring
  have hrest : (∏ l ∈ (univ.erase i).erase k, ∑ u : Fin (r + 1), f l u) = 1 := by
    apply prod_eq_one
    intro l hl
    have hlk : l ≠ k := (mem_erase.mp hl).1
    have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
    simp only [f, hli, hlk, or_self, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun u => (p l).coeff u)]
    exact (hp l).sum_coeff
  rw [hsum_ind i (Or.inl rfl), hsum_ind k (Or.inr rfl), hrest, mul_one]

/-- Conditional variance deviation bound from Lemma 3.1:
`∑_j w_j |n/4 - Var(T | J = j)| ≤ ∑_i (a_i - 1/2)² + 2 t + 2 t²`. -/
theorem conditional_variance_deviation_sum_le {m r : ℕ} (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    (∑ j : Fin r, rowMass (gridRows (m + 1) r (∏ i, p i)) j *
      |((m + 1 : ℕ) : ℝ) / 4 -
        massVariance (rowConditional (gridRows (m + 1) r (∏ i, p i)) j)
          (fun k => (k.val : ℝ))|) ≤
      (∑ i, (endpointBias r (p i) - 1 / 2) ^ 2) +
        2 * (∑ i, interiorMass r (p i)) + 2 * (∑ i, interiorMass r (p i)) ^ 2 := by
  classical
  let P : ℝ[X] := ∏ i, p i
  have hP : IsLaw ((m + 1) * r) P := by
    simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  let a (i : Fin (m + 1)) : ℝ := endpointBias r (p i)
  let A0 : ℝ := ∑ i, a i
  let D (i : Fin (m + 1)) (x : Fin (m + 1) → Fin (r + 1)) : ℝ := ((x i).val : ℝ) / r - a i
  let Z (i : Fin (m + 1)) (x : Fin (m + 1) → Fin (r + 1)) : ℝ :=
    if 0 < (x i).val ∧ (x i).val < r then D i x else 0
  let ind (i : Fin (m + 1)) (x : Fin (m + 1) → Fin (r + 1)) : ℝ :=
    if 0 < (x i).val ∧ (x i).val < r then 1 else 0
  let M (x : Fin (m + 1) → Fin (r + 1)) : ℝ := ∑ i, ind i x
  let S (x : Fin (m + 1) → Fin (r + 1)) : ℕ := ∑ i, (x i).val
  have hD_abs (i : Fin (m + 1)) (x : Fin (m + 1) → Fin (r + 1)) : |D i x| ≤ 1 := by
    have ha := endpointBias_in_unit (hp i)
    have hx0 : 0 ≤ ((x i).val : ℝ) / r := by positivity
    have hx1 : ((x i).val : ℝ) / r ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (x i).isLt)
    dsimp [D, a]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hZ_abs (i : Fin (m + 1)) (x : Fin (m + 1) → Fin (r + 1)) : |Z i x| ≤ ind i x := by
    dsimp [Z, ind]
    split_ifs
    · exact hD_abs i x
    · simp
  have hT_shift (x : Fin (m + 1) → Fin (r + 1)) :
      ((S x : ℝ) / r - A0) = ∑ i, D i x := by
    dsimp [S, A0, D]
    rw [Nat.cast_sum, sum_div, ← sum_sub_distrib]
  -- Step 1: Endpoint cancellation for single coordinate `D i` on each residue row `j`
  have hD_eq_Z (j : Fin r) (i : Fin (m + 1)) :
      (∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * D i x else 0) =
        ∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * Z i x else 0 := by
    have hrew (f : (Fin (m + 1) → Fin (r + 1)) → ℝ) :
        (∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * f x else 0) =
          ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * (if S x % r = j.val then f x else 0) :=
      sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hrew, hrew, sum_update_factor p i, sum_update_factor p i]
    apply sum_congr rfl
    intro y _
    congr 1
    conv_lhs => rw [sum_fin_succ_endpoints_interior hr]
    conv_rhs => rw [sum_fin_succ_endpoints_interior hr]
    have hmod : S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r =
        S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r :=
      endpoint_mod_eq i y
    have hend :
        (p i).coeff 0 *
            (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
              D i (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) else 0) +
          (p i).coeff r *
            (if S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
              D i (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) else 0) = 0 := by
      rw [hmod]
      by_cases hj : S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val
      · simp only [hj, ite_true, D, a, dite_true, Nat.cast_zero]
        exact endpoint_centered_sum_zero hr (hp i)
      · simp only [hj, ite_false, mul_zero, add_zero]
    have hendZ :
        (p i).coeff 0 *
            (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
              Z i (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) else 0) +
          (p i).coeff r *
            (if S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
              Z i (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) else 0) = 0 := by
      simp [Z]
    rw [hend, hendZ, zero_add, zero_add]
    apply sum_congr rfl
    intro u _
    by_cases hu : 0 < u.val ∧ u.val < r
    · simp only [hu, and_self, ite_true, Z, ↓reduceDIte]
    · simp only [hu, ite_false]
  -- Step 2: Endpoint cancellation for distinct coordinates `D i * D k` on each residue row `j`
  have hDD_eq_ZZ (j : Fin r) {i k : Fin (m + 1)} (hik : i ≠ k) :
      (∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (D i x * D k x) else 0) =
        ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0 := by
    have hstep (i' k' : Fin (m + 1)) (hneq : i' ≠ k') (g : Fin (r + 1) → ℝ) :
        (∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (D i' x * g (x k')) else 0) =
          ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (Z i' x * g (x k')) else 0 := by
      have hrew (f : (Fin (m + 1) → Fin (r + 1)) → ℝ) :
          (∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * f x else 0) =
            ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * (if S x % r = j.val then f x else 0) :=
        sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hrew, hrew, sum_update_factor p i', sum_update_factor p i']
      apply sum_congr rfl
      intro y _
      congr 1
      conv_lhs => rw [sum_fin_succ_endpoints_interior hr]
      conv_rhs => rw [sum_fin_succ_endpoints_interior hr]
      have hmod : S (fun l => if h : l = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r =
          S (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r :=
        endpoint_mod_eq i' y
      have hend :
          (p i').coeff 0 *
              (if S (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                D i' (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) *
                  g (if h : k' = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨k', h⟩) else 0) +
            (p i').coeff r *
              (if S (fun l => if h : l = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
                D i' (fun l => if h : l = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) *
                  g (if h : k' = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨k', h⟩) else 0) = 0 := by
        rw [hmod]
        by_cases hj : S (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val
        · simp only [hj, ite_true, D, a, dite_true, dite_eq_right hneq.symm]
          calc
            _ = ((p i').coeff 0 * ((0 : ℝ) / r - endpointBias r (p i')) +
                  (p i').coeff r * ((r : ℝ) / r - endpointBias r (p i'))) * g (y ⟨k', hneq.symm⟩) := by
                ring
            _ = 0 := by rw [endpoint_centered_sum_zero hr (hp i'), zero_mul]
        · simp only [hj, ite_false, mul_zero, add_zero]
      have hendZ :
          (p i').coeff 0 *
              (if S (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                Z i' (fun l => if h : l = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) *
                  g (if h : k' = i' then ⟨0, Nat.succ_pos r⟩ else y ⟨k', h⟩) else 0) +
            (p i').coeff r *
              (if S (fun l => if h : l = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
                Z i' (fun l => if h : l = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) *
                  g (if h : k' = i' then ⟨r, Nat.lt_succ_self r⟩ else y ⟨k', h⟩) else 0) = 0 := by
        simp [Z]
      rw [hend, hendZ, zero_add, zero_add]
      apply sum_congr rfl
      intro u _
      by_cases hu : 0 < u.val ∧ u.val < r
      · simp only [hu, and_self, ite_true, Z, ↓reduceDIte]
      · simp only [hu, ite_false]
    calc
      (∑ x, if S x % r = j.val then tupleWeight p x * (D i x * D k x) else 0) =
          ∑ x, if S x % r = j.val then tupleWeight p x * (Z i x * D k x) else 0 :=
        hstep i k hik (fun u => (u.val : ℝ) / r - a k)
      _ = ∑ x, if S x % r = j.val then tupleWeight p x * (D k x * Z i x) else 0 := by
        apply sum_congr rfl; intro x _; split_ifs <;> ring
      _ = ∑ x, if S x % r = j.val then tupleWeight p x * (Z k x * Z i x) else 0 :=
        hstep k i hik.symm (fun u => if 0 < u.val ∧ u.val < r then (u.val : ℝ) / r - a i else 0)
      _ = ∑ x, if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0 := by
        apply sum_congr rfl; intro x _; split_ifs <;> ring
  -- Step 3: Per-row identity for `w_j * (n/4 - v_j)`
  have hrow_id (j : Fin r) :
      let w := rowMass (gridRows (m + 1) r P) j
      let v := massVariance (rowConditional (gridRows (m + 1) r P) j) (fun k => (k.val : ℝ))
      w * (((m + 1 : ℕ) : ℝ) / 4 - v) =
        (∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0) -
        (∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0) +
        (if w = 0 then 0 else
          (∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 / w) := by
    dsimp only
    let w := rowMass (gridRows (m + 1) r P) j
    let q := rowConditional (gridRows (m + 1) r P) j
    have hw_eq : w = ∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x else 0 := by
      have h := tupleWeight_row_sum hr hp j (fun _ => 1)
      simp only [mul_one] at h
      exact h
    have hmean_eq :
        (∑ k : Fin (m + 2), gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0)) =
          ∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0 := by
      rw [tupleWeight_row_sum hr hp j (fun s => (s : ℝ) / r - A0)]
      have h1 :
          (∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * ((S x : ℝ) / r - A0) else 0) =
          ∑ x : Fin (m + 1) → Fin (r + 1), ∑ i : Fin (m + 1),
            if S x % r = j.val then tupleWeight p x * D i x else 0 :=
        sum_congr rfl fun x _ => by rw [hT_shift, mul_sum]; split_ifs <;> simp
      rw [h1, sum_comm]
      simp_rw [hD_eq_Z j]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp [mul_sum]
    have hsq_eq :
        (∑ k : Fin (m + 2), gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) ^ 2) =
          (∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * D i x ^ 2 else 0) +
          (∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0) := by
      rw [tupleWeight_row_sum hr hp j (fun s => ((s : ℝ) / r - A0) ^ 2)]
      have hsq_expand (x : Fin (m + 1) → Fin (r + 1)) :
          (if S x % r = j.val then tupleWeight p x * ((S x : ℝ) / r - A0) ^ 2 else 0) =
            (∑ i : Fin (m + 1), if S x % r = j.val then tupleWeight p x * D i x ^ 2 else 0) +
            ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i,
              if S x % r = j.val then tupleWeight p x * (D i x * D k x) else 0 := by
        by_cases hmod : S x % r = j.val
        · simp only [hmod, ite_true]
          have hsq_only : (∑ i : Fin (m + 1), D i x) ^ 2 =
              (∑ i : Fin (m + 1), D i x ^ 2) + ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, D i x * D k x := by
            rw [sq, sum_mul]
            simp_rw [mul_sum]
            have hsplit (i : Fin (m + 1)) :
                (∑ k : Fin (m + 1), D i x * D k x) =
                  D i x ^ 2 + ∑ k ∈ univ.erase i, D i x * D k x := by
              rw [← add_sum_erase _ _ (mem_univ i), sq]
            simp_rw [hsplit]
            rw [sum_add_distrib]
          rw [hT_shift, hsq_only, mul_add, mul_sum, mul_sum]
          congr 1
          apply sum_congr rfl; intro i _; rw [mul_sum]
        · simp only [hmod, ite_false, sum_const_zero, add_zero]
      change (∑ x, if S x % r = j.val then tupleWeight p x * ((S x : ℝ) / r - A0) ^ 2 else 0) = _
      simp_rw [hsq_expand]
      rw [sum_add_distrib]
      congr 1
      · rw [sum_comm]
      · rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro k hk
        exact hDD_eq_ZZ j (mem_erase.mp hk).1.symm
    have hdiag_split :
        w * (((m + 1 : ℕ) : ℝ) / 4) -
          (∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * D i x ^ 2 else 0) =
          ∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0 := by
      rw [hw_eq]
      have hconst :
          (∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x else 0) *
            (((m + 1 : ℕ) : ℝ) / 4) =
            ∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * (1 / 4) else 0 := by
        rw [sum_const, card_fin, nsmul_eq_mul, sum_mul]
        rw [show (∑ x : Fin (m + 1) → Fin (r + 1),
              (if S x % r = j.val then tupleWeight p x else 0) * (((m + 1 : ℕ) : ℝ) / 4)) =
            ((m + 1 : ℕ) : ℝ) * ∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * (1 / 4) else 0 by
          rw [mul_sum]; apply sum_congr rfl; intro x _; split_ifs <;> ring]
      rw [hconst, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> ring
    by_cases hw0 : w = 0
    · have hzero_x (x : Fin (m + 1) → Fin (r + 1)) (hx : S x % r = j.val) : tupleWeight p x = 0 := by
        have hle : tupleWeight p x ≤ w := by
          rw [hw_eq]
          have hmem := single_le_sum (f := fun y => if S y % r = j.val then tupleWeight p y else 0)
            (fun y _ => by split_ifs; exact tupleWeight_nonneg hp y; exact le_rfl) (mem_univ x)
          simpa [hx] using hmem
        exact le_antisymm (hw0 ▸ hle) (tupleWeight_nonneg hp x)
      have hz1 : (∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0) = 0 :=
        sum_eq_zero fun _ _ => sum_eq_zero fun x _ => by
          split_ifs with hx
          · rw [hzero_x x hx, zero_mul]
          · rfl
      have hz2 : (∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0) = 0 :=
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun x _ => by
          split_ifs with hx
          · rw [hzero_x x hx, zero_mul]
          · rfl
      dsimp [w] at hw0
      rw [hw0, zero_mul, hz1, hz2, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hw0]
      have hq : ∑ k, q k = 1 := rowConditional_sum hw0
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hshift_f (k : Fin (m + 2)) :
          (((k.val * r + j.val : ℕ) : ℝ) / r - A0) = (k.val : ℝ) + ((j.val : ℝ) / r - A0) := by
        push_cast; field_simp [hr0]; ring
      have hv_recenter :
          massVariance q (fun k => (k.val : ℝ)) =
            (∑ k, q k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) ^ 2) -
              (massMean q (fun k => ((k.val * r + j.val : ℕ) : ℝ) / r - A0)) ^ 2 := by
        have h1 := massVariance_recentering q (fun k => ((k.val * r + j.val : ℕ) : ℝ) / r - A0) hq 0
        simp only [sub_zero] at h1
        have h2 : massVariance q (fun k => ((k.val * r + j.val : ℕ) : ℝ) / r - A0) =
            massVariance q (fun k => (k.val : ℝ)) := by
          simp_rw [hshift_f]
          exact massVariance_shift q (fun k => (k.val : ℝ)) hq ((j.val : ℝ) / r - A0)
        linarith
      have hmul_sq :
          w * (∑ k, q k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) ^ 2) =
            ∑ k, gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [← mul_assoc]
        dsimp [w, q]
        rw [row_mass_mul_conditional (p := gridRows (m + 1) r P) (fun _ _ => hP.nonneg _) j k]
      have hmul_mean :
          w * (massMean q (fun k => ((k.val * r + j.val : ℕ) : ℝ) / r - A0)) ^ 2 =
            (∑ k, gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0)) ^ 2 / w := by
        have hwm : w * massMean q (fun k => ((k.val * r + j.val : ℕ) : ℝ) / r - A0) =
            ∑ k, gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) := by
          unfold massMean
          rw [mul_sum]
          apply sum_congr rfl
          intro k _
          rw [← mul_assoc]
          dsimp [w, q]
          rw [row_mass_mul_conditional (p := gridRows (m + 1) r P) (fun _ _ => hP.nonneg _) j k]
        rw [← hwm]
        field_simp [hw0]
      have hwv : w * massVariance q (fun k => (k.val : ℝ)) =
          (∑ k, gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0) ^ 2) -
            (∑ k, gridRows (m + 1) r P j k * (((k.val * r + j.val : ℕ) : ℝ) / r - A0)) ^ 2 / w := by
        rw [hv_recenter, mul_sub, hmul_sq, hmul_mean]
      rw [mul_sub, hwv, hsq_eq, hmean_eq]
      linarith [hdiag_split]
  -- Step 4: Bound each of the three pieces summed over `j`
  have hdiag_bound (i : Fin (m + 1)) :
      (∑ j : Fin r, |∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0|) ≤
        (a i - 1 / 2) ^ 2 + interiorMass r (p i) := by
    have hsplit (j : Fin r) :
        (∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0) =
        (∑ y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1),
          (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
            (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
              (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 else 0)) +
        (∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then
            tupleWeight p x * (if 0 < (x i).val ∧ (x i).val < r then (1 / 4 - D i x ^ 2) else 0)
          else 0) := by
      have hrew (f : (Fin (m + 1) → Fin (r + 1)) → ℝ) :
          (∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x * f x else 0) =
            ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * (if S x % r = j.val then f x else 0) :=
        sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hrew, hrew, sum_update_factor p i, sum_update_factor p i, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [← mul_add]
      congr 1
      conv_lhs => rw [sum_fin_succ_endpoints_interior hr]
      conv_rhs => rw [sum_fin_succ_endpoints_interior hr]
      have hmod : S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r =
          S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r :=
        endpoint_mod_eq i y
      have hend :
          (p i).coeff 0 *
              (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                1 / 4 - D i (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) ^ 2 else 0) +
            (p i).coeff r *
              (if S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
                1 / 4 - D i (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) ^ 2 else 0) =
            if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
              (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 else 0 := by
        rw [hmod]
        by_cases hj : S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val
        · simp only [hj, ite_true, D, a, dite_true, Nat.cast_zero]
          exact endpoint_centered_sq_deficit hr (hp i)
        · simp only [hj, ite_false, mul_zero, add_zero]
      have hend2 :
          (p i).coeff 0 *
              (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                (if 0 < (if h : i = i then (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) else y ⟨i, h⟩).val ∧
                    (if h : i = i then (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) else y ⟨i, h⟩).val < r
                  then 1 / 4 - D i (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) ^ 2 else 0)
              else 0) +
            (p i).coeff r *
              (if S (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) % r = j.val then
                (if 0 < (if h : i = i then (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) else y ⟨i, h⟩).val ∧
                    (if h : i = i then (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) else y ⟨i, h⟩).val < r
                  then 1 / 4 - D i (fun l => if h : l = i then ⟨r, Nat.lt_succ_self r⟩ else y ⟨l, h⟩) ^ 2 else 0)
              else 0) = 0 := by simp
      rw [hend, hend2, zero_add]
      congr 1
      apply sum_congr rfl
      intro u _
      by_cases hu : 0 < u.val ∧ u.val < r
      · simp only [hu, and_self, ite_true, ↓reduceDIte]
      · simp only [hu, ite_false]
    have h1_nonneg (j : Fin r) :
        0 ≤ ∑ y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1),
          (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
            (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
              (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 else 0) :=
      sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun l _ => (hp l.1).nonneg _) (by
        split_ifs
        · exact mul_nonneg (sub_nonneg.mpr (interiorMass_le_one hr (hp i))) (sq_nonneg _)
        · exact le_rfl)
    calc
      (∑ j : Fin r, |∑ x, if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0|)
          ≤ (∑ j : Fin r, ∑ y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1),
              (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
                (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                  (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 else 0)) +
            (∑ j : Fin r, |∑ x, if S x % r = j.val then
              tupleWeight p x * (if 0 < (x i).val ∧ (x i).val < r then (1 / 4 - D i x ^ 2) else 0)
            else 0|) := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _
        rw [hsplit j]
        exact (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (h1_nonneg j)).le le_rfl)
      _ ≤ (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 + interiorMass r (p i) := by
        apply add_le_add
        · rw [sum_comm]
          have hsum_j (y : {l : Fin (m + 1) // l ≠ i} → Fin (r + 1)) :
              (∑ j : Fin r,
                (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
                  (if S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r = j.val then
                    (1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2 else 0)) =
              (∏ l : {l : Fin (m + 1) // l ≠ i}, (p l.1).coeff (y l).val) *
                ((1 - interiorMass r (p i)) * (a i - 1 / 2) ^ 2) := by
            rw [← mul_sum]
            congr 1
            let r0 : Fin r := ⟨S (fun l => if h : l = i then ⟨0, Nat.succ_pos r⟩ else y ⟨l, h⟩) % r,
              Nat.mod_lt _ hr⟩
            rw [sum_eq_single r0]
            · simp [r0]
            · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
            · intro hm; exact (hm (mem_univ _)).elim
          simp_rw [hsum_j, ← sum_mul, subtype_prod_sum_one hp i, one_mul]
          exact le_rfl
        · calc
            _ ≤ ∑ j : Fin r, ∑ x : Fin (m + 1) → Fin (r + 1),
                if S x % r = j.val then tupleWeight p x * ind i x else 0 := by
              apply sum_le_sum; intro j _
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
              by_cases hmod : S x % r = j.val
              · simp only [hmod, ite_true]
                by_cases hu : 0 < (x i).val ∧ (x i).val < r
                · simp only [hu, and_self, ite_true, ind, abs_mul,
                    abs_of_nonneg (tupleWeight_nonneg hp x)]
                  have hDsq : D i x ^ 2 ≤ 1 := by
                    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hD_abs i x) 2
                    simpa [sq_abs] using h1
                  have habs : |1 / 4 - D i x ^ 2| ≤ 1 :=
                    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (D i x)]⟩
                  exact mul_le_mul_of_nonneg_left habs (tupleWeight_nonneg hp x)
                · simp only [hu, ite_false, ind, mul_zero, abs_zero, le_rfl]
              · simp only [hmod, ite_false, abs_zero, le_rfl]
            _ = ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * ind i x := by
              rw [sum_comm]
              apply sum_congr rfl
              intro x _
              rw [sum_eq_single ⟨S x % r, Nat.mod_lt _ hr⟩]
              · simp
              · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
              · intro hm; exact (hm (mem_univ _)).elim
            _ = interiorMass r (p i) := interior_indicator_sum hp i
      _ ≤ (a i - 1 / 2) ^ 2 + interiorMass r (p i) := by
        have ht0 : 0 ≤ interiorMass r (p i) := interiorMass_nonneg (hp i)
        nlinarith [sq_nonneg (a i - 1 / 2)]
  have hoff_bound :
      (∑ j : Fin r, ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i,
          |∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0|) ≤
        (∑ i, interiorMass r (p i)) ^ 2 := by
    calc
      _ ≤ ∑ j : Fin r, ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i,
          ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (ind i x * ind k x) else 0 := by
        apply sum_le_sum; intro j _
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro k _
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (tupleWeight_nonneg hp x), abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hZ_abs i x) (hZ_abs k x) (abs_nonneg _) (by dsimp [ind]; split_ifs <;> norm_num))
            (tupleWeight_nonneg hp x)
        · simp
      _ = ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i,
          ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * (ind i x * ind k x) := by
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        rw [sum_comm]
        apply sum_congr rfl; intro k _
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        rw [sum_eq_single ⟨S x % r, Nat.mod_lt _ hr⟩]
        · simp
        · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      _ = ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, interiorMass r (p i) * interiorMass r (p k) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro k hk
        exact interior_pair_indicator_sum hp (mem_erase.mp hk).1.symm
      _ ≤ ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), interiorMass r (p i) * interiorMass r (p k) := by
        apply sum_le_sum; intro i _
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun k _ _ => mul_nonneg (interiorMass_nonneg (hp i)) (interiorMass_nonneg (hp k)))
      _ = (∑ i, interiorMass r (p i)) ^ 2 := by
        rw [sq, sum_mul]; simp_rw [mul_sum]
  have hmean_bound :
      (∑ j : Fin r,
          if rowMass (gridRows (m + 1) r P) j = 0 then 0 else
            (∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 /
                rowMass (gridRows (m + 1) r P) j) ≤
        (∑ i, interiorMass r (p i)) + (∑ i, interiorMass r (p i)) ^ 2 := by
    have hcs (j : Fin r) :
        (if rowMass (gridRows (m + 1) r P) j = 0 then 0 else
          (∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 /
              rowMass (gridRows (m + 1) r P) j) ≤
        ∑ x : Fin (m + 1) → Fin (r + 1),
          if S x % r = j.val then tupleWeight p x * M x ^ 2 else 0 := by
      let w := rowMass (gridRows (m + 1) r P) j
      have hw_eq : w = ∑ x : Fin (m + 1) → Fin (r + 1), if S x % r = j.val then tupleWeight p x else 0 := by
        have h := tupleWeight_row_sum hr hp j (fun _ => 1)
        simp only [mul_one] at h; exact h
      by_cases hw0 : w = 0
      · rw [ite_eq_left hw0]
        exact sum_nonneg fun x _ => by
          split_ifs
          · exact mul_nonneg (tupleWeight_nonneg hp x) (sq_nonneg _)
          · exact le_rfl
      · rw [ite_eq_right hw0]
        have hw_pos : 0 < w := lt_of_le_of_ne (rowMass_nonneg (fun _ _ => hP.nonneg _) j) (Ne.symm hw0)
        rw [div_le_iff₀ hw_pos]
        have hcs1 :
            (∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 ≤
            (∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * M x else 0) ^ 2 := by
          have hle : |∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0| ≤
            ∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * M x else 0 := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
            split_ifs
            · rw [abs_mul, abs_of_nonneg (tupleWeight_nonneg hp x)]
              exact mul_le_mul_of_nonneg_left
                ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hZ_abs i x))
                (tupleWeight_nonneg hp x)
            · simp
          have hpow := pow_le_pow_left₀ (abs_nonneg _) hle 2
          simpa [sq_abs] using hpow
        refine hcs1.trans ?_
        have hcs2 := sum_mul_sq_le_sq_mul_sq univ
          (fun x : Fin (m + 1) → Fin (r + 1) =>
            if S x % r = j.val then Real.sqrt (tupleWeight p x) else 0)
          (fun x : Fin (m + 1) → Fin (r + 1) =>
            if S x % r = j.val then Real.sqrt (tupleWeight p x) * M x else 0)
        have hlhs :
            (∑ x : Fin (m + 1) → Fin (r + 1),
              (if S x % r = j.val then Real.sqrt (tupleWeight p x) else 0) *
                (if S x % r = j.val then Real.sqrt (tupleWeight p x) * M x else 0)) =
            ∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * M x else 0 := by
          apply sum_congr rfl; intro x _
          split_ifs
          · rw [← mul_assoc, Real.mul_self_sqrt (tupleWeight_nonneg hp x)]
          · simp
        have hrhs1 :
            (∑ x : Fin (m + 1) → Fin (r + 1),
              (if S x % r = j.val then Real.sqrt (tupleWeight p x) else 0) ^ 2) = w := by
          rw [hw_eq]
          apply sum_congr rfl; intro x _
          split_ifs
          · exact Real.sq_sqrt (tupleWeight_nonneg hp x)
          · simp
        have hrhs2 :
            (∑ x : Fin (m + 1) → Fin (r + 1),
              (if S x % r = j.val then Real.sqrt (tupleWeight p x) * M x else 0) ^ 2) =
            ∑ x : Fin (m + 1) → Fin (r + 1),
              if S x % r = j.val then tupleWeight p x * M x ^ 2 else 0 := by
          apply sum_congr rfl; intro x _
          split_ifs
          · rw [mul_pow, Real.sq_sqrt (tupleWeight_nonneg hp x)]
          · simp
        rw [hlhs, hrhs1, hrhs2, mul_comm w] at hcs2
        exact hcs2
    calc
      _ ≤ ∑ j : Fin r, ∑ x : Fin (m + 1) → Fin (r + 1),
            if S x % r = j.val then tupleWeight p x * M x ^ 2 else 0 := sum_le_sum fun j _ => hcs j
      _ = ∑ x : Fin (m + 1) → Fin (r + 1), tupleWeight p x * M x ^ 2 := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        rw [sum_eq_single ⟨S x % r, Nat.mod_lt _ hr⟩]
        · simp
        · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      _ = (∑ i : Fin (m + 1), interiorMass r (p i)) +
          ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, interiorMass r (p i) * interiorMass r (p k) := by
        have hMsq (x : Fin (m + 1) → Fin (r + 1)) :
            M x ^ 2 = (∑ i : Fin (m + 1), ind i x) +
              ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i, ind i x * ind k x := by
          dsimp [M]
          rw [sq, sum_mul]
          simp_rw [mul_sum]
          have hsp (i : Fin (m + 1)) :
              (∑ k : Fin (m + 1), ind i x * ind k x) =
                ind i x + ∑ k ∈ univ.erase i, ind i x * ind k x := by
            rw [← add_sum_erase _ _ (mem_univ i)]
            congr 1; dsimp [ind]; split_ifs <;> norm_num
          simp_rw [hsp, sum_add_distrib]
        simp_rw [hMsq, mul_add, sum_add_distrib]
        congr 1
        · simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun i _ => interior_indicator_sum hp i
        · simp_rw [mul_sum]; rw [sum_comm]
          apply sum_congr rfl; intro i _
          rw [sum_comm]
          exact sum_congr rfl fun k hk => interior_pair_indicator_sum hp (mem_erase.mp hk).1.symm
      _ ≤ (∑ i, interiorMass r (p i)) + (∑ i, interiorMass r (p i)) ^ 2 := by
        apply add_le_add le_rfl
        calc
          _ ≤ ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), interiorMass r (p i) * interiorMass r (p k) :=
            sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              (fun k _ _ => mul_nonneg (interiorMass_nonneg (hp i)) (interiorMass_nonneg (hp k)))
          _ = (∑ i, interiorMass r (p i)) ^ 2 := by rw [sq, sum_mul]; simp_rw [mul_sum]
  -- Step 5: Combine everything via triangle inequality
  calc
    (∑ j : Fin r, rowMass (gridRows (m + 1) r P) j *
      |((m + 1 : ℕ) : ℝ) / 4 -
        massVariance (rowConditional (gridRows (m + 1) r P) j) (fun k => (k.val : ℝ))|)
        = ∑ j : Fin r, |rowMass (gridRows (m + 1) r P) j *
            (((m + 1 : ℕ) : ℝ) / 4 -
              massVariance (rowConditional (gridRows (m + 1) r P) j) (fun k => (k.val : ℝ)))| := by
          apply sum_congr rfl; intro j _
          have hw0 : 0 ≤ rowMass (gridRows (m + 1) r P) j := rowMass_nonneg (fun _ _ => hP.nonneg _) j
          rw [abs_mul, abs_of_nonneg hw0]
    _ ≤ (∑ j : Fin r, ∑ i : Fin (m + 1),
          |∑ x, if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0|) +
        (∑ j : Fin r, ∑ i : Fin (m + 1), ∑ k ∈ univ.erase i,
          |∑ x, if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0|) +
        (∑ j : Fin r,
          if rowMass (gridRows (m + 1) r P) j = 0 then 0 else
            (∑ x, if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 /
              rowMass (gridRows (m + 1) r P) j) := by
          simp_rw [← sum_add_distrib]
          apply sum_le_sum
          intro j _
          rw [hrow_id j]
          have hnn : 0 ≤ (if rowMass (gridRows (m + 1) r P) j = 0 then 0 else
              (∑ x, if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 /
                rowMass (gridRows (m + 1) r P) j) := by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (rowMass_nonneg (fun _ _ => hP.nonneg _) j)
          calc
            _ ≤ |∑ i, ∑ x, if S x % r = j.val then tupleWeight p x * (1 / 4 - D i x ^ 2) else 0| +
                |∑ i, ∑ k ∈ univ.erase i, ∑ x, if S x % r = j.val then tupleWeight p x * (Z i x * Z k x) else 0| +
                |if rowMass (gridRows (m + 1) r P) j = 0 then 0 else
                  (∑ x, if S x % r = j.val then tupleWeight p x * (∑ i, Z i x) else 0) ^ 2 /
                    rowMass (gridRows (m + 1) r P) j| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
            _ ≤ _ := by
              rw [abs_of_nonneg hnn]
              apply add_le_add _ le_rfl
              rw [sum_add_distrib]
              apply add_le_add
              · exact abs_sum_le_sum_abs _ _
              · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ((∑ i, (a i - 1 / 2) ^ 2) + ∑ i, interiorMass r (p i)) +
        (∑ i, interiorMass r (p i)) ^ 2 +
        ((∑ i, interiorMass r (p i)) + (∑ i, interiorMass r (p i)) ^ 2) := by
          apply add_le_add (add_le_add _ hoff_bound) hmean_bound
          rw [sum_comm]
          calc
            _ ≤ ∑ i : Fin (m + 1), ((a i - 1 / 2) ^ 2 + interiorMass r (p i)) :=
              sum_le_sum fun i _ => hdiag_bound i
            _ = _ := sum_add_distrib
    _ = _ := by ring

private theorem rowMass_sub_uniform_le_tv {m r : ℕ} {P : ℝ[X]} (j : Fin r) :
    |rowMass (gridRows (m + 1) r P) j - 1 / (r : ℝ)| ≤
      2 * totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r) := by
  have hsingle : |rowMass (gridRows (m + 1) r P) j - uniformMass r j| ≤
      ∑ i : Fin r, |rowMass (gridRows (m + 1) r P) i - uniformMass r i| :=
    single_le_sum (f := fun i : Fin r => |rowMass (gridRows (m + 1) r P) i - uniformMass r i|)
      (fun i _ => abs_nonneg _) (mem_univ j)
  unfold totalVariation uniformMass at hsingle ⊢
  linarith

/-- Fourier inversion bounds the uniform deviation of the reflected residue law by `2δ`. -/
theorem reflectMean_rowMass_sub_uniform_le {m r : ℕ} (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (j : Fin r) :
    |rowMass (gridRows (m + 1) r (∏ i, reflectMean r (p i))) j - 1 / (r : ℝ)| ≤
      2 * totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) := by
  let : NeZero r := ⟨hr.ne'⟩
  let P : ℝ[X] := ∏ i, p i
  let Q : ℝ[X] := ∏ i, reflectMean r (p i)
  have hP : IsLaw ((m + 1) * r) P := by simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hQ : IsLaw ((m + 1) * r) Q := by
    simpa [Q] using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
  let diff (i : ZMod r) : ℂ := (residueLaw r Q i : ℂ) - (residueUniform r i : ℂ)
  have hF (k : ZMod r) : ‖residueFourier diff k‖ ≤ 2 * δ := by
    rw [show diff = fun i => (residueLaw r Q i : ℂ) - (residueUniform r i : ℂ) from rfl,
      residueFourier_sub]
    by_cases hk : k = 0
    · subst hk
      rw [residueFourier_zero, residueFourier_zero, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        residueLaw_sum hQ]
      have hunif : ∑ _i : ZMod r, residueUniform r _i = 1 := by
        simp [residueUniform, ZMod.card, show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne']
      rw [hunif, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (totalVariation_nonneg _ _)
    · have hunif : residueFourier (fun i => (residueUniform r i : ℂ)) k = 0 := by
        simpa [residueUniform] using residueFourier_uniform k hk
      rw [hunif, sub_zero, ← residueChar_eq_fourier]
      calc
        ‖residueChar k Q‖ ≤ ‖residueChar k P‖ :=
          norm_residueChar_product_reflectMean_le k p (fun i => (hp i).degree_le)
        _ = ‖residueFourier (fun i => (residueLaw r P i : ℂ)) k‖ := by rw [residueChar_eq_fourier]
        _ ≤ 2 * totalVariation (residueLaw r P) (residueUniform r) :=
          residueFourier_nonzero_tv (residueLaw r P) k hk
        _ = 2 * δ := by rw [residueLaw_totalVariation hP]
  have hbound := norm_le_residueFourier_sup diff (2 * δ) hF (ZMod.finEquiv r j)
  dsimp [diff, residueUniform] at hbound
  rw [residueLaw_eq_rows hQ, RingEquiv.symm_apply_apply, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

private theorem second_coeff_sub_varianceLoss_abs_le {m r : ℕ} (hr : 0 < r)
    (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i))
    {η : ℝ} (hη : ∀ j : Fin r, |rowMass (gridRows (m + 1) r (∏ i, p i)) j - 1 / (r : ℝ)| ≤ η) :
    |(iteratedDeriv 2 (reflectionFrequencySum r p) 0 / 2).re -
        gridVarianceLoss (m + 1) r (∏ i, p i)| ≤
      (r : ℝ) * η *
        ((∑ i, (endpointBias r (p i) - 1 / 2) ^ 2) +
          2 * (∑ i, interiorMass r (p i)) + 2 * (∑ i, interiorMass r (p i)) ^ 2) := by
  let P : ℝ[X] := ∏ i, p i
  have hP : IsLaw ((m + 1) * r) P := by simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  let w (j : Fin r) := rowMass (gridRows (m + 1) r P) j
  let v (j : Fin r) := massVariance (rowConditional (gridRows (m + 1) r P) j) (fun k => (k.val : ℝ))
  have hL : gridVarianceLoss (m + 1) r P = ∑ j : Fin r, w j * (((m + 1 : ℕ) : ℝ) / 4 - v j) := by
    unfold gridVarianceLoss averageConditionalVariance
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    have hsum : ∑ j : Fin r, w j = 1 := gridRows_sum hr hP
    dsimp [w, v] at hsum ⊢
    rw [hsum, one_mul]
  rw [reflectionFrequencySum_second_coefficient_rows hr p hp, hL, mul_sum, ← sum_sub_distrib]
  have hdiff (j : Fin r) :
      (r : ℝ) * (w j ^ 2 * (((m + 1 : ℕ) : ℝ) / 4 - v j)) - w j * (((m + 1 : ℕ) : ℝ) / 4 - v j) =
        ((r : ℝ) * (w j - 1 / (r : ℝ))) * (w j * (((m + 1 : ℕ) : ℝ) / 4 - v j)) := by
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hr0]
  change |∑ j : Fin r, ((r : ℝ) * (w j ^ 2 * (((m + 1 : ℕ) : ℝ) / 4 - v j)) -
      w j * (((m + 1 : ℕ) : ℝ) / 4 - v j))| ≤ _
  simp_rw [hdiff]
  calc
    _ ≤ ∑ j : Fin r, |((r : ℝ) * (w j - 1 / (r : ℝ))) * (w j * (((m + 1 : ℕ) : ℝ) / 4 - v j))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin r, ((r : ℝ) * η) * (w j * |((m + 1 : ℕ) : ℝ) / 4 - v j|) := by
      apply sum_le_sum
      intro j _
      have hw0 : 0 ≤ w j := rowMass_nonneg (fun _ _ => hP.nonneg _) j
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hη j) (Nat.cast_nonneg r))
        (mul_nonneg hw0 (abs_nonneg _))
    _ = (r : ℝ) * η * ∑ j : Fin r, w j * |((m + 1 : ℕ) : ℝ) / 4 - v j| := by rw [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (conditional_variance_deviation_sum_le hr p hp)
      (mul_nonneg (Nat.cast_nonneg r) (le_trans (abs_nonneg _) (hη ⟨0, hr⟩)))

private theorem reflectionDifference_second_coefficient {ι : Type*} [Fintype ι]
    (r : ℕ) (p : ι → ℝ[X]) :
    (iteratedDeriv 2 (reflectionDifference r p) 0 / 2).re =
      (iteratedDeriv 2 (reflectionFrequencySum r p) 0 / 2).re -
        (iteratedDeriv 2 (reflectionFrequencySum r (fun i => reflectMean r (p i))) 0 / 2).re := by
  have hcd (q : ι → ℝ[X]) : ContDiffAt ℂ 2 (reflectionFrequencySum r q) 0 := by
    have hdiff : DifferentiableOn ℂ (reflectionFrequencySum r q) (Metric.ball 0 (reflectionRadius r)) := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      have hnorm : ‖z‖ ≤ 1 / 2 := by
        have h1 : ‖z‖ < reflectionRadius r := by simpa [dist_zero_right] using Metric.mem_ball.mp hz
        have h2 : reflectionRadius r ≤ 1 / 2 := by
          unfold reflectionRadius
          rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + (r : ℝ)))]
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        linarith
      have hcos : Complex.cos (z / 2) ≠ 0 := fun h => cos_half_sq_ne_zero hnorm (by simp [h])
      unfold reflectionFrequencySum
      apply DifferentiableAt.fun_sum
      intro k _
      unfold characteristicPair
      have hchar := scaledChar_differentiable r (∏ i, q i)
      exact ((hchar.differentiableAt.comp z (by fun_prop)).mul
        (hchar.differentiableAt.comp z (by fun_prop))).div (by fun_prop) (pow_ne_zero _ hcos)
    have hrad : 0 < reflectionRadius r := by unfold reflectionRadius; positivity
    exact (hdiff.analyticAt (Metric.ball_mem_nhds 0 hrad)).contDiffAt.of_le le_top
  have hfun : reflectionDifference r p =
      fun z => reflectionFrequencySum r p z - reflectionFrequencySum r (fun i => reflectMean r (p i)) z := rfl
  rw [hfun, iteratedDeriv_fun_sub (hcd p) (hcd (fun i => reflectMean r (p i))),
    sub_div, Complex.sub_re]

/-- **Lemma 3.1 (finite-grid reflection estimate)**, equation (12):
For inputs satisfying the entropy budget `H(S) ≥ log Z_{n,r}`,
`L ≥ L̃ - C r³ δ`. -/
theorem reflection_variance_loss_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ {m r : ℕ}, 1 ≤ m → 2 ≤ r → ∀ (p : Fin (m + 1) → ℝ[X]),
      (∀ i, IsLaw r (p i)) →
      Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i) →
      gridVarianceLoss (m + 1) r (∏ i, reflectMean r (p i)) -
        C * (r : ℝ) ^ 3 * totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) ≤
          gridVarianceLoss (m + 1) r (∏ i, p i) := by
  obtain ⟨C0, hC0, hlower⟩ := reflectionDifference_quadratic_lower
  refine ⟨C0 + 4 * (80000400000 : ℝ), by positivity, ?_⟩
  intro m r hm hr p hp hH
  have hr' : 0 < r := by omega
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  let δ := totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r)
  have hδ : 0 ≤ δ := totalVariation_nonneg _ _
  have hgeom := endpoint_geometry_from_entropy hm hr p hp hH
  let t := ∑ i, interiorMass r (p i)
  let b := ∑ i, (endpointBias r (p i) - 1 / 2) ^ 2
  have ht0 : 0 ≤ t := sum_nonneg fun i _ => interiorMass_nonneg (hp i)
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have htb : b + 2 * t + 2 * t ^ 2 ≤ (80000400000 : ℝ) * (r : ℝ) ^ 2 := by
    have ht_le : t ≤ 200000 * (r : ℝ) := by dsimp [t, b] at *; linarith
    have hb_le : b ≤ 200000 * (r : ℝ) := by dsimp [t, b] at *; linarith
    have ht_sq : t ^ 2 ≤ (200000 * (r : ℝ)) ^ 2 :=
      pow_le_pow_left₀ ht0 ht_le 2
    nlinarith
  have herr1 :
      |(iteratedDeriv 2 (reflectionFrequencySum r p) 0 / 2).re -
          gridVarianceLoss (m + 1) r (∏ i, p i)| ≤
        2 * (80000400000 : ℝ) * (r : ℝ) ^ 3 * δ := by
    refine (second_coeff_sub_varianceLoss_abs_le hr' p hp
      (fun j => rowMass_sub_uniform_le_tv j)).trans ?_
    calc
      (r : ℝ) * (2 * δ) * (b + 2 * t + 2 * t ^ 2)
          ≤ (r : ℝ) * (2 * δ) * ((80000400000 : ℝ) * (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left htb (by positivity)
      _ = _ := by ring
  have hgeom_ref (i : Fin (m + 1)) :
      interiorMass r (reflectMean r (p i)) = interiorMass r (p i) ∧
        endpointBias r (reflectMean r (p i)) = 1 / 2 := by
    have hzero : (reflectMean r (p i)).coeff 0 = ((p i).coeff 0 + (p i).coeff r) / 2 := by
      simp only [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le (Nat.zero_le r), Nat.sub_zero]
      ring
    have hlast : (reflectMean r (p i)).coeff r = ((p i).coeff 0 + (p i).coeff r) / 2 := by
      simp only [reflectMean, coeff_C_mul, coeff_add, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
      ring
    have hmass : endpointMass r (reflectMean r (p i)) = endpointMass r (p i) := by
      rw [endpointMass, hzero, hlast, endpointMass]; ring
    refine ⟨?_, ?_⟩
    · linarith [endpointMass_add_interiorMass hr' (hp i),
        endpointMass_add_interiorMass hr' (hp i).reflectMean]
    · unfold endpointBias
      split
      · rfl
      · next hn => exact (div_eq_iff hn).2 (by rw [hlast, hmass, endpointMass]; ring)
  have herr2 :
      |(iteratedDeriv 2 (reflectionFrequencySum r (fun i => reflectMean r (p i))) 0 / 2).re -
          gridVarianceLoss (m + 1) r (∏ i, reflectMean r (p i))| ≤
        2 * (80000400000 : ℝ) * (r : ℝ) ^ 3 * δ := by
    refine (second_coeff_sub_varianceLoss_abs_le hr' (fun i => reflectMean r (p i))
      (fun i => (hp i).reflectMean) (fun j => reflectMean_rowMass_sub_uniform_le hr' p hp j)).trans ?_
    have htb_ref :
        (∑ i, (endpointBias r (reflectMean r (p i)) - 1 / 2) ^ 2) +
          2 * (∑ i, interiorMass r (reflectMean r (p i))) +
          2 * (∑ i, interiorMass r (reflectMean r (p i))) ^ 2 ≤
        (80000400000 : ℝ) * (r : ℝ) ^ 2 := by
      simp only [(hgeom_ref _).1, (hgeom_ref _).2, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        sum_const_zero, zero_add]
      linarith
    calc
      (r : ℝ) * (2 * δ) * _ ≤ (r : ℝ) * (2 * δ) * ((80000400000 : ℝ) * (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left htb_ref (by positivity)
      _ = _ := by ring
  have hlow := hlower hm hr p hp hH
  rw [reflectionDifference_second_coefficient] at hlow
  have h1 := (abs_le.mp herr1).2
  have h2 := (abs_le.mp herr2).1
  change gridVarianceLoss (m + 1) r (∏ i, reflectMean r (p i)) -
    (C0 + 4 * 80000400000) * (r : ℝ) ^ 3 * δ ≤ gridVarianceLoss (m + 1) r (∏ i, p i)
  linarith

end BoundedSumEntropy
