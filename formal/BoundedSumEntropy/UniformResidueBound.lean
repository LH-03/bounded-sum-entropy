import BoundedSumEntropy.FiniteEfronStein
import BoundedSumEntropy.EndpointGeometry
import BoundedSumEntropy.Independent

/-! # Lemma 4.1: variance-loss lower bound with one uniform residue input -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

/-- The modified distinguished law with uniform residue distribution and
conditional upper-endpoint probability `a` at residue `0`. -/
def uniformResidueLaw (r : ℕ) (a : ℝ) : ℝ[X] :=
  C ((1 - a) / (r : ℝ)) + monomial r (a / (r : ℝ)) +
    ∑ k ∈ Ioo 0 r, monomial k (1 / (r : ℝ))

theorem uniformResidueLaw_coeff {r : ℕ} (hr : 0 < r) (a : ℝ) (k : ℕ) :
    (uniformResidueLaw r a).coeff k =
      if k = 0 then (1 - a) / (r : ℝ)
      else if k = r then a / (r : ℝ)
      else if k < r then 1 / (r : ℝ)
      else 0 := by
  unfold uniformResidueLaw
  rw [coeff_add, coeff_add, coeff_C, coeff_monomial, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h0 : k = 0
  · rw [h0]
    have hsum : (∑ x ∈ Ioo 0 r, if x = 0 then (1 : ℝ) / r else 0) = 0 :=
      sum_eq_zero fun x hx => by
        rw [ite_eq_right]; exact (mem_Ioo.mp hx).1.ne'
    rw [hsum]; simp [hr.ne']
  · by_cases hrk : k = r
    · rw [hrk]
      have hsum : (∑ x ∈ Ioo 0 r, if x = r then (1 : ℝ) / r else 0) = 0 :=
        sum_eq_zero fun x hx => by
          rw [ite_eq_right]; exact (mem_Ioo.mp hx).2.ne
      rw [hsum]; simp [hr.ne']
    · by_cases hlt : k < r
      · have hmem : k ∈ Ioo 0 r := mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h0, hlt⟩
        have hsum : (∑ x ∈ Ioo 0 r, if x = k then (1 : ℝ) / r else 0) = 1 / (r : ℝ) := by
          rw [sum_eq_single k]
          · simp
          · intro x _ hxk; rw [ite_eq_right hxk]
          · intro hm; exact (hm hmem).elim
        rw [hsum]; simp [h0, hrk, Ne.symm hrk, hlt]
      · have hsum : (∑ x ∈ Ioo 0 r, if x = k then (1 : ℝ) / r else 0) = 0 :=
          sum_eq_zero fun x hx => by
            rw [ite_eq_right]; intro heq; subst heq; exact hlt (mem_Ioo.mp hx).2
        rw [hsum]; simp [h0, hrk, Ne.symm hrk, hlt]

theorem uniformResidueLaw_isLaw {r : ℕ} (hr : 0 < r) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsLaw r (uniformResidueLaw r a) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ?_, ?_⟩
  · rw [uniformResidueLaw_coeff hr]
    have h0 : k ≠ 0 := by omega
    have hrk : k ≠ r := by omega
    have hlt : ¬k < r := by omega
    simp [h0, hrk, hlt]
  · rw [uniformResidueLaw_coeff hr]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr ha1) (Nat.cast_nonneg r)
    · exact div_nonneg ha0 (Nat.cast_nonneg r)
    · positivity
    · exact le_rfl
  · unfold uniformResidueLaw
    simp only [eval_add, eval_C, eval_monomial, one_pow, mul_one, eval_finsetSum, sum_const,
      Nat.card_Ioo, nsmul_eq_mul, Nat.sub_zero]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Nat.cast_sub (Nat.succ_le_of_lt hr), Nat.cast_one]
    field_simp [hr0]
    ring

/-- The CDF-deviation functional `e_i = (1/r) ∑_{k=0}^{r-1} (Pr(X_i ≤ k) - 1/2)²`. -/
def cdfBiasEnergy (r : ℕ) (p : ℝ[X]) : ℝ :=
  (1 / (r : ℝ)) * ∑ k ∈ range r, ((∑ t ∈ range (k + 1), p.coeff t) - 1 / 2) ^ 2

theorem cdfBiasEnergy_nonneg (r : ℕ) (p : ℝ[X]) : 0 ≤ cdfBiasEnergy r p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Cut-crossing identity: `(1/(2r)) E|X - X'| = 1/4 - e_i`. -/
theorem half_abs_diff_eq_cdfBiasEnergy {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    (1 / (2 * (r : ℝ))) * ∑ u : Fin (r + 1), ∑ v : Fin (r + 1),
      p.coeff u.val * p.coeff v.val * |(u.val : ℝ) - (v.val : ℝ)| =
        1 / 4 - cdfBiasEnergy r p := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcut (u v : Fin (r + 1)) :
      |(u.val : ℝ) - (v.val : ℝ)| =
        ∑ k ∈ range r,
          ((if u.val ≤ k ∧ k < v.val then (1 : ℝ) else 0) +
            (if v.val ≤ k ∧ k < u.val then (1 : ℝ) else 0)) := by
    have hdir (a b : ℕ) (hb : b ≤ r) (hab : a ≤ b) :
        (∑ k ∈ range r, if a ≤ k ∧ k < b then (1 : ℝ) else 0) = (b : ℝ) - (a : ℝ) := by
      have hfil : (range r).filter (fun k => a ≤ k ∧ k < b) = Ico a b := by
        ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [← sum_filter, hfil, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hab]
    have hzero (a b : ℕ) (hba : b ≤ a) :
        (∑ k ∈ range r, if a ≤ k ∧ k < b then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun k _ => by rw [ite_eq_right]; omega
    rw [sum_add_distrib]
    rcases le_total u.val v.val with huv | hvu
    · rw [hdir u.val v.val (Nat.le_of_lt_succ v.isLt) huv, hzero v.val u.val huv, add_zero,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast huv))]
    · rw [hzero u.val v.val hvu, hdir v.val u.val (Nat.le_of_lt_succ u.isLt) hvu, zero_add,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hvu))]
  have hsum_cut :
      (∑ u : Fin (r + 1), ∑ v : Fin (r + 1),
        p.coeff u.val * p.coeff v.val * |(u.val : ℝ) - (v.val : ℝ)|) =
      2 * ∑ k ∈ range r,
        (∑ t ∈ range (k + 1), p.coeff t) * (1 - ∑ t ∈ range (k + 1), p.coeff t) := by
    simp_rw [hcut, mul_sum]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have hkr : k < r := mem_range.mp hk
    have hF : (∑ u : Fin (r + 1), if u.val ≤ k then p.coeff u.val else 0) =
        ∑ t ∈ range (k + 1), p.coeff t := by
      rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ k then p.coeff t else 0)]
      have hsub : range (k + 1) ⊆ range (r + 1) := range_mono (by omega)
      rw [← sum_subset hsub]
      · apply sum_congr rfl; intro t ht
        rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ht))]
      · intro t _ ht
        rw [ite_eq_right]; intro hle; exact ht (mem_range.mpr (Nat.lt_succ_of_le hle))
    have hF' : (∑ v : Fin (r + 1), if k < v.val then p.coeff v.val else 0) =
        1 - ∑ t ∈ range (k + 1), p.coeff t := by
      have htot : (∑ v : Fin (r + 1), if v.val ≤ k then p.coeff v.val else 0) +
          (∑ v : Fin (r + 1), if k < v.val then p.coeff v.val else 0) = 1 := by
        rw [← sum_add_distrib]
        have hpt (v : Fin (r + 1)) :
            (if v.val ≤ k then p.coeff v.val else 0) + (if k < v.val then p.coeff v.val else 0) =
              p.coeff v.val := by
          by_cases h : v.val ≤ k
          · have hn : ¬k < v.val := by omega
            simp [h, hn]
          · have hg : k < v.val := by omega
            simp [h, hg]
        rw [sum_congr rfl fun v _ => hpt v, Fin.sum_univ_eq_sum_range]
        exact hp.sum_coeff
      linarith [hF]
    have hsplit (u v : Fin (r + 1)) :
        p.coeff u.val * p.coeff v.val *
          ((if u.val ≤ k ∧ k < v.val then (1 : ℝ) else 0) +
            (if v.val ≤ k ∧ k < u.val then (1 : ℝ) else 0)) =
        (if u.val ≤ k then p.coeff u.val else 0) * (if k < v.val then p.coeff v.val else 0) +
        (if k < u.val then p.coeff u.val else 0) * (if v.val ≤ k then p.coeff v.val else 0) := by
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, sum_add_distrib, ← sum_mul, ← mul_sum, hF, hF']
    ring
  rw [hsum_cut]
  unfold cdfBiasEnergy
  have hterm (k : ℕ) :
      let F := ∑ t ∈ range (k + 1), p.coeff t
      F * (1 - F) = 1 / 4 - (F - 1 / 2) ^ 2 := by dsimp only; ring
  simp_rw [hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp [hr0]

/-- Rounding quotient step lemma: increasing `s` by `1` increases `(s + c - j) / r` by `1`
for exactly one `j : Fin r`, and by `0` for all other `j`. -/
private theorem div_step_indicator {r : ℕ} (hr : 0 < r) (n : ℕ) (j : Fin r) :
    (n + 1 + (r - 1 - j.val)) / r =
      (n + (r - 1 - j.val)) / r + if n % r = j.val then 1 else 0 := by
  have hj : j.val < r := j.isLt
  have h1 : n + 1 + (r - 1 - j.val) = n + (r - 1 - j.val) + 1 := by omega
  rw [h1, Nat.succ_div]
  congr 1
  by_cases hmod : n % r = j.val
  · rw [ite_eq_left hmod, ite_eq_left]
    have hdiv : (n + (r - 1 - j.val) + 1) % r = 0 := by
      have : n + (r - 1 - j.val) + 1 = (n / r + 1) * r := by
        have hdm := Nat.div_add_mod n r
        rw [add_mul, one_mul, mul_comm (n / r) r]
        omega
      rw [this, Nat.mul_mod_left]
    exact Nat.dvd_of_mod_eq_zero hdiv
  · rw [ite_eq_right hmod, ite_eq_right]
    intro hdvd
    apply hmod
    have hm0 : (n + (r - 1 - j.val) + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hdm := Nat.div_add_mod n r
    have hlt : n % r < r := Nat.mod_lt n hr
    have hsum : n + (r - 1 - j.val) + 1 = (n / r) * r + (n % r + r - j.val) := by
      rw [mul_comm (n / r) r]; omega
    rw [hsum, Nat.mul_add_mod_self_right] at hm0
    by_cases hle : j.val ≤ n % r
    · have : n % r + r - j.val = r + (n % r - j.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm0
      omega

private theorem sum_div_diff_sq_eq {r : ℕ} (hr : 0 < r) (b : ℕ) (s u v : ℕ)
    (hu : u ≤ r) (hv : v ≤ r) :
    (∑ j : Fin r,
      ((((s + u + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
        (((s + v + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) =
      |(u : ℝ) - (v : ℝ)| := by
  have hle_case (s0 d : ℕ) (hd : d ≤ r) :
      (∑ j : Fin r,
        ((((s0 + d + (r - 1 - j.val)) / r : ℕ) : ℝ) -
          (((s0 + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) = (d : ℝ) := by
    have h01 (j : Fin r) :
        (s0 + d + (r - 1 - j.val)) / r = (s0 + (r - 1 - j.val)) / r ∨
        (s0 + d + (r - 1 - j.val)) / r = (s0 + (r - 1 - j.val)) / r + 1 := by
      have hmono : (s0 + (r - 1 - j.val)) / r ≤ (s0 + d + (r - 1 - j.val)) / r :=
        Nat.div_le_div_right (by omega)
      have hup : (s0 + d + (r - 1 - j.val)) / r ≤ (s0 + (r - 1 - j.val)) / r + 1 := by
        calc
          (s0 + d + (r - 1 - j.val)) / r ≤ (s0 + (r - 1 - j.val) + r) / r :=
            Nat.div_le_div_right (by omega)
          _ = (s0 + (r - 1 - j.val)) / r + 1 := Nat.add_div_right _ hr
      omega
    have hsq_eq_lin (j : Fin r) :
        ((((s0 + d + (r - 1 - j.val)) / r : ℕ) : ℝ) -
          (((s0 + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2 =
        (((s0 + d + (r - 1 - j.val)) / r : ℕ) : ℝ) -
          (((s0 + (r - 1 - j.val)) / r : ℕ) : ℝ) := by
      rcases h01 j with h | h <;> rw [h] <;> push_cast <;> ring
    simp_rw [hsq_eq_lin]
    clear h01 hsq_eq_lin hd
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep :
          (∑ j : Fin r,
            ((((s0 + (k + 1) + (r - 1 - j.val)) / r : ℕ) : ℝ) -
              (((s0 + k + (r - 1 - j.val)) / r : ℕ) : ℝ))) = 1 := by
        have hpt (j : Fin r) :
            ((((s0 + (k + 1) + (r - 1 - j.val)) / r : ℕ) : ℝ) -
              (((s0 + k + (r - 1 - j.val)) / r : ℕ) : ℝ)) =
            if (s0 + k) % r = j.val then (1 : ℝ) else 0 := by
          have h := div_step_indicator hr (s0 + k) j
          rw [show s0 + (k + 1) + (r - 1 - j.val) = s0 + k + 1 + (r - 1 - j.val) by omega, h]
          split_ifs <;> push_cast <;> ring
        simp_rw [hpt]
        rw [sum_eq_single ⟨(s0 + k) % r, Nat.mod_lt _ hr⟩]
        · simp
        · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      have htele :
          (∑ j : Fin r,
            ((((s0 + (k + 1) + (r - 1 - j.val)) / r : ℕ) : ℝ) -
              (((s0 + (r - 1 - j.val)) / r : ℕ) : ℝ))) =
          (∑ j : Fin r,
            ((((s0 + (k + 1) + (r - 1 - j.val)) / r : ℕ) : ℝ) -
              (((s0 + k + (r - 1 - j.val)) / r : ℕ) : ℝ))) +
          (∑ j : Fin r,
            ((((s0 + k + (r - 1 - j.val)) / r : ℕ) : ℝ) -
              (((s0 + (r - 1 - j.val)) / r : ℕ) : ℝ))) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring
      rw [htele, hstep, ih]
      push_cast
      ring
  rcases le_total v u with hvu | huv
  · have h := hle_case (s + v + b) (u - v) (by omega)
    have hrw : s + v + b + (u - v) = s + u + b := by omega
    rw [hrw] at h
    rw [h, Nat.cast_sub hvu, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hvu))]
  · have h := hle_case (s + u + b) (v - u) (by omega)
    have hrw : s + u + b + (v - u) = s + v + b := by omega
    rw [hrw] at h
    have hsym :
        (∑ j : Fin r,
          ((((s + u + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
            (((s + v + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) =
        ∑ j : Fin r,
          ((((s + v + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
            (((s + u + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2 :=
      sum_congr rfl fun j _ => by ring
    rw [hsym, h, Nat.cast_sub huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast huv))]

/-- Helper: Efron–Stein average over `j : Fin r` for the rounding function `F_b(j, ∑ x_i)`. -/
private theorem efronStein_rounding_average_le {r : ℕ} (hr : 0 < r) (b : ℕ) :
    ∀ (m : ℕ) (w : ℕ → Fin (r + 1) → ℝ) (q : ℕ → ℝ[X]),
      (∀ i, IsLaw r (q i)) → (∀ i u, w i u = (q i).coeff u.val) →
      (1 / (r : ℝ)) * ∑ j : Fin r,
        finiteCubeEnergy.{0, 0} w m (fun z =>
          ((((∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ≤
        ∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q i.val)) := by
  intro m
  induction m generalizing b with
  | zero =>
    intro w q _ _
    simp [finiteCubeEnergy]
  | succ m ih =>
    intro w q hq hw
    have hw_nn (i : ℕ) (u : Fin (r + 1)) : 0 ≤ w i u := by rw [hw]; exact (hq i).nonneg _
    have hw_sum (i : ℕ) : ∑ u : Fin (r + 1), w i u = 1 := by
      simp_rw [hw, Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k)]
      exact (hq i).sum_coeff
    have hsplit (j : Fin r) :
        finiteCubeEnergy.{0, 0} w (m + 1) (fun z =>
          ((((∑ i : Fin (m + 1), (finiteCubeEquiv.{0, 0} (Fin (r + 1)) (m + 1) z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) =
        (∑ z : finiteCube.{0, 0} (Fin (r + 1)) m,
          finiteCubeMass.{0, 0} (fun i => w (i + 1)) m z *
            massVariance (w 0) (fun u : Fin (r + 1) =>
              (((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ))) +
        ∑ u : Fin (r + 1), w 0 u *
          finiteCubeEnergy.{0, 0} (fun i => w (i + 1)) m (fun z =>
            ((((∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + (u.val + b) + (r - 1 - j.val)) / r : ℕ) : ℝ)) := by
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl; intro z _
        congr 1
        have hfun : (fun u : Fin (r + 1) =>
            ((((∑ i : Fin (m + 1), (finiteCubeEquiv.{0, 0} (Fin (r + 1)) (m + 1) (u, z) i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) =
          (fun u : Fin (r + 1) =>
            (((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) := by
          funext u
          rw [Fin.sum_univ_succ]; rfl
        rw [hfun]
      · apply sum_congr rfl; intro u _
        congr 1
        have hfun : (fun z : finiteCube.{0, 0} (Fin (r + 1)) m =>
            ((((∑ i : Fin (m + 1), (finiteCubeEquiv.{0, 0} (Fin (r + 1)) (m + 1) (u, z) i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) =
          (fun z : finiteCube.{0, 0} (Fin (r + 1)) m =>
            ((((∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + (u.val + b) + (r - 1 - j.val)) / r : ℕ) : ℝ)) := by
          funext z
          rw [Fin.sum_univ_succ]
          change (((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ) = _
          congr 2; omega
        rw [hfun]
    simp_rw [hsplit]
    rw [sum_add_distrib, mul_add, Fin.sum_univ_succ]
    apply add_le_add
    · -- First coordinate term
      rw [sum_comm, mul_sum]
      have hterm (z : finiteCube.{0, 0} (Fin (r + 1)) m) :
          (1 / (r : ℝ)) * ∑ j : Fin r,
            finiteCubeMass.{0, 0} (fun i => w (i + 1)) m z *
              massVariance (w 0) (fun u : Fin (r + 1) =>
                (((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) =
            finiteCubeMass.{0, 0} (fun i => w (i + 1)) m z * (1 / 4 - cdfBiasEnergy r (q 0)) := by
        rw [← mul_sum, ← mul_assoc, mul_comm (1 / (r : ℝ)), mul_assoc]
        congr 1
        simp_rw [finite_massVariance_pairwise (w 0) _ (hw_sum 0)]
        rw [← mul_sum, ← mul_assoc, sum_comm]
        have hinner (u v : Fin (r + 1)) :
            (∑ j : Fin r, w 0 u * w 0 v *
              ((((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
                (((v.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) =
              (q 0).coeff u.val * (q 0).coeff v.val * |(u.val : ℝ) - (v.val : ℝ)| := by
          rw [← mul_sum, hw 0 u, hw 0 v]
          congr 1
          let s := ∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val
          have hrew (j : Fin r) :
              u.val + s + b + (r - 1 - j.val) = s + u.val + b + (r - 1 - j.val) ∧
              v.val + s + b + (r - 1 - j.val) = s + v.val + b + (r - 1 - j.val) := by omega
          have heq : (∑ j : Fin r,
              ((((u.val + s + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
                (((v.val + s + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) =
              ∑ j : Fin r,
                ((((s + u.val + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
                  (((s + v.val + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2 :=
            sum_congr rfl fun j _ => by rw [(hrew j).1, (hrew j).2]
          rw [heq]
          exact sum_div_diff_sq_eq hr b s u.val v.val
            (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
        have hswap_u :
            (∑ u : Fin (r + 1), ∑ j : Fin r, ∑ v : Fin (r + 1), w 0 u * w 0 v *
              ((((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
                (((v.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2) =
            ∑ u : Fin (r + 1), ∑ v : Fin (r + 1), ∑ j : Fin r, w 0 u * w 0 v *
              ((((u.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ) -
                (((v.val + (∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)) ^ 2 :=
          sum_congr rfl fun u _ => sum_comm
        rw [hswap_u]
        simp_rw [hinner]
        rw [show (1 / (r : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * (r : ℝ)) by ring]
        exact half_abs_diff_eq_cdfBiasEnergy hr (hq 0)
      simp_rw [hterm, ← sum_mul, finiteCubeMass_sum (fun i => w (i + 1)) (fun i => hw_sum (i + 1)) m,
        one_mul]
      exact le_rfl
    · -- Remaining `m` coordinates by IH
      rw [sum_comm, mul_sum]
      calc
        _ = ∑ u : Fin (r + 1), w 0 u *
              ((1 / (r : ℝ)) * ∑ j : Fin r,
                finiteCubeEnergy.{0, 0} (fun i => w (i + 1)) m (fun z =>
                  ((((∑ i : Fin m, (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z i).val) + (u.val + b) + (r - 1 - j.val)) / r : ℕ) : ℝ))) := by
          apply sum_congr rfl; intro u _; rw [← mul_sum]; ring
        _ ≤ ∑ u : Fin (r + 1), w 0 u * (∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q (i.val + 1)))) := by
          apply sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (hw_nn 0 u)
          exact ih (u.val + b) (fun i => w (i + 1)) (fun i => q (i + 1)) (fun i => hq (i + 1)) (fun i v => hw (i + 1) v)
        _ = ∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q (i.val + 1))) := by
          rw [← sum_mul, hw_sum 0, one_mul]
        _ = ∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q (i.succ).val)) := rfl

/-- **Lemma 4.1 (one exactly uniform residue)**, equation (15). -/
theorem uniform_residue_varianceLoss_lower {m r : ℕ} (hr : 0 < r)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (q : Fin m → ℝ[X]) (hq : ∀ i, IsLaw r (q i)) :
    let P' : ℝ[X] := uniformResidueLaw r a * ∏ i, q i
    let Qord : ℝ[X] := ∏ i, q i
    let π (j : Fin r) : ℝ := ∑ s ∈ range (m * r + 1), if s % r = j.val then Qord.coeff s else 0
    let π_l2 : ℝ := ∑ j : Fin r, π j ^ 2
    (1 - 1 / (r : ℝ)) / 4 + (∑ i, cdfBiasEnergy r (q i)) +
        (1 - π_l2) / (4 * (r : ℝ)) + (π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 ≤
      gridVarianceLoss (m + 1) r P' := by
  classical
  dsimp only
  let P' : ℝ[X] := uniformResidueLaw r a * ∏ i, q i
  let Qord : ℝ[X] := ∏ i, q i
  have hQord : IsLaw (m * r) Qord := by
    simpa [Qord] using IsLaw.prod (s := (univ : Finset (Fin m))) (fun i _ => hq i)
  have hU : IsLaw r (uniformResidueLaw r a) := uniformResidueLaw_isLaw hr ha0 ha1
  have hP' : IsLaw ((m + 1) * r) P' := by
    simpa [P', add_mul, one_mul, add_comm] using hU.mul hQord
  let π (j : Fin r) : ℝ := ∑ s ∈ range (m * r + 1), if s % r = j.val then Qord.coeff s else 0
  let π_l2 : ℝ := ∑ j : Fin r, π j ^ 2
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  -- Step 1: Every residue row of P' has mass `1 / r` and conditional law is the mixture of F_0, F_1
  let W (x : Fin m → Fin (r + 1)) : ℝ := ∏ i, (q i).coeff (x i).val
  have hW_nn (x : Fin m → Fin (r + 1)) : 0 ≤ W x := prod_nonneg fun i _ => (hq i).nonneg _
  have hW_sum : ∑ x : Fin m → Fin (r + 1), W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun i (u : Fin (r + 1)) => (q i).coeff u.val)]
    apply prod_eq_one; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k)]
    exact (hq i).sum_coeff
  have hQord_coeff (s : ℕ) :
      Qord.coeff s = ∑ x : Fin m → Fin (r + 1), if (∑ i, (x i).val) = s then W x else 0 := by
    have h := independentSumMass_eq_coeff (fun i (k : Fin (r + 1)) => (q i).coeff k.val) s
    simp_rw [massPoly_of_law (hq _)] at h
    exact h
  let F (b : ℕ) (j : Fin r) (x : Fin m → Fin (r + 1)) : ℝ :=
    ((((∑ i, (x i).val) + b + (r - 1 - j.val)) / r : ℕ) : ℝ)
  have hrow_coeff (j : Fin r) (k : Fin (m + 2)) :
      gridRows (m + 1) r P' j k =
        (1 / (r : ℝ)) * ∑ x : Fin m → Fin (r + 1), W x *
          ((1 - a) * (if ((∑ i, (x i).val) + (r - 1 - j.val)) / r = k.val then 1 else 0) +
            a * (if ((∑ i, (x i).val) + 1 + (r - 1 - j.val)) / r = k.val then 1 else 0)) := by
    unfold gridRows P'
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => (uniformResidueLaw r a).coeff u * Qord.coeff v)]
    simp_rw [hQord_coeff, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let s := ∑ i, (x i).val
    have hs_le : s ≤ m * r := by
      calc
        s = ∑ i : Fin m, (x i).val := rfl
        _ ≤ ∑ _i : Fin m, r := sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
        _ = m * r := by simp
    have hinner :
        (∑ u ∈ range (k.val * r + j.val + 1),
          (uniformResidueLaw r a).coeff u * (if s = k.val * r + j.val - u then W x else 0)) =
        (1 / (r : ℝ)) * (W x *
          ((1 - a) * (if (s + (r - 1 - j.val)) / r = k.val then 1 else 0) +
            a * (if (s + 1 + (r - 1 - j.val)) / r = k.val then 1 else 0))) := by
      by_cases hle : s ≤ k.val * r + j.val
      · have hu_mem : k.val * r + j.val - s ∈ range (k.val * r + j.val + 1) :=
          mem_range.mpr (by omega)
        rw [sum_eq_single (k.val * r + j.val - s)]
        · have heq : s = k.val * r + j.val - (k.val * r + j.val - s) := by omega
          rw [ite_eq_left heq, uniformResidueLaw_coeff hr]
          set u := k.val * r + j.val - s
          have hstep := div_step_indicator hr s j
          have hjlt : j.val < r := j.isLt
          have hkr_add : (k.val + 1) * r = k.val * r + r := by ring
          have hdiv0 : (s + (r - 1 - j.val)) / r = k.val ↔ u < r ∧ (u = 0 → True) ∧ (0 < u → True) := by
            constructor
            · intro hd
              have h1 : k.val * r ≤ s + (r - 1 - j.val) := by
                have := Nat.div_mul_le_self (s + (r - 1 - j.val)) r; rw [hd] at this; exact this
              have h2 : s + (r - 1 - j.val) < k.val * r + r := by
                have := Nat.lt_mul_div_succ (s + (r - 1 - j.val)) hr
                rw [hd, mul_comm, hkr_add] at this; exact this
              exact ⟨by omega, fun _ => trivial, fun _ => trivial⟩
            · rintro ⟨hu_lt, _, _⟩
              have h1 : k.val * r ≤ s + (r - 1 - j.val) := by omega
              have h2 : s + (r - 1 - j.val) < (k.val + 1) * r := by rw [hkr_add]; omega
              have h3 : (s + (r - 1 - j.val)) / r ≥ k.val := by
                calc
                  k.val = (k.val * r) / r := (Nat.mul_div_cancel _ hr).symm
                  _ ≤ (s + (r - 1 - j.val)) / r := Nat.div_le_div_right h1
              have h4 : (s + (r - 1 - j.val)) / r < k.val + 1 := (Nat.div_lt_iff_lt_mul hr).mpr h2
              omega
          have hdiv1 : (s + 1 + (r - 1 - j.val)) / r = k.val ↔ 0 < u ∧ u ≤ r := by
            constructor
            · intro hd
              have h1 : k.val * r ≤ s + 1 + (r - 1 - j.val) := by
                have := Nat.div_mul_le_self (s + 1 + (r - 1 - j.val)) r; rw [hd] at this; exact this
              have h2 : s + 1 + (r - 1 - j.val) < k.val * r + r := by
                have := Nat.lt_mul_div_succ (s + 1 + (r - 1 - j.val)) hr
                rw [hd, mul_comm, hkr_add] at this; exact this
              omega
            · rintro ⟨hu_pos, hu_le⟩
              have h1 : k.val * r ≤ s + 1 + (r - 1 - j.val) := by omega
              have h2 : s + 1 + (r - 1 - j.val) < (k.val + 1) * r := by rw [hkr_add]; omega
              have h3 : (s + 1 + (r - 1 - j.val)) / r ≥ k.val := by
                calc
                  k.val = (k.val * r) / r := (Nat.mul_div_cancel _ hr).symm
                  _ ≤ (s + 1 + (r - 1 - j.val)) / r := Nat.div_le_div_right h1
              have h4 : (s + 1 + (r - 1 - j.val)) / r < k.val + 1 := (Nat.div_lt_iff_lt_mul hr).mpr h2
              omega
          by_cases hu0 : u = 0
          · have hd0 : (s + (r - 1 - j.val)) / r = k.val := hdiv0.mpr ⟨by omega, fun _ => trivial, fun _ => trivial⟩
            have hd1 : ¬((s + 1 + (r - 1 - j.val)) / r = k.val) := fun h => by have := hdiv1.mp h; omega
            simp only [hu0, ite_true, hd0, hd1, ite_false]
            ring
          · by_cases hur : u = r
            · have hd0 : ¬((s + (r - 1 - j.val)) / r = k.val) := fun h => by have := (hdiv0.mp h).1; omega
              have hd1 : (s + 1 + (r - 1 - j.val)) / r = k.val := hdiv1.mpr ⟨by omega, by omega⟩
              simp only [hur, hr.ne', ite_false, ite_true, hd0, hd1]
              ring
            · by_cases hult : u < r
              · have hd0 : (s + (r - 1 - j.val)) / r = k.val := hdiv0.mpr ⟨hult, fun _ => trivial, fun _ => trivial⟩
                have hd1 : (s + 1 + (r - 1 - j.val)) / r = k.val := hdiv1.mpr ⟨by omega, by omega⟩
                simp only [hu0, hur, hult, ite_false, ite_true, hd0, hd1]
                ring
              · have hd0 : ¬((s + (r - 1 - j.val)) / r = k.val) := fun h => by have := (hdiv0.mp h).1; omega
                have hd1 : ¬((s + 1 + (r - 1 - j.val)) / r = k.val) := fun h => by have := hdiv1.mp h; omega
                simp only [hu0, hur, hult, ite_false, hd0, hd1]
                ring
        · intro u hu hne
          rw [ite_eq_right (by have := mem_range.mp hu; omega), mul_zero]
        · intro hm; exact (hm hu_mem).elim
      · have hkr_add : (k.val + 1) * r = k.val * r + r := by ring
        have hd0 : ¬((s + (r - 1 - j.val)) / r = k.val) := by
          intro h
          have h2 : s + (r - 1 - j.val) < k.val * r + r := by
            have := Nat.lt_mul_div_succ (s + (r - 1 - j.val)) hr
            rw [h, mul_comm, hkr_add] at this; exact this
          have hjlt : j.val < r := j.isLt
          omega
        have hd1 : ¬((s + 1 + (r - 1 - j.val)) / r = k.val) := by
          intro h
          have h2 : s + 1 + (r - 1 - j.val) < k.val * r + r := by
            have := Nat.lt_mul_div_succ (s + 1 + (r - 1 - j.val)) hr
            rw [h, mul_comm, hkr_add] at this; exact this
          have hjlt : j.val < r := j.isLt
          omega
        have hzero : (∑ u ∈ range (k.val * r + j.val + 1),
            (uniformResidueLaw r a).coeff u * (if s = k.val * r + j.val - u then W x else 0)) = 0 :=
          sum_eq_zero fun u _ => by rw [ite_eq_right (by omega), mul_zero]
        rw [hzero, ite_eq_right hd0, ite_eq_right hd1]
        ring
    exact hinner
  have hrow_mass (j : Fin r) : rowMass (gridRows (m + 1) r P') j = 1 / (r : ℝ) := by
    unfold rowMass
    simp_rw [hrow_coeff j]
    rw [← mul_sum, sum_comm]
    have hinner (x : Fin m → Fin (r + 1)) :
        (∑ k : Fin (m + 2), W x *
          ((1 - a) * (if ((∑ i, (x i).val) + (r - 1 - j.val)) / r = k.val then 1 else 0) +
            a * (if ((∑ i, (x i).val) + 1 + (r - 1 - j.val)) / r = k.val then 1 else 0))) = W x := by
      let s := ∑ i, (x i).val
      have hs_le : s ≤ m * r := by
        calc s = ∑ i : Fin m, (x i).val := rfl
             _ ≤ ∑ _i : Fin m, r := sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
             _ = m * r := by simp
      have hj_le : r - 1 - j.val < r := by have := j.isLt; omega
      have h0_lt : (s + (r - 1 - j.val)) / r < m + 2 := by
        have : s + (r - 1 - j.val) < (m + 2) * r := by rw [add_mul]; omega
        exact (Nat.div_lt_iff_lt_mul hr).mpr this
      have h1_lt : (s + 1 + (r - 1 - j.val)) / r < m + 2 := by
        have : s + 1 + (r - 1 - j.val) < (m + 2) * r := by rw [add_mul]; omega
        exact (Nat.div_lt_iff_lt_mul hr).mpr this
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      have hs0 : (∑ k : Fin (m + 2), if (s + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0) = 1 := by
        rw [sum_eq_single ⟨(s + (r - 1 - j.val)) / r, h0_lt⟩]
        · simp
        · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      have hs1 : (∑ k : Fin (m + 2), if (s + 1 + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0) = 1 := by
        rw [sum_eq_single ⟨(s + 1 + (r - 1 - j.val)) / r, h1_lt⟩]
        · simp
        · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      rw [hs0, hs1]; ring
    simp_rw [hinner, hW_sum, mul_one]
  -- Step 2: Express row conditional variance via total variance over the Bernoulli coin `a`
  have hrow_var (j : Fin r) :
      massVariance (rowConditional (gridRows (m + 1) r P') j) (fun k => (k.val : ℝ)) =
        (1 - a) * massVariance W (F 0 j) + a * massVariance W (F 1 j) +
          a * (1 - a) * π j ^ 2 := by
    let p_a (b : Bool) : ℝ := if b then a else 1 - a
    have hpa_sum : ∑ b : Bool, p_a b = 1 := by simp [p_a]
    let G (b : Bool) (x : Fin m → Fin (r + 1)) : ℝ := if b then F 1 j x else F 0 j x
    have hpush (f : ℝ → ℝ) :
        (∑ k : Fin (m + 2), rowConditional (gridRows (m + 1) r P') j k * f (k.val : ℝ)) =
          ∑ b : Bool, ∑ x : Fin m → Fin (r + 1), (p_a b * W x) * f (G b x) := by
      have hrc (k : Fin (m + 2)) :
          rowConditional (gridRows (m + 1) r P') j k =
            ∑ x : Fin m → Fin (r + 1), W x *
              ((1 - a) * (if ((∑ i, (x i).val) + (r - 1 - j.val)) / r = k.val then 1 else 0) +
                a * (if ((∑ i, (x i).val) + 1 + (r - 1 - j.val)) / r = k.val then 1 else 0)) := by
        unfold rowConditional
        rw [hrow_coeff j k, hrow_mass j, mul_div_cancel_left₀ _ (one_div_ne_zero hr0)]
      simp_rw [hrc, sum_mul]
      rw [sum_comm]
      have hswap :
          (∑ b : Bool, ∑ x : Fin m → Fin (r + 1), (p_a b * W x) * f (G b x)) =
            ∑ x : Fin m → Fin (r + 1),
              (W x * ((1 - a) * f (F 0 j x) + a * f (F 1 j x))) := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        simp [p_a, G]
        ring
      rw [hswap]
      apply sum_congr rfl
      intro x _
      let s := ∑ i, (x i).val
      have hs_le : s ≤ m * r := by
        calc s = ∑ i : Fin m, (x i).val := rfl
             _ ≤ ∑ _i : Fin m, r := sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
             _ = m * r := by simp
      have hj_le : r - 1 - j.val < r := by have := j.isLt; omega
      have h0_lt : (s + (r - 1 - j.val)) / r < m + 2 := by
        have : s + (r - 1 - j.val) < (m + 2) * r := by rw [add_mul]; omega
        exact (Nat.div_lt_iff_lt_mul hr).mpr this
      have h1_lt : (s + 1 + (r - 1 - j.val)) / r < m + 2 := by
        have : s + 1 + (r - 1 - j.val) < (m + 2) * r := by rw [add_mul]; omega
        exact (Nat.div_lt_iff_lt_mul hr).mpr this
      have hterm (k : Fin (m + 2)) :
          W x * ((1 - a) * (if (s + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0) +
            a * (if (s + 1 + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0)) * f (k.val : ℝ) =
          W x * (1 - a) * (if (s + (r - 1 - j.val)) / r = k.val then f (k.val : ℝ) else 0) +
          W x * a * (if (s + 1 + (r - 1 - j.val)) / r = k.val then f (k.val : ℝ) else 0) := by
        split_ifs <;> ring
      change (∑ k : Fin (m + 2), W x * ((1 - a) * (if (s + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0) +
          a * (if (s + 1 + (r - 1 - j.val)) / r = k.val then (1 : ℝ) else 0)) * f (k.val : ℝ)) = _
      simp_rw [hterm]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hs0 : (∑ k : Fin (m + 2), if (s + (r - 1 - j.val)) / r = k.val then f (k.val : ℝ) else 0) =
          f (F 0 j x) := by
        rw [sum_eq_single ⟨(s + (r - 1 - j.val)) / r, h0_lt⟩]
        · simp [F, s]
        · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      have hs1 : (∑ k : Fin (m + 2), if (s + 1 + (r - 1 - j.val)) / r = k.val then f (k.val : ℝ) else 0) =
          f (F 1 j x) := by
        rw [sum_eq_single ⟨(s + 1 + (r - 1 - j.val)) / r, h1_lt⟩]
        · simp [F, s]
        · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h.symm)
        · intro hm; exact (hm (mem_univ _)).elim
      rw [hs0, hs1]; ring
    have hmean : massMean (rowConditional (gridRows (m + 1) r P') j) (fun k => (k.val : ℝ)) =
        massMean (fun z : Bool × (Fin m → Fin (r + 1)) => p_a z.1 * W z.2) (fun z => G z.1 z.2) := by
      unfold massMean
      rw [hpush (fun y => y), Fintype.sum_prod_type]
    have hvar_eq :
        massVariance (rowConditional (gridRows (m + 1) r P') j) (fun k => (k.val : ℝ)) =
          massVariance (fun z : Bool × (Fin m → Fin (r + 1)) => p_a z.1 * W z.2) (fun z => G z.1 z.2) := by
      unfold massVariance
      rw [hmean, hpush (fun y => (y - massMean (fun z : Bool × (Fin m → Fin (r + 1)) => p_a z.1 * W z.2) (fun z => G z.1 z.2)) ^ 2),
        Fintype.sum_prod_type]
    rw [hvar_eq, finite_product_total_variance p_a W G hpa_sum hW_sum]
    have hterm1 : (∑ b : Bool, p_a b * massVariance W (G b)) =
        (1 - a) * massVariance W (F 0 j) + a * massVariance W (F 1 j) := by
      simp [p_a, G]; ring
    have hdiff : massMean W (F 1 j) - massMean W (F 0 j) = π j := by
      unfold massMean
      rw [← sum_sub_distrib]
      have hpt (x : Fin m → Fin (r + 1)) :
          W x * F 1 j x - W x * F 0 j x =
            if (∑ i, (x i).val) % r = j.val then W x else 0 := by
        unfold F
        have h := div_step_indicator hr (∑ i, (x i).val) j
        simp only [add_zero]
        rw [h]
        split_ifs <;> push_cast <;> ring
      simp_rw [hpt]
      dsimp [π]
      simp_rw [hQord_coeff]
      have hite_sum (s : ℕ) :
          (if s % r = j.val then ∑ x : Fin m → Fin (r + 1), if (∑ i, (x i).val) = s then W x else 0 else 0) =
            ∑ x : Fin m → Fin (r + 1), if s % r = j.val ∧ (∑ i, (x i).val) = s then W x else 0 := by
        split_ifs with h <;> simp [h]
      simp_rw [hite_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      have hs_lt : (∑ i, (x i).val) < m * r + 1 := by
        have : (∑ i : Fin m, (x i).val) ≤ m * r := by
          calc _ ≤ ∑ _i : Fin m, r := sum_le_sum fun i _ => Nat.le_of_lt_succ (x i).isLt
               _ = m * r := by simp
        omega
      rw [sum_eq_single (∑ i, (x i).val)]
      · simp
      · intro s _ hne; rw [ite_eq_right]; intro h; exact hne h.2.symm
      · intro hm; exact (hm (mem_range.mpr hs_lt)).elim
    have hterm2 : massVariance p_a (fun b => massMean W (G b)) = a * (1 - a) * π j ^ 2 := by
      rw [finite_massVariance_pairwise p_a _ hpa_sum]
      simp [p_a, G]
      rw [← hdiff]
      ring
    rw [hterm1, hterm2]
  -- Step 3: Average over `j` and apply Efron–Stein
  let w_ext (i : ℕ) (u : Fin (r + 1)) : ℝ :=
    if h : i < m then (q ⟨i, h⟩).coeff u.val else if u.val = 0 then 1 else 0
  let q_ext (i : ℕ) : ℝ[X] :=
    if h : i < m then q ⟨i, h⟩ else 1
  have hq_ext (i : ℕ) : IsLaw r (q_ext i) := by
    dsimp [q_ext]
    split_ifs with h
    · exact hq ⟨i, h⟩
    · refine ⟨by simp, fun k => ?_, by simp⟩
      rw [coeff_one]; split_ifs <;> norm_num
  have hw_ext (i : ℕ) (u : Fin (r + 1)) : w_ext i u = (q_ext i).coeff u.val := by
    by_cases h : i < m <;> simp [w_ext, q_ext, h, coeff_one]
  have hW_eq (x : Fin m → Fin (r + 1)) : W x = ∏ i : Fin m, w_ext i.val (x i) := by
    unfold W; apply prod_congr rfl; intro i _; simp [w_ext, i.isLt]
  have hef_avg (b : ℕ) :
      (1 / (r : ℝ)) * ∑ j : Fin r, massVariance W (F b j) ≤
        ∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q i)) := by
    have h1 : (1 / (r : ℝ)) * ∑ j : Fin r, massVariance W (F b j) ≤
        (1 / (r : ℝ)) * ∑ j : Fin r,
          finiteCubeEnergy.{0, 0} w_ext m (fun z => F b j (finiteCubeEquiv.{0, 0} (Fin (r + 1)) m z)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum; intro j _
      rw [show W = fun x => ∏ i : Fin m, w_ext i.val (x i) from funext hW_eq]
      exact finite_function_efronStein w_ext (fun i u => by rw [hw_ext]; exact (hq_ext i).nonneg _)
        (fun i => by simp_rw [hw_ext, Fin.sum_univ_eq_sum_range (fun k => (q_ext i).coeff k)]; exact (hq_ext i).sum_coeff)
        m (F b j)
    refine h1.trans ?_
    have h2 := efronStein_rounding_average_le hr b m w_ext q_ext hq_ext hw_ext
    have hq_eq : (∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q_ext i.val))) =
        ∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q i)) :=
      sum_congr rfl fun i _ => by simp [q_ext, i.isLt]
    rw [hq_eq] at h2
    exact h2
  have havg_var :
      averageConditionalVariance (gridRows (m + 1) r P') (fun _ k => (k.val : ℝ)) ≤
        (∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q i))) + a * (1 - a) * (π_l2 / (r : ℝ)) := by
    unfold averageConditionalVariance
    simp_rw [hrow_mass, hrow_var]
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have h0 := hef_avg 0
    have h1 := hef_avg 1
    have hc : (1 / (r : ℝ)) * ((1 - a) * ∑ j : Fin r, massVariance W (F 0 j) +
        a * ∑ j : Fin r, massVariance W (F 1 j) + a * (1 - a) * π_l2) =
        (1 - a) * ((1 / (r : ℝ)) * ∑ j : Fin r, massVariance W (F 0 j)) +
        a * ((1 / (r : ℝ)) * ∑ j : Fin r, massVariance W (F 1 j)) +
        a * (1 - a) * (π_l2 / (r : ℝ)) := by dsimp [π_l2]; ring
    rw [hc]
    have hle0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ha1)
    have hle1 := mul_le_mul_of_nonneg_left h1 ha0
    linarith
  unfold gridVarianceLoss
  have hsum_m : (∑ i : Fin m, (1 / 4 - cdfBiasEnergy r (q i))) =
      (m : ℝ) / 4 - ∑ i : Fin m, cdfBiasEnergy r (q i) := by
    rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]; ring
  rw [hsum_m] at havg_var
  have halg :
      (1 - 1 / (r : ℝ)) / 4 + (1 - π_l2) / (4 * (r : ℝ)) + (π_l2 / (r : ℝ)) * (a - 1 / 2) ^ 2 =
        1 / 4 - a * (1 - a) * (π_l2 / (r : ℝ)) := by
    field_simp [hr0]
    ring
  push_cast
  linarith

end BoundedSumEntropy
