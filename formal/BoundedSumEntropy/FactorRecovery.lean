import BoundedSumEntropy.Probability
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Recovering endpoint factors from the output -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def halfTurnRoot (r : ℕ) : ℂ := Complex.exp (↑(Real.pi / (r : ℝ)) * Complex.I)

private theorem halfTurnRoot_pow (r k : ℕ) :
    halfTurnRoot r ^ k = Complex.exp (↑((k : ℝ) * (Real.pi / (r : ℝ))) * Complex.I) := by
  rw [halfTurnRoot, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem halfTurnRoot_top {r : ℕ} (hr : 0 < r) : halfTurnRoot r ^ r = -1 := by
  rw [halfTurnRoot_pow, show (r : ℝ) * (Real.pi / (r:ℝ)) = Real.pi by field_simp,
    Complex.exp_pi_mul_I]

theorem halfTurnRoot_im_pos {r k : ℕ} (hk : 0 < k) (hkr : k < r) :
    0 < (halfTurnRoot r ^ k).im := by
  rw [halfTurnRoot_pow, Complex.exp_ofReal_mul_I_im]
  have hr : 0 < (r:ℝ) := by exact_mod_cast (hk.trans hkr)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have h : (k : ℝ) < r := by exact_mod_cast hkr
    calc (k : ℝ) * (Real.pi / (r:ℝ)) = Real.pi * ((k:ℝ) / r) := by ring
      _ < _ := mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hr).mpr h)

theorem eval_halfTurnRoot_im {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    ((p.map Complex.ofRealHom).eval (halfTurnRoot r)).im =
      ∑ k ∈ range (r+1), p.coeff k * (halfTurnRoot r ^ k).im := by
  rw [← eval₂_eq_eval_map, eval₂_eq_sum_range' Complex.ofRealHom (Nat.lt_succ_of_le hp.degree_le)]
  change (∑ k ∈ range (r+1), (p.coeff k : ℂ) * halfTurnRoot r ^ k).im = _
  simp [Complex.im_sum]

theorem endpoint_root_iff {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    (p.map Complex.ofRealHom).IsRoot (halfTurnRoot r) ↔ p = endpointPoly r := by
  constructor
  · intro hroot
    have hs : (∑ k ∈ range (r+1), p.coeff k * (halfTurnRoot r ^ k).im) = 0 := by
      rw [← eval_halfTurnRoot_im hp, IsRoot.def.mp hroot, Complex.zero_im]
    have hz : ∀ k ∈ range (r+1), p.coeff k * (halfTurnRoot r ^ k).im = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k hk => by
        have hkr : k ≤ r := by simpa using hk
        rcases eq_or_ne k 0 with rfl | h0
        · simp
        rcases eq_or_lt_of_le hkr with rfl | hk'
        · simp [halfTurnRoot_top hr]
        exact mul_nonneg (hp.nonneg _) (halfTurnRoot_im_pos (Nat.pos_of_ne_zero h0) hk').le).mp hs
    have hi (k : ℕ) (hk : 0 < k) (hkr : k < r) : p.coeff k = 0 :=
      (mul_eq_zero.mp (hz k (by simp; omega))).resolve_right (halfTurnRoot_im_pos hk hkr).ne'
    have hsum (f : ℕ → ℝ) (hf : ∀ k, 0 < k → k < r → f k = 0) :
        ∑ k ∈ range (r+1), f k = f 0 + f r := by
      rw [sum_range_succ, show (∑ k ∈ range r, f k) = f 0 from ?_]
      rw [sum_eq_single 0]
      · intro k hk h0
        exact hf k (Nat.pos_of_ne_zero h0) (mem_range.mp hk)
      · simp [hr]
    have hpSum := hp.sum_coeff
    rw [hsum _ hi] at hpSum
    have hval := IsRoot.def.mp hroot
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range' Complex.ofRealHom (Nat.lt_succ_of_le hp.degree_le)] at hval
    have hsumComplex : (∑ k ∈ range (r+1), Complex.ofRealHom (p.coeff k) * halfTurnRoot r ^ k) =
        Complex.ofRealHom (p.coeff 0) - Complex.ofRealHom (p.coeff r) := by
      rw [sum_range_succ, halfTurnRoot_top hr, mul_neg_one, sub_eq_add_neg]
      congr 1
      rw [sum_eq_single 0]
      · simp
      · intro k hk h0
        simp [hi k (Nat.pos_of_ne_zero h0) (mem_range.mp hk)]
      · simp [hr]
    rw [hsumComplex, ← map_sub] at hval
    have hdiff : p.coeff 0 - p.coeff r = 0 := Complex.ofReal_injective (by simpa using hval)
    apply law_ext hp (endpoint_isLaw hr)
    intro k hk
    rw [endpoint_coeff hr]
    rcases eq_or_ne k 0 with rfl | h0
    · simp; linarith
    rcases eq_or_lt_of_le hk with rfl | hkr
    · simp; linarith
    · simp [h0, hkr.ne, hi k (Nat.pos_of_ne_zero h0) hkr]
  · rintro rfl
    rw [IsRoot.def]
    simp [endpointPoly, halfTurnRoot_top hr]

private theorem endpoint_rootMultiplicity {r : ℕ} (hr : 0 < r) :
    ((endpointPoly r).map Complex.ofRealHom).rootMultiplicity (halfTurnRoot r) = 1 := by
  let p := (endpointPoly r).map Complex.ofRealHom
  let z := halfTurnRoot r
  have hp : p.IsRoot z := (endpoint_root_iff hr (endpoint_isLaw hr)).mpr rfl
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hder : p.derivative.eval z ≠ 0 := by
    simp [p, endpointPoly, derivative_mul, derivative_pow, (Nat.ne_of_gt hr), hz]
  have h0 : p ≠ 0 := fun h => hder (by simp [h])
  have hn := (rootMultiplicity_pos h0).mpr hp
  change p.rootMultiplicity z = 1
  by_contra! h
  have hn' : 1 < p.rootMultiplicity z := by omega
  have := isRoot_iterate_derivative_of_lt_rootMultiplicity hn'
  exact hder (by simpa [IsRoot.def] using this)

private theorem rootMultiplicity_prod_law {ι : Type*} {r : ℕ} (hr : 0 < r)
    (p : ι → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (s : Finset ι) :
    ((∏ i ∈ s, p i).map Complex.ofRealHom).rootMultiplicity (halfTurnRoot r) =
      (s.filter fun i => p i = endpointPoly r).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : ((p a * ∏ i ∈ s, p i).map Complex.ofRealHom) ≠ 0 := by
      apply Polynomial.map_ne_zero
      exact mul_ne_zero (hp a).ne_zero (IsLaw.prod (fun i _ => hp i)).ne_zero
    rw [prod_insert ha, Polynomial.map_mul]
    rw [Polynomial.map_mul] at hne
    rw [rootMultiplicity_mul hne, ih, filter_insert]
    by_cases h : p a = endpointPoly r
    · rw [ite_eq_left h, card_insert_of_notMem (fun hh => ha (mem_filter.mp hh).1), h,
        endpoint_rootMultiplicity hr, add_comm]
    · rw [ite_eq_right h, rootMultiplicity_eq_zero ((endpoint_root_iff hr (hp a)).not.mpr h), zero_add]

/-- An output with exactly `m` endpoint factors and a remaining factor positive at
some interior symbol determines all `m+1` inputs, up to the distinguished index. -/
theorem recover_inputs {r m : ℕ} (hr : 0 < r) (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) {f : ℝ[X]} (hf : IsLaw r f) (hf' : f ≠ endpointPoly r)
    (hout : ∏ i, p i = endpointPoly r ^ m * f) :
    ∃ i, p i = f ∧ ∀ j ≠ i, p j = endpointPoly r := by
  classical
  have hrp := rootMultiplicity_prod_law hr p hp univ
  rw [hout] at hrp
  have hzero := rootMultiplicity_eq_zero ((endpoint_root_iff hr hf).not.mpr hf')
  have hpne := (endpoint_isLaw hr).ne_zero
  have hnf := hf.ne_zero
  have heval {q : ℝ[X]} (hq : q ≠ 0) : q.map Complex.ofRealHom ≠ 0 :=
    Polynomial.map_ne_zero hq
  have hmul (d : ℕ) : (endpointPoly r ^ d * f).map Complex.ofRealHom ≠ 0 :=
    heval (mul_ne_zero (pow_ne_zero _ hpne) hnf)
  have hex (d : ℕ) : ((endpointPoly r ^ d * f).map Complex.ofRealHom).rootMultiplicity (halfTurnRoot r) = d := by
    induction d with
    | zero => simpa using hzero
    | succ d ih =>
      have hprod : endpointPoly r ^ (d+1) * f = endpointPoly r * (endpointPoly r ^ d * f) := by
        rw [pow_succ']; ac_rfl
      have hne := hmul (d+1)
      rw [hprod, Polynomial.map_mul] at hne ⊢
      rw [rootMultiplicity_mul hne, endpoint_rootMultiplicity hr, ih, add_comm]
  rw [hex] at hrp
  let s := (univ : Finset (Fin (m+1))).filter (fun i => p i ≠ endpointPoly r)
  have hs : s.card = 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m+1))))
      (fun i => p i = endpointPoly r)
    change _ + s.card = _ at this
    rw [← hrp] at this
    simpa using this
  obtain ⟨i, hsingle⟩ := card_eq_one.mp hs
  have hother (j : Fin (m+1)) (hj : j ≠ i) : p j = endpointPoly r := by
    by_contra h
    have hmem : j ∈ s := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [hsingle, mem_singleton] at hmem
    exact hj hmem
  refine ⟨i, ?_, hother⟩
  have hprod : ∏ j ∈ univ.erase i, p j = endpointPoly r ^ m := by
    rw [prod_congr rfl (fun j hj => hother j (mem_erase.mp hj).1), prod_const, card_erase_of_mem (mem_univ i)]
    simp
  rw [← mul_prod_erase _ _ (mem_univ i), hprod, mul_comm (p i)] at hout
  exact mul_left_cancel₀ (pow_ne_zero _ hpne) hout

end BoundedSumEntropy
