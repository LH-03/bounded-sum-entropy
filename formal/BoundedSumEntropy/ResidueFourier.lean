import BoundedSumEntropy.PolynomialExpectation
import BoundedSumEntropy.FiniteDivergence
import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier coefficients of finite residue distributions -/

noncomputable section

open Finset Polynomial Complex AddChar
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

variable {r : ℕ} [NeZero r]

theorem residue_char_norm (x : ZMod r) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem residue_char_sum (x : ZMod r) :
    ∑ k : ZMod r, ZMod.stdAddChar (k*x) = if x=0 then (r:ℂ) else 0 := by
  by_cases hx : x=0
  · simp [hx, ZMod.card]
  · simp only [hx, ite_false]
    simp_rw [mul_comm _ x]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r hx)

def residueFourier (w : ZMod r → ℂ) (k : ZMod r) : ℂ :=
  ∑ j : ZMod r, w j * ZMod.stdAddChar (k*j)

theorem residueFourier_zero (w : ZMod r → ℂ) : residueFourier w 0 = ∑ j, w j := by
  simp [residueFourier]

theorem residueFourier_sub (u v : ZMod r → ℂ) (k : ZMod r) :
    residueFourier (fun j => u j-v j) k = residueFourier u k-residueFourier v k := by
  simp only [residueFourier, sub_mul, sum_sub_distrib]

theorem residueFourier_uniform (k : ZMod r) (hk : k ≠ 0) :
    residueFourier (fun _ : ZMod r => (1:ℂ)/(r:ℂ)) k = 0 := by
  rw [residueFourier, ← mul_sum]
  simp_rw [mul_comm k, residue_char_sum, ite_eq_right hk, mul_zero]

theorem residueFourier_norm_bound (w : ZMod r → ℂ) (k : ZMod r) :
    ‖residueFourier w k‖ ≤ ∑ j, ‖w j‖ := by
  unfold residueFourier
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, residue_char_norm, mul_one]

theorem residueFourier_inverse_sum (w : ZMod r → ℂ) (j : ZMod r) :
    (∑ k : ZMod r, residueFourier w k * ZMod.stdAddChar (-(k*j))) = (r:ℂ)*w j := by
  unfold residueFourier
  simp_rw [sum_mul, mul_assoc, ← map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp_rw [← mul_sum, residue_char_sum, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  exact mul_comm _ _

theorem norm_le_residueFourier_sup (w : ZMod r → ℂ) (M : ℝ)
    (hM : ∀ k, ‖residueFourier w k‖ ≤ M) (j : ZMod r) : ‖w j‖ ≤ M := by
  have h : ‖∑ k : ZMod r, residueFourier w k * ZMod.stdAddChar (-(k*j))‖ ≤ (r:ℝ)*M := by
    calc
      _ ≤ ∑ k : ZMod r, ‖residueFourier w k * ZMod.stdAddChar (-(k*j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ZMod r, M := by simp only [norm_mul, residue_char_norm, mul_one]; exact sum_le_sum (fun k _ => hM k)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  rw [residueFourier_inverse_sum, norm_mul, Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r)))

def residueUniform (r : ℕ) (_ : ZMod r) : ℝ := 1/(r:ℝ)

theorem residueFourier_nonzero_tv (w : ZMod r → ℝ) (k : ZMod r) (hk : k ≠ 0) :
    ‖residueFourier (fun j => (w j:ℂ)) k‖ ≤ 2*totalVariation w (residueUniform r) := by
  have h := residueFourier_norm_bound (fun j => (w j:ℂ)-(residueUniform r j:ℂ)) k
  rw [residueFourier_sub] at h
  have hzero : residueFourier (fun j => (residueUniform r j:ℂ)) k = 0 := by
    simpa [residueUniform] using residueFourier_uniform k hk
  rw [hzero, sub_zero] at h
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  unfold totalVariation
  linarith

def residueLaw (r : ℕ) [NeZero r] (p : ℝ[X]) (j : ZMod r) : ℝ :=
  polynomialScore (fun s => if (s:ZMod r)=j then 1 else 0) p

def residueChar (k : ZMod r) (p : ℝ[X]) : ℂ := p.eval₂ Complex.ofRealHom (ZMod.stdAddChar k)

theorem residueChar_mul (k : ZMod r) (p q : ℝ[X]) :
    residueChar k (p*q) = residueChar k p*residueChar k q := by
  simp [residueChar, eval₂_mul]

private theorem residueChar_pow_value (k : ZMod r) (s : ℕ) :
    ZMod.stdAddChar k ^ s = ZMod.stdAddChar (k*(s:ZMod r)) := by
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul_eq_pow]

theorem residueChar_eq_fourier (k : ZMod r) (p : ℝ[X]) :
    residueChar k p = residueFourier (fun j => (residueLaw r p j:ℂ)) k := by
  unfold residueChar residueFourier residueLaw
  simp only [eval₂_eq_sum, Polynomial.sum_def, polynomialScore_support, Complex.ofReal_sum]
  have h (j : ZMod r) (s : ℕ) : ((p.coeff s * (if (s:ZMod r)=j then 1 else 0):ℝ):ℂ) * ZMod.stdAddChar (k*j) =
      if (s:ZMod r)=j then (p.coeff s:ℂ) * ZMod.stdAddChar (k*j) else 0 := by
    split_ifs <;> simp
  simp_rw [sum_mul, h]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [residueChar_pow_value, sum_eq_single (s:ZMod r)]
  · rw [ite_eq_left rfl]
    rfl
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem finEquiv_eq_natCast (j : Fin r) : ZMod.finEquiv r j = (j.val:ZMod r) := by
  apply ZMod.val_injective r
  rw [ZMod.val_natCast_of_lt j.isLt]
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => rfl

theorem residueLaw_eq_rows {m : ℕ} {p : ℝ[X]} (hp : IsLaw ((m+1)*r) p) (j : ZMod r) :
    residueLaw r p j = rowMass (gridRows (m+1) r p) ((ZMod.finEquiv r).symm j) := by
  unfold residueLaw
  rw [polynomialScore_range _ hp.degree_le]
  let f (s : ℕ) := p.coeff s*(if (s:ZMod r)=j then 1 else 0)
  change (∑ s ∈ range ((m+1)*r+1), f s) = _
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [← rowSum_eq_range (m := m) hr f (fun s hs => by
    change p.coeff s * _ = _
    rw [coeff_eq_zero_of_natDegree_lt (hp.degree_le.trans_lt hs), zero_mul])]
  have hval (i : Fin r) (k : Fin (m+2)) : ((k.val*r+i.val:ℕ):ZMod r) = ZMod.finEquiv r i := by
    rw [finEquiv_eq_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hrow (i : Fin r) : (∑ k : Fin (m+2), f (k.val*r+i.val)) =
      if i=(ZMod.finEquiv r).symm j then rowMass (gridRows (m+1) r p) i else 0 := by
    have h : ZMod.finEquiv r i = j ↔ i = (ZMod.finEquiv r).symm j := Iff.intro
      (fun he => (by rw [← he, RingEquiv.symm_apply_apply])) (fun he => by rw [he, RingEquiv.apply_symm_apply])
    simp only [f, hval, h]
    by_cases hi : i=(ZMod.finEquiv r).symm j <;> simp [hi, rowMass, gridRows]
  simp_rw [hrow]
  simp

theorem residueLaw_nonneg {p : ℝ[X]} {d : ℕ} (hp : IsLaw d p) (j : ZMod r) : 0 ≤ residueLaw r p j := by
  rw [residueLaw, polynomialScore_support]
  exact sum_nonneg (fun s _ => mul_nonneg (hp.nonneg s) (by split <;> norm_num))

theorem residueLaw_sum {p : ℝ[X]} {d : ℕ} (hp : IsLaw d p) : ∑ j : ZMod r, residueLaw r p j = 1 := by
  simp_rw [residueLaw, polynomialScore_support, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  rw [← hp.sum_support]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (s:ZMod r)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem residueLaw_totalVariation {m : ℕ} {p : ℝ[X]} (hp : IsLaw ((m+1)*r) p) :
    totalVariation (residueLaw r p) (residueUniform r) =
      totalVariation (rowMass (gridRows (m+1) r p)) (uniformMass r) := by
  unfold totalVariation
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv r).symm.toEquiv _ _ (fun j => ?_)
  rw [residueLaw_eq_rows hp]
  rfl

private theorem conj_stdAddChar (k : ZMod r) : conj (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem residueChar_neg (k : ZMod r) (p : ℝ[X]) : residueChar (-k) p = conj (residueChar k p) := by
  simp only [residueChar, eval₂_eq_sum, Polynomial.sum_def, map_sum, map_mul, map_pow, conj_stdAddChar]
  apply sum_congr rfl
  intro s _
  change (p.coeff s:ℂ)*ZMod.stdAddChar (-k)^s = conj (p.coeff s:ℂ)*ZMod.stdAddChar (-k)^s
  rw [Complex.conj_ofReal]

theorem residueChar_reflect (k : ZMod r) {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    residueChar k (p.reflect r) = residueChar (-k) p := by
  have hn : ZMod.stdAddChar (-k) ≠ 0 := by
    intro he
    have h := residue_char_norm (-k)
    simp [he] at h
  let : Invertible (ZMod.stdAddChar (-k)) := invertibleOfNonzero hn
  have hpow : (ZMod.stdAddChar (-k))^r = 1 := by
    rw [residueChar_pow_value, ZMod.natCast_self, mul_zero, map_zero_eq_one]
  have h := eval₂_reflect_mul_pow Complex.ofRealHom (ZMod.stdAddChar (-k)) r p hp
  rw [invOf_eq_inv, ← map_neg_eq_inv, neg_neg, hpow, mul_one] at h
  exact h

theorem residueChar_reflectMean (k : ZMod r) {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    residueChar k (reflectMean r p) = ((residueChar k p).re:ℂ) := by
  have h : residueChar k (reflectMean r p) = (1/2:ℂ)*(residueChar k p+residueChar k (p.reflect r)) := by
    simp [reflectMean, residueChar, eval₂_add, eval₂_mul]
  rw [h, residueChar_reflect k hp, residueChar_neg]
  apply Complex.ext
  · norm_num [Complex.mul_re, Complex.div_re, Complex.div_im]
    ring
  · norm_num [Complex.mul_im, Complex.div_re, Complex.div_im]

theorem norm_residueChar_product_reflectMean_le {ι : Type*} [Fintype ι] (k : ZMod r) (p : ι → ℝ[X])
    (hp : ∀ i, (p i).natDegree ≤ r) :
    ‖residueChar k (∏ i, reflectMean r (p i))‖ ≤ ‖residueChar k (∏ i, p i)‖ := by
  have hprod (q : ι → ℝ[X]) : residueChar k (∏ i, q i) = ∏ i, residueChar k (q i) :=
    map_prod (Polynomial.eval₂RingHom Complex.ofRealHom (ZMod.stdAddChar k)) q univ
  rw [hprod, hprod, norm_prod, norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [residueChar_reflectMean k (hp i), Complex.norm_real, Real.norm_eq_abs]
  exact abs_re_le_norm _

end BoundedSumEntropy
