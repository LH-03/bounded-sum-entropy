import BoundedSumEntropy.ResidueFourier
import BoundedSumEntropy.VarianceDecomposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Fourier coefficients of centered residue moments -/

noncomputable section

open Finset Polynomial Complex
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

def firstMomentPoly (r : ℕ) (p : ℝ[X]) : ℝ[X] := C (1/(r:ℝ))*(X*p.derivative)

theorem coeff_firstMomentPoly (r : ℕ) (p : ℝ[X]) (k : ℕ) :
    (firstMomentPoly r p).coeff k = p.coeff k*((k:ℝ)/r) := by
  cases k with
  | zero => simp [firstMomentPoly]
  | succ k =>
    rw [firstMomentPoly, coeff_C_mul, coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem firstMomentPoly_degree_le (r : ℕ) (p : ℝ[X]) : (firstMomentPoly r p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by rw [coeff_firstMomentPoly, coeff_eq_zero_of_natDegree_lt hk, zero_mul])

theorem firstMomentPoly_mul (r : ℕ) (p q : ℝ[X]) :
    firstMomentPoly r (p*q) = firstMomentPoly r p*q+p*firstMomentPoly r q := by
  rw [firstMomentPoly, firstMomentPoly, firstMomentPoly, derivative_mul]
  ring

theorem firstMomentPoly_reflect {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    firstMomentPoly r (p.reflect r) = (p-firstMomentPoly r p).reflect r := by
  ext k
  rw [coeff_firstMomentPoly, coeff_reflect, coeff_reflect, coeff_sub, coeff_firstMomentPoly]
  by_cases hk : k ≤ r
  · rw [revAt_le hk, Nat.cast_sub hk]
    have hr' : (r:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hk), coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hk))]
    simp

variable {r : ℕ} [NeZero r]

theorem residueChar_range (k : ZMod r) {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    residueChar k p = ∑ s ∈ range (d+1), (p.coeff s:ℂ)*ZMod.stdAddChar (k*(s:ZMod r)) := by
  rw [residueChar, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
  apply sum_congr rfl
  intro s _
  rw [mul_comm k, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rfl

private def residueFirstMoment (k : ZMod r) (p : ℝ[X]) : ℂ := residueChar k (firstMomentPoly r p)

def centeredResidueMoment (k : ZMod r) (p : ℝ[X]) : ℂ :=
  residueFirstMoment k p-(scaledMean r p:ℂ)*residueChar k p

theorem centeredResidueMoment_range (k : ZMod r) {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    centeredResidueMoment k p = ∑ s ∈ range (d+1),
      ((p.coeff s*(((s:ℝ)/r)-scaledMean r p):ℝ):ℂ)*ZMod.stdAddChar (k*(s:ZMod r)) := by
  unfold centeredResidueMoment residueFirstMoment
  rw [residueChar_range k ((firstMomentPoly_degree_le r p).trans hp), residueChar_range k hp, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [coeff_firstMomentPoly]
  push_cast
  ring

private theorem scaledMean_eq_moment_zero (p : ℝ[X]) :
    residueFirstMoment (0:ZMod r) p = (scaledMean r p:ℂ) := by
  unfold residueFirstMoment scaledMean
  rw [residueChar_range 0 (firstMomentPoly_degree_le r p), polynomialScore_range _ le_rfl, Complex.ofReal_sum]
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, coeff_firstMomentPoly]

omit [NeZero r] in
theorem scaledMean_in_unit (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    0 ≤ scaledMean r p ∧ scaledMean r p ≤ 1 := by
  rw [scaledMean, polynomialScore_range _ hp.degree_le]
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (hp.nonneg _) (by positivity)), ?_⟩
  rw [← hp.sum_coeff]
  apply sum_le_sum
  intro k hk
  apply mul_le_of_le_one_right (hp.nonneg k)
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))

private theorem residueFirstMoment_reflectMean (hr : 0 < r) (k : ZMod r) {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    residueFirstMoment k (reflectMean r p) = (1/2:ℂ)*(residueFirstMoment k p+
      conj (residueChar k p-residueFirstMoment k p)) := by
  have h : firstMomentPoly r (reflectMean r p) = C (1/2:ℝ)*(firstMomentPoly r p+firstMomentPoly r (p.reflect r)) := by
    simp only [firstMomentPoly, reflectMean, derivative_mul, derivative_C, zero_mul, zero_add, derivative_add]
    ring
  unfold residueFirstMoment
  rw [h, firstMomentPoly_reflect hr hp]
  have hd : (p-firstMomentPoly r p).natDegree ≤ r :=
    (natDegree_sub_le _ _).trans (max_le hp ((firstMomentPoly_degree_le r p).trans hp))
  rw [residueChar_mul, residueChar]
  have he : (C (1/2:ℝ)).eval₂ Complex.ofRealHom (ZMod.stdAddChar k) = (1/2:ℂ) := by
    simp
  rw [he]
  change (1/2:ℂ)*residueChar k (firstMomentPoly r p+(p-firstMomentPoly r p).reflect r) = _
  have ha : ∀ a b : ℝ[X], residueChar k (a+b) = residueChar k a + residueChar k b := by simp [residueChar, eval₂_add]
  have hs : ∀ a b : ℝ[X], residueChar k (a-b) = residueChar k a - residueChar k b := by simp [residueChar, eval₂_sub]
  rw [ha, residueChar_reflect k hd, residueChar_neg, hs]

theorem scaledMean_reflectMean (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) : scaledMean r (reflectMean r p) = 1/2 := by
  have h := residueFirstMoment_reflectMean hr 0 hp.degree_le
  simp only [scaledMean_eq_moment_zero] at h
  have hz : residueChar (0:ZMod r) p = 1 := by
    rw [residueChar, AddChar.map_zero_eq_one, eval₂_at_one, hp.eval_one]
    simp
  rw [hz] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re,
    Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im] at hre
  norm_num [Complex.div_re, Complex.div_im] at hre
  linarith

theorem norm_centeredResidueMoment_reflectMean_le (hr : 0 < r) (k : ZMod r) {p : ℝ[X]} (hp : IsLaw r p) :
    ‖centeredResidueMoment k (reflectMean r p)‖ ≤ ‖centeredResidueMoment k p‖+‖residueChar k p‖/2 := by
  let c := residueChar k p
  let M := residueFirstMoment k p
  let a := centeredResidueMoment k p
  let d := M-(1/2:ℂ)*c
  have h : centeredResidueMoment k (reflectMean r p) = (1/2:ℂ)*(d-conj d) := by
    rw [centeredResidueMoment, residueFirstMoment_reflectMean hr k hp.degree_le, scaledMean_reflectMean hr hp,
      residueChar_reflectMean k hp.degree_le]
    change (1/2:ℂ)*(M+conj (c-M))-((1/2:ℝ):ℂ)*(c.re:ℂ) = _
    have he : (c.re:ℂ)=(c+conj c)/2 := by
      apply Complex.ext
      · norm_num [Complex.div_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
      · norm_num [Complex.div_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    dsimp [d]
    rw [he]
    push_cast
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat]
    ring
  rw [h, norm_mul, norm_div, norm_one, Complex.norm_two]
  have hd : ‖d-conj d‖ ≤ 2*‖d‖ := by
    have h := norm_sub_le d (conj d)
    rw [Complex.norm_conj] at h
    linarith
  have he : d=a+((scaledMean r p-1/2:ℝ):ℂ)*c := by
    dsimp [d,a,centeredResidueMoment,M,c]
    push_cast
    ring
  have hB : |scaledMean r p-1/2| ≤ 1/2 := by
    obtain ⟨h₁,h₂⟩ := scaledMean_in_unit hr hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd₂ : ‖d‖ ≤ ‖a‖+‖c‖/2 := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans_eq (by ring)
  change 1/2*‖d-conj d‖ ≤ ‖a‖+‖c‖/2
  linarith

private theorem residue_character_phase (k s : ℤ) :
    ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r)) =
      Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*(s:ℝ)/(r:ℝ):ℝ):ℂ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private theorem norm_residue_character_sub_one_le (hr : 0 < r) (k : ℤ) (s : ℕ) (hs : s ≤ r) :
    ‖ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r))-1‖ ≤
      4*Real.pi * |(k:ℝ)| * interiorMoment ((s:ℝ)/r) := by
  let u := (s:ℝ)/r
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hs)
  let K := 2*Real.pi * |(k:ℝ)|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hphase : ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r)) = Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ)) := by
    have h := residue_character_phase (r := r) k (s:ℤ)
    push_cast at h ⊢
    rw [h]
    congr 1
    dsimp [u]
    push_cast
    ring
  have hphase' : ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r)) = Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*(u-1):ℝ):ℂ)) := by
    have hcast : (((s:ℤ)-(r:ℤ)):ZMod r)=(s:ZMod r) := by
      simp
    calc
      ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r)) =
          ZMod.stdAddChar ((k:ZMod r)*(((s:ℤ)-(r:ℤ)):ZMod r)) := by rw [hcast]
      _ = Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*(u-1):ℝ):ℂ)) := by
       have h := residue_character_phase (r := r) k ((s:ℤ)-(r:ℤ))
       push_cast at h
       push_cast
       rw [h]
       congr 1
       dsimp [u]
       push_cast
       have hR : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
       field_simp
  change _ ≤ 4*Real.pi * |(k:ℝ)| * interiorMoment u
  have hplus : ‖ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r))-1‖ ≤ K*u := by
    rw [hphase]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(k:ℝ)*u)
    simpa [K, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu₀, abs_of_nonneg Real.pi_pos.le] using h
  have hminus : ‖ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r))-1‖ ≤ K*(1-u) := by
    rw [hphase']
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(k:ℝ)*(u-1))
    simpa [K, Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr hu₁),
      abs_of_nonneg Real.pi_pos.le, neg_sub] using h
  calc
    _ ≤ K*(2*interiorMoment u) := by
      by_cases hu : u ≤ 1/2
      · apply hplus.trans
        apply mul_le_mul_of_nonneg_left _ hK
        unfold interiorMoment
        nlinarith [mul_nonneg hu₀ (show 0 ≤ 1/2-u by linarith)]
      · apply hminus.trans
        apply mul_le_mul_of_nonneg_left _ hK
        unfold interiorMoment
        nlinarith [mul_nonneg (sub_nonneg.mpr hu₁) (show 0 ≤ u-1/2 by linarith)]
    _ = _ := by unfold K; ring

theorem norm_centeredResidueMoment_le {p : ℝ[X]} (hr : 0 < r) (hp : IsLaw r p) (k : ℤ) :
    ‖centeredResidueMoment (k:ZMod r) p‖ ≤ 4*Real.pi * |(k:ℝ)| * residueMoment r p := by
  let μ := scaledMean r p
  let u (s : ℕ) := (s:ℝ)/r
  let μp (s : ℕ) := p.coeff s*(u s-μ)
  let χ (s : ℕ) := ZMod.stdAddChar ((k:ZMod r)*(s:ZMod r))
  let K := 4*Real.pi * |(k:ℝ)|
  have hμ := scaledMean_in_unit hr hp
  change 0 ≤ μ ∧ μ ≤ 1 at hμ
  have hsum : ∑ s ∈ range (r+1), μp s = 0 := by
    simp only [μp, mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_coeff, one_mul]
    rw [← polynomialScore_range _ hp.degree_le]
    exact sub_self _
  have hsum' : (∑ s ∈ range (r+1), (μp s:ℂ))=0 := by rw [← Complex.ofReal_sum, hsum, Complex.ofReal_zero]
  rw [centeredResidueMoment_range _ hp.degree_le]
  change ‖∑ s ∈ range (r+1), (μp s:ℂ)*χ s‖ ≤ K*residueMoment r p
  have he : (∑ s ∈ range (r+1), (μp s:ℂ)*χ s) = ∑ s ∈ range (r+1), (μp s:ℂ)*(χ s-1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum', sub_zero]
  rw [he, residueMoment_singleton hr hp, polynomialScore_range _ hp.degree_le, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro s hs
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  have hu₀ : 0 ≤ u s := by dsimp [u]; positivity
  have hu₁ : u s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hs')
  have hU : |u s-μ| ≤ 1 := abs_le.mpr ⟨by linarith [hμ.2],by linarith [hμ.1]⟩
  have hχ : ‖χ s-1‖ ≤ K*interiorMoment (u s) := norm_residue_character_sub_one_le hr k s hs'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change |p.coeff s*(u s-μ)| * _ ≤ _
  rw [abs_mul, abs_of_nonneg (hp.nonneg s)]
  have H₀ : 0 ≤ K*interiorMoment (u s) := mul_nonneg (by dsimp [K]; positivity) (interiorMoment_nonneg hu₀ hu₁)
  have H := mul_le_mul (mul_le_of_le_one_right (hp.nonneg s) hU) hχ (norm_nonneg _) (hp.nonneg s)
  exact H.trans_eq (by dsimp [u]; ring)

end BoundedSumEntropy
