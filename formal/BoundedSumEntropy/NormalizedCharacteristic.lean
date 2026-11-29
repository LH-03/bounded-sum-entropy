import BoundedSumEntropy.ScaledCharacteristic
import BoundedSumEntropy.EndpointGeometry
import BoundedSumEntropy.ComplexDisk

/-! # Control of normalized characteristic factors by endpoint comparison -/

noncomputable section

open Finset Polynomial Complex
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

def characteristicPair (r : ℕ) (p : ℝ[X]) (z : ℂ) : ℂ := scaledChar r p z*scaledChar r p (-z)

private def differenceCoordinate (r i j : ℕ) : ℝ := ((i:ℝ)-(j:ℝ))/r

theorem characteristicPair_range {r d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (z : ℂ) :
    characteristicPair r p z = ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
      ((p.coeff i*p.coeff j:ℝ):ℂ)*Complex.exp (Complex.I*(differenceCoordinate r i j:ℂ)*z) := by
  rw [characteristicPair, scaledChar_range hp, scaledChar_range hp, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show (p.coeff i:ℂ)*Complex.exp (Complex.I*((i:ℂ)/r)*z)*
        ((p.coeff j:ℂ)*Complex.exp (Complex.I*((j:ℂ)/r)*(-z))) =
      (p.coeff i:ℂ)*(p.coeff j:ℂ)*(Complex.exp (Complex.I*((i:ℂ)/r)*z)*Complex.exp (Complex.I*((j:ℂ)/r)*(-z))) by ring,
    ← Complex.exp_add, Complex.ofReal_mul]
  congr 2
  push_cast [differenceCoordinate]
  ring

theorem scaledChar_real_norm_le {r d : ℕ} {p : ℝ[X]} (hp : IsLaw d p) (x : ℝ) :
    ‖scaledChar r p (x:ℂ)‖ ≤ 1 := by
  rw [scaledChar_range hp.degree_le]
  apply (norm_sum_le _ _).trans
  have h (s : ℕ) : ‖(p.coeff s:ℂ)*Complex.exp (Complex.I*((s:ℂ)/r)*(x:ℂ))‖ = p.coeff s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg s)]
    have hs : Complex.I*((s:ℂ)/r)*(x:ℂ) = (((s:ℝ)/r*x:ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [hs, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [h]
  exact hp.sum_coeff.le

private theorem pair_coefficient_l1_le {d : ℕ} {p q : ℝ[X]} (hp : IsLaw d p) (hq : IsLaw d q) :
    ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), |p.coeff i*p.coeff j-q.coeff i*q.coeff j| ≤
      2*∑ i ∈ range (d+1), |p.coeff i-q.coeff i| := by
  let s := range (d+1)
  let D := ∑ i ∈ s, |p.coeff i-q.coeff i|
  have hp_sum : ∑ i ∈ s, p.coeff i = 1 := hp.sum_coeff
  have hq_sum : ∑ j ∈ s, q.coeff j = 1 := hq.sum_coeff
  have h (i j : ℕ) : |p.coeff i*p.coeff j-q.coeff i*q.coeff j| ≤
      p.coeff i * |p.coeff j-q.coeff j| + |p.coeff i-q.coeff i| * q.coeff j := by
    rw [show p.coeff i*p.coeff j-q.coeff i*q.coeff j =
      p.coeff i*(p.coeff j-q.coeff j)+(p.coeff i-q.coeff i)*q.coeff j by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hp.nonneg i), abs_of_nonneg (hq.nonneg j)])
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (p.coeff i * |p.coeff j-q.coeff j| + |p.coeff i-q.coeff i| * q.coeff j) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))
    _ = ∑ i ∈ s, (p.coeff i*D + |p.coeff i-q.coeff i|) := by
      apply sum_congr rfl
      intro i _
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq_sum, mul_one]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, hp_sum, one_mul]
      exact (two_mul D).symm

private theorem differenceCoordinate_abs_le {r i j : ℕ} (hr : 0 < r) (hi : i ≤ r) (hj : j ≤ r) :
    |differenceCoordinate r i j| ≤ 1 := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have hi₀ : 0 ≤ (i:ℝ) := by positivity
  have hj₀ : 0 ≤ (j:ℝ) := by positivity
  unfold differenceCoordinate
  apply abs_le.mpr
  rw [le_div_iff₀ hr', div_le_iff₀ hr']
  exact ⟨by linarith, by linarith⟩

private theorem norm_phase_real (a x : ℝ) : ‖Complex.exp (Complex.I*(a:ℂ)*(x:ℂ))‖ = 1 := by
  have h : Complex.I*(a:ℂ)*(x:ℂ) = ((a*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem norm_phase_change {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.exp (Complex.I*(a:ℂ)*((x:ℂ)+z))-Complex.exp (Complex.I*(a:ℂ)*(x:ℂ))‖ ≤ 2*‖z‖ := by
  rw [mul_add, Complex.exp_add, ← mul_sub_one, norm_mul, norm_phase_real, one_mul]
  have h : ‖Complex.I*(a:ℂ)*z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  exact (Complex.norm_exp_sub_one_le (h.trans (hz.trans (by norm_num)))).trans (by linarith)

private theorem characteristicPair_difference_formula {r : ℕ} {p q : ℝ[X]} (hp : IsLaw r p) (hq : IsLaw r q) (z : ℂ) :
    characteristicPair r p z-characteristicPair r q z = ∑ i ∈ range (r+1), ∑ j ∈ range (r+1),
      ((p.coeff i*p.coeff j-q.coeff i*q.coeff j:ℝ):ℂ)*Complex.exp (Complex.I*(differenceCoordinate r i j:ℂ)*z) := by
  simp_rw [characteristicPair_range hp.degree_le, characteristicPair_range hq.degree_le, ← sum_sub_distrib,
    Complex.ofReal_sub, ← sub_mul]

private theorem characteristicPair_diff_at_real {r : ℕ} {p q : ℝ[X]} (hp : IsLaw r p) (hq : IsLaw r q) (x : ℝ) :
    ‖characteristicPair r p (x:ℂ)-characteristicPair r q (x:ℂ)‖ ≤
      2*∑ i ∈ range (r+1), |p.coeff i-q.coeff i| := by
  rw [characteristicPair_difference_formula hp hq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  simp only [norm_mul, norm_phase_real, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact pair_coefficient_l1_le hp hq

private theorem characteristicPair_diff_increment {r : ℕ} (hr : 0 < r) {p q : ℝ[X]} (hp : IsLaw r p) (hq : IsLaw r q)
    (x : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖(characteristicPair r p ((x:ℂ)+z)-characteristicPair r q ((x:ℂ)+z))-
      (characteristicPair r p (x:ℂ)-characteristicPair r q (x:ℂ))‖ ≤
      4*‖z‖*(∑ i ∈ range (r+1), |p.coeff i-q.coeff i|) := by
  simp_rw [characteristicPair_difference_formula hp hq, ← sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ range (r+1), ∑ j ∈ range (r+1), |p.coeff i*p.coeff j-q.coeff i*q.coeff j| * (2*‖z‖) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_phase_change
        (differenceCoordinate_abs_le hr (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))) x hz)
        (abs_nonneg _)
    _ = (∑ i ∈ range (r+1), ∑ j ∈ range (r+1), |p.coeff i*p.coeff j-q.coeff i*q.coeff j|)*(2*‖z‖) := by
      simp_rw [sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (pair_coefficient_l1_le hp hq) (show 0 ≤ 2*‖z‖ by positivity)
      exact h.trans_eq (by ring)

def normalizedResidueFactor (r : ℕ) (p : ℝ[X]) (x : ℝ) (z : ℂ) : ℂ :=
  characteristicPair r p ((x:ℂ)+z)/Complex.cos (z/2)^2

private theorem normalizedResidueFactor_difference {r : ℕ} (hr : 0 < r) {p q : ℝ[X]}
    (hp : IsLaw r p) (hq : IsLaw r q) (x : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖(normalizedResidueFactor r p x z-normalizedResidueFactor r q x z)-
      (normalizedResidueFactor r p x 0-normalizedResidueFactor r q x 0)‖ ≤
      20*‖z‖*(∑ i ∈ range (r+1), |p.coeff i-q.coeff i|) := by
  let D := ∑ i ∈ range (r+1), |p.coeff i-q.coeff i|
  let h (z : ℂ) := characteristicPair r p ((x:ℂ)+z)-characteristicPair r q ((x:ℂ)+z)
  let c := Complex.cos (z/2)^2
  have hinc : ‖h z-h 0‖ ≤ 4*‖z‖*D := by
    simpa only [h, add_zero, D] using characteristicPair_diff_increment hr hp hq x hz
  have h0 : ‖h 0‖ ≤ 2*D := by simpa only [h, add_zero, D] using characteristicPair_diff_at_real hp hq x
  have hcalc : (normalizedResidueFactor r p x z-normalizedResidueFactor r q x z)-
      (normalizedResidueFactor r p x 0-normalizedResidueFactor r q x 0) = (h z-h 0)/c+h 0*(c⁻¹-1) := by
    simp only [normalizedResidueFactor, zero_div, Complex.cos_zero, one_pow, div_one, h, c, add_zero]
    ring
  rw [hcalc]
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_mul]
  have hcos := cos_half_sq_norm_lower hz
  change (1/4:ℝ) ≤ ‖c‖ at hcos
  have hcos0 : 0 < ‖c‖ := (by norm_num : (0:ℝ)<1/4).trans_le hcos
  have h₁ : ‖h z-h 0‖/‖c‖ ≤ 16*‖z‖*D := by
    calc
      _ ≤ (4*‖z‖*D)/‖c‖ := div_le_div_of_nonneg_right hinc hcos0.le
      _ ≤ (4*‖z‖*D)/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hcos
      _ = _ := by ring
  have h₂ : ‖h 0‖*‖c⁻¹-1‖ ≤ 4*‖z‖*D := by
    have hD : 0 ≤ D := sum_nonneg (fun _ _ => abs_nonneg _)
    have he : ‖c⁻¹-1‖ ≤ 2*‖z‖ := (inv_cos_half_sq_difference_bound hz).trans (by
      nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1/2-‖z‖ by linarith)])
    exact (mul_le_mul h0 he (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem scaledChar_endpointCoin {r : ℕ} (hr : 0 < r) (a : ℝ) (z : ℂ) :
    scaledChar r (endpointCoin r a) z = ((1-a:ℝ):ℂ)+(a:ℂ)*Complex.exp (Complex.I*z) := by
  rw [scaledChar, endpointCoin, eval₂_add, eval₂_C, eval₂_monomial, ← Complex.exp_nat_mul]
  change ((1-a:ℝ):ℂ) + (a:ℂ)*Complex.exp ((r:ℂ)*(Complex.I*z/(r:ℂ))) = _
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [show (r:ℂ)*(Complex.I*z/(r:ℂ))=Complex.I*z by field_simp]

private theorem characteristicPair_endpointCoin {r : ℕ} (hr : 0 < r) (a : ℝ) (k : ℕ) (z : ℂ) :
    characteristicPair r (endpointCoin r a) (((2*Real.pi*(k:ℝ):ℝ):ℂ)+z) =
      Complex.cos (z/2)^2 + (2*(a:ℂ)-1)^2*Complex.sin (z/2)^2 := by
  let w : ℂ := ((2*Real.pi*(k:ℝ):ℝ):ℂ)
  have hw : Complex.exp (Complex.I*w) = 1 := by
    rw [show Complex.I*w=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by dsimp [w]; push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  have hp : Complex.exp (Complex.I*(w+z)) = Complex.exp (Complex.I*z) := by rw [mul_add, Complex.exp_add, hw, one_mul]
  have hm : Complex.exp (Complex.I*(-(w+z))) = Complex.exp (-(Complex.I*z)) := by
    rw [mul_neg, Complex.exp_neg, hp, Complex.exp_neg]
  have hcancel : Complex.exp (Complex.I*z)*Complex.exp (-(Complex.I*z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : Complex.exp (Complex.I*z)+Complex.exp (-(Complex.I*z)) = 2*Complex.cos z := by
    rw [Complex.cos, mul_comm Complex.I z, neg_mul]
    ring
  have hdouble : Complex.cos z = 1-2*Complex.sin (z/2)^2 := by
    calc
      Complex.cos z = Complex.cos (2*(z/2)) := congrArg Complex.cos (by ring)
      _ = _ := Complex.cos_two_mul_eq_one_sub (z/2)
  change characteristicPair r (endpointCoin r a) (w+z) = _
  rw [characteristicPair, scaledChar_endpointCoin hr, scaledChar_endpointCoin hr, hp, hm, Complex.ofReal_sub, Complex.ofReal_one]
  calc
    _ = (1-(a:ℂ))^2+(a:ℂ)^2+(a:ℂ)*(1-a)*(Complex.exp (Complex.I*z)+Complex.exp (-(Complex.I*z))) := by
      linear_combination ((a:ℂ)^2)*hcancel
    _ = _ := by
      rw [hcos, hdouble]
      linear_combination -Complex.sin_sq_add_cos_sq (x := z/2)

private theorem normalizedResidueFactor_endpointCoin {r : ℕ} (hr : 0 < r) (a : ℝ) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1/2) :
    normalizedResidueFactor r (endpointCoin r a) (2*Real.pi*(k:ℝ)) z =
      1+(2*(a:ℂ)-1)^2*Complex.sin (z/2)^2/Complex.cos (z/2)^2 := by
  rw [normalizedResidueFactor, characteristicPair_endpointCoin hr a k z, add_div,
    div_self (cos_half_sq_ne_zero hz)]

theorem norm_normalizedResidueFactor_le {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖normalizedResidueFactor r p (2*Real.pi*(k:ℝ)) z‖ ≤
      1+40*interiorMass r p*‖z‖+16*(endpointBias r p-1/2)^2*‖z‖^2 := by
  let x := 2*Real.pi*(k:ℝ)
  let a := endpointBias r p
  let t := interiorMass r p
  let f := normalizedResidueFactor r p x
  let g := normalizedResidueFactor r (endpointCoin r a) x
  have ha := endpointBias_in_unit hp
  have hg := endpointCoin_isLaw hr ha.1 ha.2
  have hdiff := normalizedResidueFactor_difference hr hp hg x hz
  change ‖(f z-g z)-(f 0-g 0)‖ ≤ _ at hdiff
  rw [endpointCoin_l1 hr hp] at hdiff
  have hf0 : ‖f 0‖ ≤ 1 := by
    dsimp [f]
    rw [normalizedResidueFactor, add_zero, zero_div, Complex.cos_zero, one_pow, div_one,
      characteristicPair, norm_mul]
    exact (mul_le_mul (scaledChar_real_norm_le hp x)
      (show ‖scaledChar r p (-(x:ℂ))‖ ≤ 1 by exact_mod_cast scaledChar_real_norm_le (r := r) hp (-x))
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hg0 : g 0=1 := by
    change normalizedResidueFactor r (endpointCoin r a) (2*Real.pi*(k:ℝ)) 0=1
    rw [normalizedResidueFactor_endpointCoin hr a k (by simp)]
    simp
  have hgdev : ‖g z-g 0‖ ≤ 16*(a-1/2)^2*‖z‖^2 := by
    rw [hg0]
    change ‖normalizedResidueFactor r (endpointCoin r a) (2*Real.pi*(k:ℝ)) z-1‖ ≤ _
    rw [normalizedResidueFactor_endpointCoin hr a k hz, add_sub_cancel_left,
      show (2:ℂ)*(a:ℂ)-1 = ((2*a-1:ℝ):ℂ) by push_cast; ring, norm_div, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (sq_nonneg _)]
    have hcos := cos_half_sq_norm_lower hz
    have hsin := pow_le_pow_left₀ (norm_nonneg _) (sin_half_bound hz) 2
    have hnorm : 0 ≤ (2*a-1)^2*‖Complex.sin (z/2)‖^2 := by positivity
    calc
      _ ≤ ((2*a-1)^2*‖Complex.sin (z/2)‖^2)/(1/4) := div_le_div_of_nonneg_left hnorm (by norm_num) hcos
      _ ≤ ((2*a-1)^2*‖z‖^2)/(1/4) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have he : f z = (f 0+(g z-g 0))+((f z-g z)-(f 0-g 0)) := by ring
  change ‖f z‖ ≤ 1+40*t*‖z‖+16*(a-1/2)^2*‖z‖^2
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  exact (add_le_add (add_le_add hf0 hgdev) hdiff).trans_eq (by ring)

end BoundedSumEntropy
