import BoundedSumEntropy.BinomialEntropyAsymptotic
import BoundedSumEntropy.FiniteDivergence

/-! # Uniform expansion of the Shannon candidate and the entropy budget -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

private theorem exp_gaussianEntropy (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (gaussianEntropy n) = Real.sqrt (Real.pi*Real.exp 1*(n:ℝ)/2) := by
  rw [gaussianEntropy, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

private theorem exp_gaussianEntropy_prev (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (gaussianEntropy (n-1)) = Real.exp (gaussianEntropy n)*Real.sqrt (1-1/(n:ℝ)) := by
  rw [exp_gaussianEntropy (n-1) (by omega), exp_gaussianEntropy n (by omega), ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  field_simp

private theorem logWeightedExp_upper (a b c d w e : ℝ) (hw : 0 ≤ w)
    (ha : a ≤ c+e) (hb : b ≤ d+e) :
    Real.log (Real.exp a+w*Real.exp b) ≤ Real.log (Real.exp c+w*Real.exp d)+e := by
  have h₁ := Real.exp_le_exp.mpr ha
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hw
  rw [Real.exp_add] at h₁ h₂
  have h : Real.exp a+w*Real.exp b ≤ (Real.exp c+w*Real.exp d)*Real.exp e := by
    rw [add_mul, mul_assoc]
    exact add_le_add h₁ h₂
  have hc : 0 < Real.exp c+w*Real.exp d := add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hw (Real.exp_nonneg _))
  have h' := Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos a) (mul_nonneg hw (Real.exp_nonneg b))) h
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at h'
  exact h'

private theorem logWeightedExp_abs (a b c d w e : ℝ) (hw : 0 ≤ w)
    (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) :
    |Real.log (Real.exp a+w*Real.exp b)-Real.log (Real.exp c+w*Real.exp d)| ≤ e := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have h₁ := logWeightedExp_upper a b c d w e hw (by linarith) (by linarith)
  have h₂ := logWeightedExp_upper c d a b w e hw (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem log_sqrt_mix_expansion {x θ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |Real.log (1-θ*(1-Real.sqrt (1-x)))+θ*x/2| ≤ 3*x^2 := by
  let b := 1-Real.sqrt (1-x)
  let y := θ*b
  have hn : 0 ≤ 1-x := by linarith
  have hb0 : 0 ≤ b := sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩)
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [Real.sqrt_nonneg (1-x)]
  have hs : (1-b)^2 = 1-x := by
    have h : 1-b=Real.sqrt (1-x) := by dsimp [b]; ring
    rw [h, Real.sq_sqrt hn]
  have hbx : b ≤ x := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
  have hy0 : 0 ≤ y := mul_nonneg hθ0 hb0
  have hyx : y ≤ x := (mul_le_of_le_one_left hb0 hθ1).trans hbx
  have hy : y ≤ 1/2 := hyx.trans hx1
  have he := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg hy0]; linarith) 1
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_of_nonneg hy0] at he
  change |y+Real.log (1-y)| ≤ y^2/(1-y) at he
  have hlog : |Real.log (1-y)+y| ≤ 2*y^2 := by
    rw [add_comm]
    apply he.trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1/2-y by linarith)]
  have hb2 : b^2 ≤ x^2 := pow_le_pow_left₀ hb0 hbx _
  have hy2 : y^2 ≤ x^2 := pow_le_pow_left₀ hy0 hyx _
  have hshift : θ*x/2-y = -(θ*b^2/2) := by
    have hx : x = 2*b-b^2 := by nlinarith only [hs]
    dsimp [y]
    linear_combination (θ/2)*hx
  change |Real.log (1-y)+θ*x/2| ≤ _
  rw [show Real.log (1-y)+θ*x/2 = (Real.log (1-y)+y)+(θ*x/2-y) by ring, hshift]
  refine (abs_add_le _ _).trans ?_
  have hnonneg : 0 ≤ θ*b^2/2 := div_nonneg (mul_nonneg hθ0 (sq_nonneg _)) (by norm_num)
  rw [abs_neg, abs_of_nonneg hnonneg]
  have hθb : θ*b^2 ≤ b^2 := mul_le_of_le_one_left (sq_nonneg _) hθ1
  linarith

def shannonLeading (n r : ℕ) : ℝ :=
  Real.log (r:ℝ)+gaussianEntropy n-(1-1/(r:ℝ))/(2*(n:ℝ))

/-- The candidate has the stated alphabet-uniform second-order expansion. -/
theorem shannon_normalizer_asymptotic (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    |Real.log (shannonZ n r)-shannonLeading n r| ≤ 40967/(n:ℝ)^2 := by
  let N := (n:ℝ)
  let R := (r:ℝ)
  let θ := 1-1/R
  let x := 1/N
  have hn' : 2 ≤ N := by change (2:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hr' : 2 ≤ R := by change (2:ℝ) ≤ (r:ℝ); exact_mod_cast hr
  have hN : 0 < N := by linarith
  have hR : 0 < R := by linarith
  have hx0 : 0 ≤ x := (one_div_pos.mpr hN).le
  have hx1 : x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn'
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (by rw [div_le_one hR]; linarith)
  have hθ1 : θ ≤ 1 := sub_le_self _ (one_div_pos.mpr hR).le
  have happrox := log_sqrt_mix_expansion hx0 hx1 hθ0 hθ1
  let Z₀ := Real.exp (gaussianEntropy n)+(R-1)*Real.exp (gaussianEntropy (n-1))
  have hZ : Z₀ = R*Real.exp (gaussianEntropy n)*(1-θ*(1-Real.sqrt (1-x))) := by
    dsimp only [Z₀]
    rw [exp_gaussianEntropy_prev n hn]
    change Real.exp (gaussianEntropy n)+(R-1)*(Real.exp (gaussianEntropy n)*Real.sqrt (1-x)) =
      R*Real.exp (gaussianEntropy n)*(1-(1-1/R)*(1-Real.sqrt (1-x)))
    generalize Real.sqrt (1-x) = b
    field_simp [hR.ne']
    ring
  have hmix : 0 < 1-θ*(1-Real.sqrt (1-x)) := by
    have hnonneg : 0 ≤ 1-Real.sqrt (1-x) := sub_nonneg.mpr (by
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩)
    have h := mul_le_of_le_one_left hnonneg hθ1
    have hs : 0 < Real.sqrt (1-x) := Real.sqrt_pos_of_pos (by linarith)
    linarith
  have hcenter : |Real.log Z₀-shannonLeading n r| ≤ 3/N^2 := by
    rw [hZ, Real.log_mul (by positivity) hmix.ne', Real.log_mul hR.ne' (Real.exp_ne_zero _), Real.log_exp, shannonLeading]
    change |Real.log R+gaussianEntropy n+_-(Real.log R+gaussianEntropy n-θ/(2*N))| ≤ _
    have hm : θ/(2*N)=θ*x/2 := by dsimp [x]; ring
    rw [hm, show ∀ a b c : ℝ, a+b-(a-c)=b+c by intros; ring]
    exact happrox.trans_eq (by dsimp [x]; ring)
  have hn₀ : 1 ≤ n-1 := by omega
  have ha := fair_binomial_entropy_asymptotic n (by omega)
  have hb := fair_binomial_entropy_asymptotic (n-1) hn₀
  have hprev : 10241/((n-1:ℕ):ℝ)^2 ≤ 40964/N^2 := by
    have hhalf : N/2 ≤ ((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; change N/2 ≤ N-1; linarith
    have hsq : (N/2)^2 ≤ ((n-1:ℕ):ℝ)^2 := pow_le_pow_left₀ (by positivity) hhalf _
    calc
      _ ≤ 10241/(N/2)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = _ := by ring
  have hcur : 10241/N^2 ≤ 40964/N^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hactual : |Real.log (shannonZ n r)-Real.log Z₀| ≤ 40964/N^2 := by
    apply logWeightedExp_abs _ _ _ _ (R-1) _ (by linarith) (ha.trans hcur) (hb.trans hprev)
  exact (abs_sub_le (Real.log (shannonZ n r)) (Real.log Z₀) (shannonLeading n r)).trans
    ((add_le_add hactual hcenter).trans_eq (by ring))

/-- The normalized entropy budget (7) for any input whose entropy attains the
candidate value or exceeds it. The loss is the conditional-variance deficit. -/
theorem entropy_budget_of_candidate {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) {P : ℝ[X]}
    (hp : IsLaw ((m+1)*r) P) (hH : Real.log (shannonZ (m+1) r) ≤ gridEntropy (m+1) r P) :
    ((m+1:ℕ):ℝ)*residueEntropyDeficit r (rowMass (gridRows (m+1) r P)) + 2*gridVarianceLoss (m+1) r P ≤
      (1-1/(r:ℝ))/2 + 40975/((m+1:ℕ):ℝ) := by
  let n : ℝ := ((m+1:ℕ):ℝ)
  let D := residueEntropyDeficit r (rowMass (gridRows (m+1) r P))
  let L := gridVarianceLoss (m+1) r P
  let θ := 1-1/(r:ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have h := (abs_le.mp (shannon_normalizer_asymptotic (m+1) r (by omega) hr)).1
  have hU := gridEntropy_gaussian_budget (by omega : 0 < r) hp
  have hD : D+2/n*L ≤ θ/(2*n)+40975/n^2 := by
    change -(40967/n^2) ≤ Real.log (shannonZ (m+1) r)-shannonLeading (m+1) r at h
    unfold shannonLeading at h
    change _ ≤ Real.log (shannonZ (m+1) r)-(Real.log (r:ℝ)+gaussianEntropy (m+1)-θ/(2*n)) at h
    change gridEntropy (m+1) r P ≤ Real.log (r:ℝ)-D+gaussianEntropy (m+1)-2/n*L+8/n^2 at hU
    have he : 40967/n^2+8/n^2=40975/n^2 := by ring
    linarith [he]
  have hD' := mul_le_mul_of_nonneg_left hD hn.le
  have hleft : n*(D+2/n*L)=n*D+2*L := by field_simp
  have hright : n*(θ/(2*n)+40975/n^2)=θ/2+40975/n := by field_simp
  change n*D+2*L ≤ θ/2+40975/n
  rwa [hleft, hright] at hD'

end BoundedSumEntropy
