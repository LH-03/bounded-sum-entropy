import BoundedSumEntropy.ReflectionDisk
import BoundedSumEntropy.AnalyticReflection

/-! # The quadratic lower bound for the finite-grid reflection difference -/

noncomputable section

open Finset Polynomial Complex Metric
open scoped BigOperators Polynomial ComplexConjugate

namespace BoundedSumEntropy

private theorem reflectionRadius_pos (r : ℕ) : 0 < reflectionRadius r := by
  unfold reflectionRadius
  positivity

private theorem reflectionRadius_le_half (r : ℕ) : reflectionRadius r ≤ 1 / 2 := by
  unfold reflectionRadius
  rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + (r : ℝ)))]
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

private theorem reflectionFrequencySum_diffContOnCl {ι : Type*} [Fintype ι]
    (r : ℕ) (p : ι → ℝ[X]) :
    DiffContOnCl ℂ (reflectionFrequencySum r p) (ball 0 (reflectionRadius r)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hnorm : ‖z‖ ≤ 1 / 2 :=
    (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)).trans (reflectionRadius_le_half r)
  have hcos : Complex.cos (z / 2) ≠ 0 := fun h => cos_half_sq_ne_zero hnorm (by simp [h])
  have hDenom : DifferentiableAt ℂ (fun w : ℂ => Complex.cos (w / 2) ^ (2 * Fintype.card ι)) z := by
    fun_prop
  unfold reflectionFrequencySum
  apply DifferentiableAt.fun_sum
  intro k _
  unfold characteristicPair
  have hchar := scaledChar_differentiable r (∏ i, p i)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => scaledChar r (∏ i, p i) ((2 * Real.pi * (k : ℝ) : ℝ) + w)) z := by
    exact hchar.differentiableAt.comp z (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => scaledChar r (∏ i, p i) (-((2 * Real.pi * (k : ℝ) : ℝ) + w))) z := by
    exact hchar.differentiableAt.comp z (by fun_prop)
  exact (h₁.mul h₂).div hDenom (pow_ne_zero _ hcos)

private theorem scaledChar_add_period {r : ℕ} (hr : 0 < r) (p : ℝ[X]) (z : ℂ) :
    scaledChar r p (z + (2 * Real.pi * (r : ℝ) : ℝ)) = scaledChar r p z := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h : Complex.I * (z + (2 * Real.pi * (r : ℝ) : ℝ)) / (r : ℂ) =
      Complex.I * z / (r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [scaledChar, scaledChar, h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem characteristicPair_even (r : ℕ) (p : ℝ[X]) (z : ℂ) :
    characteristicPair r p (-z) = characteristicPair r p z := by
  simp [characteristicPair, mul_comm]

private theorem characteristicPair_add_period {r : ℕ} (hr : 0 < r) (p : ℝ[X]) (z : ℂ) :
    characteristicPair r p (z + (2 * Real.pi * (r : ℝ) : ℝ)) = characteristicPair r p z := by
  have h := scaledChar_add_period hr p (-(z + (2 * Real.pi * (r : ℝ) : ℝ)))
  rw [neg_add, neg_add_cancel_right] at h
  rw [characteristicPair, characteristicPair, scaledChar_add_period hr, neg_add, ← h]

private theorem reflectionFrequencySum_even {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) (p : ι → ℝ[X]) (z : ℂ) : reflectionFrequencySum r p (-z) = reflectionFrequencySum r p z := by
  let f (w : ℂ) (k : ℕ) := characteristicPair r (∏ i, p i) ((2 * Real.pi * (k : ℝ) : ℝ) + w)
  have hlast (w : ℂ) : f w r = characteristicPair r (∏ i, p i) w := by
    dsimp [f]
    rw [add_comm, characteristicPair_add_period hr]
  have hterm (k : ℕ) (hk : k ∈ range (r + 1)) : f (-z) k = f z (r - k) := by
    dsimp [f]
    rw [← characteristicPair_even r (∏ i, p i) ((2 * Real.pi * (k : ℝ) : ℝ) + -z),
      ← characteristicPair_add_period hr (∏ i, p i) (-((2 * Real.pi * (k : ℝ) : ℝ) + -z))]
    congr 1
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    push_cast [Nat.cast_sub hk']
    ring
  have hsum : (∑ k ∈ range r, f (-z) k) = ∑ k ∈ range r, f z k := by
    apply add_right_cancel (b := characteristicPair r (∏ i, p i) z)
    calc
      _ = ∑ k ∈ range (r + 1), f (-z) k := by
        rw [sum_range_succ, hlast, characteristicPair_even]
      _ = ∑ k ∈ range (r + 1), f z (r - k) := sum_congr rfl hterm
      _ = ∑ k ∈ range (r + 1), f z k := by simpa using sum_range_reflect (f z) (r + 1)
      _ = _ := by rw [sum_range_succ, hlast]
  change (∑ k ∈ range r, f (-z) k / Complex.cos (-z / 2) ^ (2 * Fintype.card ι)) = _
  rw [neg_div, Complex.cos_neg, ← sum_div, hsum, sum_div]
  rfl

private theorem reflectionFrequencySum_real {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) (x : ℝ) :
    (reflectionFrequencySum r p (x : ℂ)).re =
      ∑ k ∈ range r, ‖scaledChar r (∏ i, p i) ((2 * Real.pi * (k : ℝ) + x : ℝ) : ℂ)‖ ^ 2 /
        Real.cos (x / 2) ^ (2 * Fintype.card ι) := by
  unfold reflectionFrequencySum
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
    ← Complex.ofReal_pow, characteristicPair, scaledChar_neg_real, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re]

theorem reflectionDifference_real_nonneg {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) (p : ι → ℝ[X]) (hp : ∀ i, (p i).natDegree ≤ r) (x : ℝ) :
    0 ≤ (reflectionDifference r p (x : ℂ)).re := by
  rw [reflectionDifference, Complex.sub_re, sub_nonneg, reflectionFrequencySum_real, reflectionFrequencySum_real]
  apply sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (by rw [pow_mul]; positivity)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simp only [scaledChar_prod, Complex.norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_scaledChar_reflectMean_le hr (hp i) _)

private theorem residueChar_zero_of_isLaw {r d : ℕ} [NeZero r] {p : ℝ[X]} (hp : IsLaw d p) :
    residueChar (0 : ZMod r) p = 1 := by
  rw [residueChar_eq_fourier, residueFourier_zero, ← Complex.ofReal_sum, residueLaw_sum hp, Complex.ofReal_one]

theorem reflectionDifference_zero_le {m r : ℕ} (hr : 0 < r) (p : Fin (m + 1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) :
    let δ := totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r)
    (reflectionDifference r p 0).re ≤ 4 * (r : ℝ) * δ ^ 2 := by
  let : NeZero r := ⟨hr.ne'⟩
  let P := ∏ i, p i
  let Q := ∏ i, reflectMean r (p i)
  let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
  have hP : IsLaw ((m+1)*r) P := by simpa [P] using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hQ : IsLaw ((m+1)*r) Q := by simpa [Q] using IsLaw.prod (s := univ) (fun i _ => (hp i).reflectMean)
  change (reflectionDifference r p ((0 : ℝ) : ℂ)).re ≤ 4 * (r : ℝ) * δ ^ 2
  simp only [reflectionDifference, Complex.sub_re, reflectionFrequencySum_real, add_zero, zero_div, Real.cos_zero,
    one_pow, div_one, ← sum_sub_distrib]
  change (∑ k ∈ range r, (‖scaledChar r P (↑(2 * Real.pi * (k : ℝ)))‖ ^ 2 -
    ‖scaledChar r Q (↑(2 * Real.pi * (k : ℝ)))‖ ^ 2)) ≤ _
  calc
    _ ≤ ∑ _k ∈ range r, (2 * δ) ^ 2 := by
      apply sum_le_sum
      intro k hk
      have hval : (k : ZMod r).val = k := ZMod.val_natCast_of_lt (mem_range.mp hk)
      have hchar (s : ℝ[X]) : scaledChar r s (↑(2 * Real.pi * (k : ℝ) : ℝ)) = residueChar (k : ZMod r) s := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, hval] using scaledChar_at_residue s (k : ZMod r)
      rw [hchar P, hchar Q]
      by_cases hzero : (k : ZMod r) = 0
      · rw [hzero, residueChar_zero_of_isLaw hP, residueChar_zero_of_isLaw hQ, sub_self]
        exact sq_nonneg _
      · have hnorm : ‖residueChar (k : ZMod r) P‖ ≤ 2 * δ := by
          rw [residueChar_eq_fourier]
          simpa only [δ, residueLaw_totalVariation hP] using residueFourier_nonzero_tv (residueLaw r P) _ hzero
        exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem reflectionTV_le_one {m r : ℕ} (hr : 0 < r) (p : Fin (m + 1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) :
    totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) ≤ 1 := by
  let : NeZero r := ⟨hr.ne'⟩
  let w := rowMass (gridRows (m + 1) r (∏ i, p i))
  have hP : IsLaw ((m + 1) * r) (∏ i, p i) := by simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  have hw : ∀ j, 0 ≤ w j := rowMass_nonneg (fun _ _ => hP.nonneg _)
  have hu (j : Fin r) : 0 ≤ uniformMass r j := by unfold uniformMass; positivity
  calc
    totalVariation w (uniformMass r) ≤ (1 / 2 : ℝ) * ∑ j, (w j + uniformMass r j) := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
      simpa only [sub_zero, abs_sub_comm (0 : ℝ), abs_of_nonneg (hw j), abs_of_nonneg (hu j)] using
        abs_sub_le (w j) 0 (uniformMass r j)
    _ = 1 := by rw [sum_add_distrib, gridRows_sum hr hP, uniformMass_sum]; norm_num

/-- The quadratic Taylor coefficient is bounded below by an absolute constant times `-r³ δ`. -/
theorem reflectionDifference_quadratic_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ {m r : ℕ}, 1 ≤ m → 2 ≤ r → ∀ (p : Fin (m + 1) → ℝ[X]),
      (∀ i, IsLaw r (p i)) → Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i) →
      -C * (r : ℝ) ^ 3 * totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) ≤
        (iteratedDeriv 2 (reflectionDifference r p) 0 / 2).re := by
  let K := 4 + 2 * Real.exp 2000000
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨320 * K, by positivity, ?_⟩
  intro m r hm hr p hp hH
  let δ := totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r)
  change -(320 * K) * (r : ℝ) ^ 3 * δ ≤ _
  have hr' : 0 < r := by omega
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hδ : 0 ≤ δ := totalVariation_nonneg _ _
  have hF : DiffContOnCl ℂ (reflectionDifference r p) (ball 0 (reflectionRadius r)) :=
    (reflectionFrequencySum_diffContOnCl r p).sub (reflectionFrequencySum_diffContOnCl r (fun i => reflectMean r (p i)))
  have hbound (z : ℂ) (hz : z ∈ sphere 0 (reflectionRadius r)) :
      ‖reflectionDifference r p z‖ ≤ K * (r : ℝ) :=
    (norm_reflectionDifference_le hm hr p hp hH (mem_sphere_zero_iff_norm.mp hz).le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Nat.cast_nonneg r))
  have heven (z : ℂ) : reflectionDifference r p (-z) = reflectionDifference r p z := by
    simp only [reflectionDifference, reflectionFrequencySum_even hr']
  have hzero : (reflectionDifference r p 0).re ≤ K * (r : ℝ) * δ ^ 2 :=
    (reflectionDifference_zero_le hr' p hp).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [Real.exp_pos (2000000 : ℝ)]) (Nat.cast_nonneg r))
        (sq_nonneg _))
  have htaylor := even_analytic_quadratic_lower (reflectionRadius_pos r) (show 0 ≤ K * (r : ℝ) by positivity)
    hδ (reflectionTV_le_one hr' p hp) hF hbound heven (reflectionDifference_real_nonneg hr' p (fun i => (hp i).degree_le)) hzero
  have hR : 1 / (reflectionRadius r) ^ 2 = 16 * (1 + (r : ℝ)) ^ 2 := by
    rw [reflectionRadius, div_pow, one_pow, one_div_div, mul_pow]
    norm_num
  have hsq : (1 + (r : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (r : ℝ)) (show 1 + (r : ℝ) ≤ 2 * r by linarith) 2).trans_eq (by ring)
  refine le_trans ?_ htaylor
  calc
    _ = -(80 * K * (r : ℝ) * δ) * (4 * (r : ℝ) ^ 2) := by ring
    _ ≤ -(80 * K * (r : ℝ) * δ) * (1 + (r : ℝ)) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr (by positivity))
    _ = _ := by rw [div_eq_mul_inv, ← one_div, hR]; ring

#print axioms reflectionDifference_quadratic_lower

end BoundedSumEntropy
