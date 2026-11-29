import BoundedSumEntropy.EntropyBudget
import BoundedSumEntropy.ResidueLoss
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
namespace BoundedSumEntropy

def scaledMean (r : ℕ) (P : ℝ[X]) : ℝ := polynomialScore (fun k => (k:ℝ)/r) P
def scaledVariance (r : ℕ) (P : ℝ[X]) : ℝ := polynomialScore (fun k => ((k:ℝ)/r - scaledMean r P)^2) P
def gridTotal (r : ℕ) (j : Fin r) (k : Fin (m+2)) : ℝ := (k.val:ℝ) + (j.val:ℝ)/r

theorem gridJointMean_eq_scaledMean {m r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw ((m+1)*r) P) :
    jointMean (gridRows (m+1) r P) (gridTotal r) = scaledMean r P := by
  unfold jointMean massMean gridRows gridTotal scaledMean
  rw [polynomialScore_range _ hp.degree_le]
  rw [← rowSum_eq_range (m := m) hr (fun x => P.coeff x * ((x:ℝ)/r))
    (fun x hx => by rw [coeff_eq_zero_of_natDegree_lt (hp.degree_le.trans_lt hx), zero_mul])]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  congr 1
  push_cast
  have h : (r:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  field_simp

theorem gridJointVariance_eq_scaledVariance {m r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw ((m+1)*r) P) :
    jointVariance (gridRows (m+1) r P) (gridTotal r) = scaledVariance r P := by
  unfold jointVariance scaledVariance
  rw [gridJointMean_eq_scaledMean hr hp, polynomialScore_range _ hp.degree_le]
  rw [← rowSum_eq_range (m := m) hr (fun x => P.coeff x * ((x:ℝ)/r - scaledMean r P)^2)
    (fun x hx => by rw [coeff_eq_zero_of_natDegree_lt (hp.degree_le.trans_lt hx), zero_mul])]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  congr 1
  unfold gridTotal
  push_cast
  have h : (r:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  field_simp

theorem gridVarianceLoss_eq_scaledVariance {m r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw ((m+1)*r) P) :
    gridVarianceLoss (m+1) r P = ((m+1:ℕ):ℝ)/4 - scaledVariance r P +
      massVariance (rowMass (gridRows (m+1) r P)) (rowMean (gridRows (m+1) r P) (gridTotal r)) := by
  have ht := jointVariance_total (gridRows (m+1) r P) (gridTotal r) (fun j k => hp.nonneg _)
  rw [gridJointVariance_eq_scaledVariance hr hp] at ht
  have hs := averageConditionalVariance_shift (gridRows (m+1) r P) (fun _ k => (k.val:ℝ)) (fun j => (j.val:ℝ)/r)
  change averageConditionalVariance (gridRows (m+1) r P) (gridTotal r) = _ at hs
  unfold gridVarianceLoss
  linarith
/-- A single bounded input splits its variance deficit into interior and bias. -/
theorem singleton_variance_deficit {r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw r P) :
    1/4 - scaledVariance r P = residueMoment r P + (scaledMean r P - 1/2)^2 := by
  rw [residueMoment_singleton hr hp]
  let μ := scaledMean r P
  let x : ℕ → ℝ := fun k => (k:ℝ)/r
  have h : scaledVariance r P + polynomialScore (fun k => interiorMoment (x k)) P = μ - μ^2 := by
    unfold scaledVariance
    change polynomialScore (fun k => (x k - μ)^2) P + _ = _
    rw [polynomialScore_support, polynomialScore_support, ← sum_add_distrib]
    have hh (k : ℕ) : P.coeff k * (x k - μ)^2 + P.coeff k * interiorMoment (x k) =
        P.coeff k * x k * (1-2*μ) + P.coeff k*μ^2 := by
      unfold interiorMoment; ring
    simp_rw [hh, sum_add_distrib, ← sum_mul, hp.sum_support, one_mul]
    change (∑ k ∈ P.support, P.coeff k * x k) * (1-2*μ) + μ^2 = μ - μ^2
    have hm : (∑ k ∈ P.support, P.coeff k * x k) = μ := by
      change _ = scaledMean r P
      rw [scaledMean, polynomialScore_support]
    rw [hm]
    ring
  change 1/4 - scaledVariance r P = polynomialScore (fun k => interiorMoment (x k)) P + (μ - 1/2)^2
  linarith [sq_nonneg (μ - 1/2)]

private theorem score_mul_additive {a b : ℕ} {P Q : ℝ[X]} (hp : IsLaw a P) (hq : IsLaw b Q)
    (f : ℕ → ℝ) (hf : ∀ i j, f (i+j) = f i + f j) :
    polynomialScore f (P*Q) = polynomialScore f P + polynomialScore f Q := by
  rw [polynomialScore_mul, polynomialScore_support, polynomialScore_support]
  simp_rw [hf, mul_add, sum_add_distrib]
  have h1 (i : ℕ) : ∑ j ∈ Q.support, P.coeff i * Q.coeff j * f i = P.coeff i*f i := by
    calc
      _ = (P.coeff i*f i) * ∑ j ∈ Q.support, Q.coeff j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [hq.sum_support, mul_one]
  have h2 (j : ℕ) : ∑ i ∈ P.support, P.coeff i * Q.coeff j * f j = Q.coeff j*f j := by
    calc
      _ = (∑ i ∈ P.support, P.coeff i) * (Q.coeff j*f j) := by
        rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [hp.sum_support, one_mul]
  simp_rw [h1]
  rw [sum_comm (s := P.support) (t := Q.support) (f := fun i j => P.coeff i*Q.coeff j*f j)]
  simp_rw [h2]

theorem scaledMean_mul {a b r : ℕ} {P Q : ℝ[X]} (hp : IsLaw a P) (hq : IsLaw b Q) :
    scaledMean r (P*Q) = scaledMean r P + scaledMean r Q := by
  apply score_mul_additive hp hq
  intro i j
  push_cast
  exact add_div _ _ _

theorem scaledVariance_mul {a b r : ℕ} {P Q : ℝ[X]} (hp : IsLaw a P) (hq : IsLaw b Q) :
    scaledVariance r (P*Q) = scaledVariance r P + scaledVariance r Q := by
  unfold scaledVariance
  rw [scaledMean_mul hp hq, polynomialScore_mul, polynomialScore_support, polynomialScore_support]
  have h1 (i : ℕ) : ∑ j ∈ Q.support, P.coeff i * Q.coeff j * ((i:ℝ)/r - scaledMean r P)^2 =
      P.coeff i*((i:ℝ)/r - scaledMean r P)^2 := by
    calc
      _ = (P.coeff i*((i:ℝ)/r - scaledMean r P)^2) * ∑ j ∈ Q.support, Q.coeff j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [hq.sum_support, mul_one]
  have h2 (j : ℕ) : ∑ i ∈ P.support, P.coeff i * Q.coeff j * ((j:ℝ)/r - scaledMean r Q)^2 =
      Q.coeff j*((j:ℝ)/r - scaledMean r Q)^2 := by
    calc
      _ = (∑ i ∈ P.support, P.coeff i) * (Q.coeff j*((j:ℝ)/r - scaledMean r Q)^2) := by
        rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [hp.sum_support, one_mul]
  have hc : (∑ i ∈ P.support, P.coeff i * ((i:ℝ)/r - scaledMean r P)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_support, one_mul]
    change scaledMean r P - scaledMean r P = 0
    ring
  have he (i j : ℕ) : (P.coeff i*Q.coeff j) * (((i+j:ℕ):ℝ)/r-(scaledMean r P+scaledMean r Q))^2 =
      P.coeff i*Q.coeff j*((i:ℝ)/r-scaledMean r P)^2 +
      P.coeff i*Q.coeff j*((j:ℝ)/r-scaledMean r Q)^2 +
      2*(P.coeff i*((i:ℝ)/r-scaledMean r P))*(Q.coeff j*((j:ℝ)/r-scaledMean r Q)) := by
    push_cast; rw [add_div]; ring
  simp_rw [he, sum_add_distrib, h1]
  rw [sum_comm (s := P.support) (t := Q.support) (f := fun i j => P.coeff i*Q.coeff j*((j:ℝ)/r-scaledMean r Q)^2)]
  simp_rw [h2]
  have hz : (∑ i ∈ P.support, ∑ j ∈ Q.support,
      2*(P.coeff i*((i:ℝ)/r-scaledMean r P))*(Q.coeff j*((j:ℝ)/r-scaledMean r Q))) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = (∑ i ∈ P.support, P.coeff i*((i:ℝ)/r-scaledMean r P)) *
          (2*(Q.coeff j*((j:ℝ)/r-scaledMean r Q))) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hc, zero_mul]
  rw [hz, add_zero]

theorem scaledVariance_prod {ι : Type*} (s : Finset ι) {r : ℕ} (P : ι → ℝ[X])
    (hp : ∀ i ∈ s, IsLaw r (P i)) :
    scaledVariance r (∏ i ∈ s, P i) = ∑ i ∈ s, scaledVariance r (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scaledVariance, scaledMean, polynomialScore_range _ (by simp : (1:ℝ[X]).natDegree ≤ 0)]
  | insert i s hi ih =>
    have hpi := hp i (mem_insert_self _ _)
    have hps : ∀ j ∈ s, IsLaw r (P j) := fun j hj => hp j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, scaledVariance_mul hpi (IsLaw.prod hps), ih hps]

theorem gridVarianceLoss_decomposition {m r : ℕ} (hr : 0 < r) (P : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (P i)) :
    gridVarianceLoss (m+1) r (∏ i, P i) =
      (∑ i, residueMoment r (P i)) + (∑ i, (scaledMean r (P i) - 1/2)^2) +
      massVariance (rowMass (gridRows (m+1) r (∏ i, P i)))
        (rowMean (gridRows (m+1) r (∏ i, P i)) (gridTotal r)) := by
  have hP : IsLaw ((m+1)*r) (∏ i, P i) := by
    simpa using (IsLaw.prod (s := univ) (fun i _ => hp i))
  rw [gridVarianceLoss_eq_scaledVariance hr hP, scaledVariance_prod univ P (fun i _ => hp i)]
  have hs : (∑ i : Fin (m+1), (1/4 - scaledVariance r (P i))) =
      (∑ i, residueMoment r (P i)) + ∑ i, (scaledMean r (P i)-1/2)^2 := by
    simp_rw [singleton_variance_deficit hr (hp _), sum_add_distrib]
  simp only [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

end BoundedSumEntropy
