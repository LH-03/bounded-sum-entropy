import BoundedSumEntropy.PolynomialExpectation

/-! # Deficit and localization under independent addition modulo one -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def interiorMoment (x : ℝ) : ℝ := x*(1-x)

private def foldUnit (x y : ℝ) := if x+y < 1 then x+y else x+y-1

theorem interiorMoment_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ interiorMoment x :=
  mul_nonneg h0 (sub_nonneg.mpr h1)

private theorem interiorMoment_fold_deficit (x y : ℝ) :
    interiorMoment x + interiorMoment y - interiorMoment (foldUnit x y) =
      2 * min (x*y) ((1-x)*(1-y)) := by
  by_cases h : x+y<1
  · have hle : x*y ≤ (1-x)*(1-y) := by nlinarith
    simp only [foldUnit, h, ite_true, min_eq_left hle, interiorMoment]
    ring
  · have hle : (1-x)*(1-y) ≤ x*y := by nlinarith [le_of_not_gt h]
    simp only [foldUnit, h, ite_false, min_eq_right hle, interiorMoment]
    ring

private theorem interiorMoment_fold_lower {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * interiorMoment x * interiorMoment y ≤
      interiorMoment x + interiorMoment y - interiorMoment (foldUnit x y) := by
  rw [interiorMoment_fold_deficit, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hxy : x*y ≤ 1 := (mul_le_of_le_one_left hy0 hx1).trans hy1
  have hxy' : (1-x)*(1-y) ≤ 1 := (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  unfold interiorMoment
  rw [show x*(1-x)*(y*(1-y)) = (x*y)*((1-x)*(1-y)) by ring]
  apply le_min
  · exact mul_le_of_le_one_right (mul_nonneg hx0 hy0) hxy'
  · exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)) hxy

def scaledResidue (r k : ℕ) : ℝ := (k%r : ℕ)/(r:ℝ)

theorem scaledResidue_nonneg (r k : ℕ) : 0 ≤ scaledResidue r k := by unfold scaledResidue; positivity

theorem scaledResidue_le_one {r : ℕ} (hr : 0 < r) (k : ℕ) : scaledResidue r k ≤ 1 := by
  unfold scaledResidue
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.mod_lt k hr).le)

private theorem scaledResidue_add {r : ℕ} (hr : 0 < r) (a b : ℕ) :
    scaledResidue r (a+b) = foldUnit (scaledResidue r a) (scaledResidue r b) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ha := Nat.mod_lt a hr
  have hb := Nat.mod_lt b hr
  unfold scaledResidue foldUnit
  rw [Nat.add_mod]
  let k := a%r+b%r
  have hsum : ((a%r : ℕ):ℝ)/(r:ℝ) + ((b%r : ℕ):ℝ)/(r:ℝ) = (k:ℝ)/r := by
    simp [k, add_div]
  change ((k%r : ℕ):ℝ)/(r:ℝ) = _
  rw [hsum]
  by_cases hk : k < r
  · rw [Nat.mod_eq_of_lt hk, ite_eq_left ((div_lt_one hr').mpr (by exact_mod_cast hk))]
  · have hk' : r ≤ k := le_of_not_gt hk
    have hlt : k-r < r := by dsimp [k] at *; omega
    rw [Nat.mod_eq_sub_mod hk', Nat.mod_eq_of_lt hlt, Nat.cast_sub hk', sub_div,
      div_self hr'.ne', ite_eq_right (not_lt_of_ge ((one_le_div hr').mpr (by exact_mod_cast hk')))]

def residueMoment (r : ℕ) (p : ℝ[X]) : ℝ := polynomialScore (fun k => interiorMoment (scaledResidue r k)) p

theorem residueMoment_nonneg {r d : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw d p) :
    0 ≤ residueMoment r p := by
  rw [residueMoment, polynomialScore_support]
  exact sum_nonneg (fun k _ => mul_nonneg (hp.nonneg k)
    (interiorMoment_nonneg (scaledResidue_nonneg r k) (scaledResidue_le_one hr k)))

private theorem residueMoment_pair_identity {r a b : ℕ} {p q : ℝ[X]} (hp : IsLaw a p) (hq : IsLaw b q) :
    residueMoment r p + residueMoment r q - residueMoment r (p*q) =
      ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i*q.coeff j) *
        (interiorMoment (scaledResidue r i) + interiorMoment (scaledResidue r j) -
          interiorMoment (scaledResidue r (i+j))) := by
  let f (k : ℕ) := interiorMoment (scaledResidue r k)
  change polynomialScore f p + polynomialScore f q - polynomialScore f (p*q) = _
  rw [polynomialScore_mul, polynomialScore_support, polynomialScore_support]
  simp only [← show ∀ k, f k = interiorMoment (scaledResidue r k) from fun _ => rfl,
    mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have h1 (i : ℕ) : ∑ j ∈ q.support, p.coeff i * q.coeff j * f i = p.coeff i*f i := by
    calc
      _ = (p.coeff i*f i) * ∑ j ∈ q.support, q.coeff j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [hq.sum_support, mul_one]
  have h2 (j : ℕ) : ∑ i ∈ p.support, p.coeff i * q.coeff j * f j = q.coeff j*f j := by
    calc
      _ = (∑ i ∈ p.support, p.coeff i) * (q.coeff j*f j) := by
        rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [hp.sum_support, one_mul]
  simp_rw [h1]
  rw [sum_comm (s := p.support) (t := q.support) (f := fun i j => p.coeff i*q.coeff j*f j)]
  simp_rw [h2]

theorem residueMoment_pair_lower {r a b : ℕ} (hr : 0 < r) {p q : ℝ[X]} (hp : IsLaw a p) (hq : IsLaw b q) :
    2*residueMoment r p*residueMoment r q ≤ residueMoment r p + residueMoment r q - residueMoment r (p*q) := by
  rw [residueMoment_pair_identity hp hq]
  have he : 2*residueMoment r p*residueMoment r q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i*q.coeff j) *
        (2 * interiorMoment (scaledResidue r i) * interiorMoment (scaledResidue r j)) := by
    unfold residueMoment
    rw [polynomialScore_support, polynomialScore_support, mul_assoc, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [scaledResidue_add hr]
  exact mul_le_mul_of_nonneg_left
    (interiorMoment_fold_lower (scaledResidue_nonneg r i) (scaledResidue_le_one hr i)
      (scaledResidue_nonneg r j) (scaledResidue_le_one hr j)) (mul_nonneg (hp.nonneg i) (hq.nonneg j))

theorem residueMoment_prod_le {ι : Type*} {r : ℕ} (hr : 0 < r) (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, IsLaw r (p i)) : residueMoment r (∏ i ∈ s, p i) ≤ ∑ i ∈ s, residueMoment r (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMoment, scaledResidue, interiorMoment, polynomialScore_range _ (by simp : (1:ℝ[X]).natDegree ≤ 0)]
  | insert a s ha ih =>
    have hpa := hp a (mem_insert_self _ _)
    have hps : ∀ i ∈ s, IsLaw r (p i) := fun i hi => hp i (mem_insert_of_mem hi)
    have hprod := IsLaw.prod hps
    have hpair := residueMoment_pair_lower hr hpa hprod
    have hnonneg : 0 ≤ 2 * residueMoment r (p a) * residueMoment r (∏ i ∈ s, p i) :=
      mul_nonneg (mul_nonneg (by norm_num) (residueMoment_nonneg hr hpa)) (residueMoment_nonneg hr hprod)
    rw [prod_insert ha, sum_insert ha]
    linarith [ih hps]

/-- The endpoint masses at `0` and `r` both give the same value of the interior moment. -/
theorem residueMoment_singleton {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hp : IsLaw r p) :
    residueMoment r p = polynomialScore (fun k => interiorMoment ((k:ℝ)/(r:ℝ))) p := by
  rw [residueMoment, polynomialScore_range _ hp.degree_le, polynomialScore_range _ hp.degree_le]
  apply sum_congr rfl
  intro k hk
  have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · simp [scaledResidue, interiorMoment, div_self (by positivity : (k:ℝ) ≠ 0)]
  · simp [scaledResidue, Nat.mod_eq_of_lt hlt]

def residueLoss {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℝ[X]) : ℝ :=
  (∑ i, residueMoment r (p i)) - residueMoment r (∏ i, p i)

/-- Lemma 2.3's loss inequality for every partition of the independent inputs. -/
theorem residueLoss_partition {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r) (p : ι → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (s : Finset ι) :
    let W := residueLoss r p
    let x := ∑ i ∈ s, residueMoment r (p i)
    let y := ∑ i ∈ (univ \ s), residueMoment r (p i)
    0 ≤ W ∧ 2*max (x-W) 0*max (y-W) 0 ≤ W := by
  classical
  dsimp only
  let t := univ \ s
  let x := ∑ i ∈ s, residueMoment r (p i)
  let y := ∑ i ∈ t, residueMoment r (p i)
  let P := ∏ i ∈ s, p i
  let Q := ∏ i ∈ t, p i
  let W := residueLoss r p
  have hs : s ⊆ univ := subset_univ _
  have hsum : (∑ i, residueMoment r (p i)) = x+y := (sum_sdiff hs).symm.trans (add_comm _ _)
  have hprod : (∏ i, p i) = P*Q := (prod_sdiff hs).symm.trans (mul_comm _ _)
  have hW : W = (x-residueMoment r P)+(y-residueMoment r Q)+
      (residueMoment r P+residueMoment r Q-residueMoment r (P*Q)) := by
    change (∑ i, residueMoment r (p i)) - residueMoment r (∏ i, p i) = _
    rw [hsum, hprod]
    ring
  have hP := IsLaw.prod (s := s) (fun i _ => hp i)
  have hQ := IsLaw.prod (s := t) (fun i _ => hp i)
  have hPnonneg := residueMoment_nonneg hr hP
  have hQnonneg := residueMoment_nonneg hr hQ
  have hx := residueMoment_prod_le hr s p (fun i _ => hp i)
  have hy := residueMoment_prod_le hr t p (fun i _ => hp i)
  have hpair := residueMoment_pair_lower hr hP hQ
  have hnonneg : 0 ≤ 2*residueMoment r P*residueMoment r Q :=
    mul_nonneg (mul_nonneg (by norm_num) hPnonneg) hQnonneg
  change 0 ≤ W ∧ 2*max (x-W) 0*max (y-W) 0 ≤ W
  refine ⟨by linarith, ?_⟩
  have hl : max (x-W) 0 ≤ residueMoment r P := max_le (by linarith) hPnonneg
  have hh : max (y-W) 0 ≤ residueMoment r Q := max_le (by linarith) hQnonneg
  have hprod' : 2*max (x-W) 0*max (y-W) 0 ≤ 2*residueMoment r P*residueMoment r Q := by
    apply mul_le_mul _ hh (le_max_right _ _) (by positivity)
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  exact hprod'.trans (by linarith)

private theorem subset_with_intermediate_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h B : ℝ)
    (hh : 0 < h) (ha : ∀ i ∈ s, a i ≤ B) (ht : h ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, h ≤ ∑ i ∈ t, a i ∧ (∑ i ∈ t, a i) ≤ h+B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ht; linarith
  | insert i s hi ih =>
    by_cases hs : h ≤ ∑ j ∈ s, a j
    · obtain ⟨t,ht',hl,hu⟩ := ih (fun j hj => ha _ (mem_insert_of_mem hj)) hs
      exact ⟨t, ht'.trans (subset_insert _ _), hl, hu⟩
    · refine ⟨insert i s, Subset.rfl, ht, ?_⟩
      rw [sum_insert hi]
      linarith [ha i (mem_insert_self _ _)]

/-- The quantitative localization in Lemma 2.3, with explicit absolute constants. -/
theorem residueLoss_localizes {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r) (p : ι → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hA : (1/10:ℝ) ≤ ∑ i, residueMoment r (p i))
    (hW : residueLoss r p ≤ (1/10000:ℝ)) :
    ∃ i, (∑ j ∈ univ.erase i, residueMoment r (p j)) ≤ 14 * residueLoss r p := by
  classical
  let a (i : ι) := residueMoment r (p i)
  let A := ∑ i, a i
  let W := residueLoss r p
  have hA' : (1/10:ℝ) ≤ A := hA
  have hW' : W ≤ (1/10000:ℝ) := hW
  have hW0 : 0 ≤ W := (residueLoss_partition hr p hp ∅).1
  have hpart (s : Finset ι) : 2*max ((∑ i ∈ s, a i)-W) 0*
      max ((∑ i ∈ (univ \ s), a i)-W) 0 ≤ W := (residueLoss_partition hr p hp s).2
  have hi : ∃ i, A/2 < a i := by
    by_contra! h
    obtain ⟨s,_,hl,hu⟩ := subset_with_intermediate_sum (univ : Finset ι) a (A/4) (A/2)
      (by linarith) (fun i _ => h i) (by change A/4 ≤ A; linarith)
    let x := ∑ i ∈ s, a i
    let y := ∑ i ∈ (univ \ s), a i
    change A/4 ≤ x at hl
    change x ≤ A/4 + A/2 at hu
    have hs : x+y = A := (add_comm _ _).trans (sum_sdiff (subset_univ s))
    have hl' : (1/50:ℝ) ≤ max (x-W) 0 := (show (1/50:ℝ) ≤ x-W by linarith).trans (le_max_left _ _)
    have hu' : (1/50:ℝ) ≤ max (y-W) 0 := (show (1/50:ℝ) ≤ y-W by linarith).trans (le_max_left _ _)
    have hp' := hpart s
    change 2*max (x-W) 0*max (y-W) 0 ≤ W at hp'
    have ht : 2*(1/50:ℝ)*(1/50:ℝ) ≤ 2*max (x-W) 0*max (y-W) 0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl' (by norm_num)) hu' (by norm_num) (by positivity)
    linarith
  obtain ⟨i,hi⟩ := hi
  refine ⟨i, ?_⟩
  let y := ∑ j ∈ univ.erase i, a j
  change y ≤ 14*W
  have hh : (univ : Finset ι) \ {i} = univ.erase i := by ext j; simp [and_comm]
  have hp' := hpart {i}
  rw [sum_singleton, hh] at hp'
  change 2*max (a i-W) 0*max (y-W) 0 ≤ W at hp'
  have hl : (1/25:ℝ) ≤ max (a i-W) 0 := (show (1/25:ℝ) ≤ a i-W by linarith).trans (le_max_left _ _)
  have hle : 2*(1/25:ℝ)*max (y-W) 0 ≤ W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (le_max_right _ _)).trans hp'
  have hle' := le_max_left (y-W) 0
  linarith

end BoundedSumEntropy
