import BoundedSumEntropy.EntropyBudget

/-! # Total variation and relative entropy on a finite alphabet -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

variable {ι : Type*} [Fintype ι]

def totalVariation (p q : ι → ℝ) : ℝ := (1/2:ℝ)*∑ i, |p i-q i|

def relativeEntropy (p q : ι → ℝ) : ℝ := ∑ i, p i*(Real.log (p i)-Real.log (q i))

theorem totalVariation_nonneg (p q : ι → ℝ) : 0 ≤ totalVariation p q :=
  mul_nonneg (by norm_num) (sum_nonneg (fun i _ => abs_nonneg _))

private theorem kl_term_sqrt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    2*(p-Real.sqrt p*Real.sqrt q) ≤ p*(Real.log p-Real.log q) := by
  by_cases he : p=0
  · simp [he]
  have hp' : 0 < p := hp.lt_of_ne (Ne.symm he)
  let u := Real.sqrt q/Real.sqrt p
  have hu : 0 < u := div_pos (Real.sqrt_pos_of_pos hq) (Real.sqrt_pos_of_pos hp')
  have hlog : 2*Real.log u = Real.log q-Real.log p := by
    rw [show u=Real.sqrt q/Real.sqrt p from rfl,
      Real.log_div (by positivity) (by positivity), Real.log_sqrt hq.le, Real.log_sqrt hp]
    ring
  have hmul : p*u = Real.sqrt p*Real.sqrt q := by
    change p*(Real.sqrt q/Real.sqrt p) = _
    have hs : Real.sqrt p ≠ 0 := by positivity
    field_simp
    exact (Real.sq_sqrt hp).symm
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hp
  have h' : 2*(p*Real.log u) ≤ 2*(p*(u-1)) := mul_le_mul_of_nonneg_left h (by norm_num)
  rw [mul_sub, hmul, mul_one, mul_left_comm 2 p, hlog] at h'
  linarith

/-- A quadratic total-variation bound with a universal constant. -/
theorem totalVariation_sq_le_relativeEntropy (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    (totalVariation p q)^2 ≤ relativeEntropy p q := by
  let A (i : ι) := Real.sqrt (p i)
  let B (i : ι) := Real.sqrt (q i)
  have hA (i : ι) : (A i)^2 = p i := Real.sq_sqrt (hp i)
  have hB (i : ι) : (B i)^2 = q i := Real.sq_sqrt (hq i).le
  have hsum : (∑ i, (A i-B i)^2) ≤ relativeEntropy p q := by
    have h := sum_le_sum (s := univ) (fun i _ => kl_term_sqrt (hp i) (hq i))
    change (∑ i, 2*(p i-A i*B i)) ≤ relativeEntropy p q at h
    have he (i : ι) : (A i-B i)^2 = p i+q i-2*(A i*B i) := by
      rw [← hA, ← hB]
      ring
    simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hpsum, hqsum]
    rw [← mul_sum, sum_sub_distrib, hpsum] at h
    linarith
  have hplus : (∑ i, (A i+B i)^2) ≤ 4 := by
    calc
      _ ≤ ∑ i, 2*(p i+q i) := by
        apply sum_le_sum
        intro i _
        rw [← hA, ← hB]
        nlinarith [sq_nonneg (A i-B i)]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hpsum, hqsum]; norm_num
  have hfactor (i : ι) : |p i-q i| = |A i-B i| * (A i+B i) := by
    rw [← hA, ← hB, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_comm _ _
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => |A i-B i|) (fun i => A i+B i)
  have hsquare (i : ι) : |A i-B i|^2 = (A i-B i)^2 := by
    rw [← abs_pow, abs_of_nonneg (sq_nonneg (A i-B i))]
  simp only [hsquare] at hcs
  have hsqNonneg : 0 ≤ ∑ i, (A i-B i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_left hplus hsqNonneg)
  unfold totalVariation
  simp only [hfactor, mul_pow]
  nlinarith [hsum]

def uniformMass (r : ℕ) (_ : Fin r) : ℝ := 1/(r:ℝ)

theorem uniformMass_sum (r : ℕ) [NeZero r] : ∑ i, uniformMass r i = 1 := by
  have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp [uniformMass, nsmul_eq_mul, hr]

theorem residue_totalVariation_sq_le (r : ℕ) [NeZero r] (w : Fin r → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (totalVariation w (uniformMass r))^2 ≤ residueEntropyDeficit r w := by
  rw [residueEntropyDeficit_eq_kl r w hs]
  exact totalVariation_sq_le_relativeEntropy w (uniformMass r) hw
    (fun _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r)))) hs (uniformMass_sum r)

theorem expectation_totalVariation (p q f : ι → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) :
    |massMean p f-massMean q f| ≤ 2*M*totalVariation p q := by
  unfold massMean totalVariation
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ i, |(p i-q i)*f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |p i-q i| * M := sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

end BoundedSumEntropy
