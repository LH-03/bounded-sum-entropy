import BoundedSumEntropy.FiniteDivergence
import Mathlib.Analysis.Complex.Norm

/-! # Weighted Gram and Cauchy–Schwarz bounds for finite Fourier families -/

noncomputable section

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace BoundedSumEntropy

variable {ι κ : Type*} [Fintype ι]

def weightedInner (w : ι → ℝ) (f g : ι → ℂ) : ℂ := ∑ x, (w x:ℂ)*conj (f x)*g x

def weightedSquare (w : ι → ℝ) (f : ι → ℂ) : ℝ := ∑ x, w x*‖f x‖^2

theorem weightedSquare_nonneg (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (f : ι → ℂ) :
    0 ≤ weightedSquare w f := sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))

theorem weightedInner_cauchy (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (f g : ι → ℂ) :
    ‖weightedInner w f g‖^2 ≤ weightedSquare w f*weightedSquare w g := by
  let a (x : ι) := Real.sqrt (w x)*‖f x‖
  let b (x : ι) := Real.sqrt (w x)*‖g x‖
  have h (x : ι) : ‖(w x:ℂ)*conj (f x)*g x‖ = a x*b x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x), Complex.norm_conj]
    dsimp [a,b]
    rw [show Real.sqrt (w x)*‖f x‖*(Real.sqrt (w x)*‖g x‖) = (Real.sqrt (w x))^2*‖f x‖*‖g x‖ by ring,
      Real.sq_sqrt (hw x)]
  have ha (x : ι) : (a x)^2 = w x*‖f x‖^2 := by simp [a, mul_pow, Real.sq_sqrt (hw x)]
  have hb (x : ι) : (b x)^2 = w x*‖g x‖^2 := by simp [b, mul_pow, Real.sq_sqrt (hw x)]
  have hnorm : ‖weightedInner w f g‖ ≤ ∑ x, a x*b x := by
    unfold weightedInner
    exact (norm_sum_le _ _).trans_eq (by simp only [h])
  have H := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) a b
  simp only [ha,hb] at H
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans H

private theorem conj_mul_self_eq_normSq (z : ℂ) : conj z*z = ((‖z‖^2:ℝ):ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

theorem weightedSquare_eq_inner (w : ι → ℝ) (f : ι → ℂ) :
    ((weightedSquare w f:ℝ):ℂ) = weightedInner w f f := by
  simp only [weightedSquare, weightedInner, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc,
    conj_mul_self_eq_normSq]

private theorem weightedInner_sum_mul (w : ι → ℝ) (s : Finset κ) (f : κ → ι → ℂ)
    (a : κ → ℂ) (g : ι → ℂ) :
    weightedInner w (fun x => ∑ i ∈ s, a i*f i x) g = ∑ i ∈ s, conj (a i)*weightedInner w (f i) g := by
  unfold weightedInner
  simp only [map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

private theorem weightedInner_right_sum_mul (w : ι → ℝ) (s : Finset κ) (f : κ → ι → ℂ)
    (a : κ → ℂ) (g : ι → ℂ) :
    weightedInner w g (fun x => ∑ i ∈ s, a i*f i x) = ∑ i ∈ s, a i*weightedInner w g (f i) := by
  unfold weightedInner
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

/-- A finite family with diagonal Gram entries at most one and off-diagonal
entries at most `ε` has the stated weighted Bessel bound. -/
theorem finite_gram_bound [DecidableEq κ] (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (s : Finset κ)
    (f : κ → ι → ℂ) (u : ι → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hgram : ∀ i ∈ s, ∀ j ∈ s, ‖weightedInner w (f i) (f j)‖ ≤ if i=j then 1 else ε) :
    ∑ k ∈ s, ‖weightedInner w (f k) u‖^2 ≤ (1+(s.card:ℝ)*ε)*weightedSquare w u := by
  let b (k : κ) := weightedInner w (f k) u
  let N := ∑ k ∈ s, ‖b k‖^2
  let v (x : ι) := ∑ k ∈ s, b k*f k x
  have hN : 0 ≤ N := sum_nonneg (fun _ _ => sq_nonneg _)
  have hNi : (N:ℂ) = weightedInner w v u := by
    unfold v
    rw [weightedInner_sum_mul]
    change (N:ℂ) = ∑ i ∈ s, conj (b i)*b i
    unfold N
    simp only [Complex.ofReal_sum, conj_mul_self_eq_normSq]
  have hVo : weightedInner w v v = ∑ i ∈ s, ∑ j ∈ s,
      conj (b i)*b j*weightedInner w (f i) (f j) := by
    unfold v
    rw [weightedInner_sum_mul]
    simp_rw [weightedInner_right_sum_mul, mul_sum, mul_assoc]
  have hV : weightedSquare w v ≤ N+ε*(∑ k ∈ s, ‖b k‖)^2 := by
    have ha : weightedSquare w v = ‖weightedInner w v v‖ := by
      rw [← weightedSquare_eq_inner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weightedSquare_nonneg w hw v)]
    rw [ha, hVo]
    have hl (i j : κ) (hi : i ∈ s) (hj : j ∈ s) :
        ‖conj (b i)*b j*weightedInner w (f i) (f j)‖ ≤
          (if i=j then ‖b i‖^2 else 0)+ε*(‖b i‖*‖b j‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      by_cases he : i=j
      · subst j
        simp only [ite_true]
        have h := (hgram i hi i hj).trans_eq (ite_eq_left rfl)
        have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg (b i)) (norm_nonneg (b i)))
        rw [mul_one] at h'
        have ht : 0 ≤ ε*(‖b i‖*‖b i‖) := mul_nonneg hε (mul_nonneg (norm_nonneg (b i)) (norm_nonneg (b i)))
        exact h'.trans ((pow_two ‖b i‖).symm.le.trans (le_add_of_nonneg_right ht))
      · rw [ite_eq_right he, zero_add, mul_comm ε]
        exact mul_le_mul_of_nonneg_left ((hgram i hi j hj).trans_eq (ite_eq_right he)) (by positivity)
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖conj (b i)*b j*weightedInner w (f i) (f j)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i=j then ‖b i‖^2 else 0)+ε*(‖b i‖*‖b j‖)) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j hj => hl i j hi hj))
      _ = _ := by
        have hdiag (i : κ) (hi : i∈s) : ∑ j ∈ s, (if i=j then ‖b i‖^2 else 0) = ‖b i‖^2 := by
          rw [sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hn; exact (hn hi).elim
        simp only [sum_add_distrib]
        rw [sum_congr rfl hdiag]
        change N+_ = N+_
        congr 1
        simp_rw [← mul_sum]
        rw [pow_two, sum_mul_sum, mul_sum]
        rw [← mul_sum]
        apply congrArg (ε*·)
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun k => ‖b k‖) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
  change (∑ k ∈ s, ‖b k‖)^2 ≤ N*(s.card:ℝ) at hcs
  have hv : weightedSquare w v ≤ (1+(s.card:ℝ)*ε)*N := hV.trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left hcs hε) N).trans_eq (by ring))
  have hC := weightedInner_cauchy w hw v u
  rw [← hNi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN] at hC
  change N ≤ _
  have hu := weightedSquare_nonneg w hw u
  by_cases h : N=0
  · rw [h]
    positivity
  · have hb' : 0 < N := lt_of_le_of_ne hN (Ne.symm h)
    apply le_of_mul_le_mul_right _ hb'
    have ht := hC.trans (mul_le_mul_of_nonneg_right hv hu)
    convert ht using 1 <;> ring

end BoundedSumEntropy
