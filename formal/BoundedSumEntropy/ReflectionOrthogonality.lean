import BoundedSumEntropy.ScaledCharacteristic

/-! # Finite-frequency orthogonality for the reflection argument -/

noncomputable section

open Finset Polynomial Complex AddChar
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

private theorem frequency_exp {r : ℕ} [NeZero r] (k : ZMod r) (s : ℕ) :
    Complex.exp (Complex.I * ((s : ℂ) / r) * ((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ)) =
      ZMod.stdAddChar (k * (s : ZMod r)) := by
  rw [mul_comm k, ← nsmul_eq_mul, map_nsmul_eq_pow,
    ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem frequency_pair_term {r : ℕ} [NeZero r] (k : ZMod r)
    (s t : ℕ) (z : ℂ) :
    Complex.exp (Complex.I * ((s : ℂ) / r) * (((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)) *
      Complex.exp (Complex.I * ((t : ℂ) / r) * (-(((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z))) =
    Complex.exp (Complex.I * z * ((s : ℂ) - t) / r) *
      ZMod.stdAddChar (k * ((s : ZMod r) - (t : ZMod r))) := by
  have hsplit (a : ℕ) :
      Complex.exp (Complex.I * ((a : ℂ) / r) * (((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)) =
      ZMod.stdAddChar (k * (a : ZMod r)) * Complex.exp (Complex.I * ((a : ℂ) / r) * z) := by
    rw [mul_add, Complex.exp_add, frequency_exp]
  rw [hsplit, show Complex.I * ((t : ℂ) / r) *
      (-(((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)) =
      -(Complex.I * ((t : ℂ) / r) * (((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)) by ring,
    Complex.exp_neg, hsplit, mul_inv, ← map_neg_eq_inv]
  rw [show k * ((s : ZMod r) - (t : ZMod r)) = k * (s : ZMod r) + -(k * (t : ZMod r)) by ring, map_add_eq_mul]
  rw [← Complex.exp_neg]
  rw [show Complex.I * z * ((s : ℂ) - t) / r =
    Complex.I * ((s : ℂ) / r) * z + -(Complex.I * ((t : ℂ) / r) * z) by ring,
    Complex.exp_add]
  ring

/-- The unnormalized identity of Lemma 3.1. It holds for every finite real polynomial. -/
theorem scaledChar_frequency_sum {r : ℕ} (hr : 0 < r) (p : ℝ[X]) (z : ℂ) :
    (∑ k ∈ range r,
      scaledChar r p (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + z) *
        scaledChar r p (-(((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + z))) =
    (r : ℂ) * ∑ s ∈ p.support, ∑ t ∈ p.support.filter (fun t : ℕ => (s : ZMod r) = (t : ZMod r)),
      (p.coeff s : ℂ) * (p.coeff t : ℂ) *
        Complex.exp (Complex.I * z * ((s : ℂ) - t) / r) := by
  let : NeZero r := ⟨hr.ne'⟩
  have hsum (f : ℕ → ℂ) : (∑ k ∈ range r, f k) = ∑ k : ZMod r, f k.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (ZMod.finEquiv r).toEquiv _ _ (fun k => by
      cases r with
      | zero => exact (hr.false.elim)
      | succ r => rfl)
  rw [hsum]
  simp_rw [scaledChar_support, sum_mul, mul_sum]
  have hterm (k : ZMod r) (s t : ℕ) :
      (p.coeff s : ℂ) * Complex.exp (Complex.I * ((s : ℂ) / r) *
        (((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)) *
      ((p.coeff t : ℂ) * Complex.exp (Complex.I * ((t : ℂ) / r) *
        (-(((2 * Real.pi * (k.val : ℝ) : ℝ) : ℂ) + z)))) =
      ((p.coeff s : ℂ) * (p.coeff t : ℂ) *
        Complex.exp (Complex.I * z * ((s : ℂ) - t) / r)) *
          ZMod.stdAddChar (k * ((s : ZMod r) - (t : ZMod r))) := by
    convert congrArg (fun w : ℂ => ((p.coeff s : ℂ) * (p.coeff t : ℂ)) * w)
      (frequency_pair_term k s t z) using 1 <;> ring
  simp_rw [hterm]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ), ← mul_sum, residue_char_sum, sub_eq_zero]
  simp_rw [mul_ite, mul_zero, sum_filter]
  simp only [mul_sum, mul_ite, mul_zero, mul_comm _ (r : ℂ)]

#print axioms scaledChar_frequency_sum

end BoundedSumEntropy
