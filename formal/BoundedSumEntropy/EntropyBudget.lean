import BoundedSumEntropy.RowStatistics
import BoundedSumEntropy.PolynomialExpectation

/-! # Entropy, residue entropy deficit, and the conditional variance budget -/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace BoundedSumEntropy

def gridRows (n r : ℕ) (P : ℝ[X]) (j : Fin r) (k : Fin (n+1)) : ℝ := P.coeff (k.val*r+j.val)

theorem gridRows_sum {m r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw ((m+1)*r) P) :
    ∑ j, rowMass (gridRows (m+1) r P) j = 1 := by
  unfold rowMass gridRows
  rw [rowSum_eq_range (m := m) hr P.coeff (fun k hk => coeff_eq_zero_of_natDegree_lt (hp.degree_le.trans_lt hk)), hp.sum_coeff]

def residueEntropyDeficit (r : ℕ) (w : Fin r → ℝ) : ℝ := Real.log (r:ℝ) - entropy w

theorem residueEntropyDeficit_eq_kl (r : ℕ) [NeZero r] (w : Fin r → ℝ) (hw : ∑ j, w j = 1) :
    residueEntropyDeficit r w = ∑ j, w j * (Real.log (w j) - Real.log (1/(r:ℝ))) := by
  rw [residueEntropyDeficit, entropy, Real.log_div (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne r)), Real.log_one, zero_sub]
  simp only [Real.negMulLog_def, mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul, neg_mul, sum_neg_distrib]
  ring

theorem residueEntropyDeficit_nonneg (r : ℕ) [NeZero r] (w : Fin r → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) : 0 ≤ residueEntropyDeficit r w := by
  have h := entropy_score_le w (fun _ => 0) hw ht
  simp [partition, nsmul_eq_mul] at h
  exact sub_nonneg.mpr h

def gaussianEntropy (n : ℕ) : ℝ := (1/2:ℝ)*Real.log (Real.pi*Real.exp 1*(n:ℝ)/2)

theorem gaussianEntropy_split (n : ℕ) (hn : 1 ≤ n) :
    gaussianEntropy n = (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2)+1/2 := by
  unfold gaussianEntropy
  rw [show Real.pi*Real.exp 1*(n:ℝ)/2 = (Real.pi*(n:ℝ)/2)*Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

def gridVarianceLoss (n r : ℕ) (P : ℝ[X]) : ℝ :=
  (n:ℝ)/4-averageConditionalVariance (gridRows n r P) (fun _ k => k.val)

/-- Equation (8) for finite integer sums. The `8/n²` uniform remainder is
sufficient for the `C/n` term in the normalized entropy budget. -/
theorem gridEntropy_gaussian_budget {m r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : IsLaw ((m+1)*r) P) :
    gridEntropy (m+1) r P ≤ Real.log (r:ℝ) - residueEntropyDeficit r (rowMass (gridRows (m+1) r P)) +
      gaussianEntropy (m+1) - 2/((m+1:ℕ):ℝ)*gridVarianceLoss (m+1) r P + 8/((m+1:ℕ):ℝ)^2 := by
  have h := entropy_rows_gaussian_bound (m+1) (m+1) (by omega) (gridRows (m+1) r P)
    (fun j k => hp.nonneg _) (gridRows_sum hr hp)
  change gridEntropy (m+1) r P ≤ _ at h
  rw [residueEntropyDeficit, gaussianEntropy_split _ (by omega), gridVarianceLoss]
  have hhalf : (2:ℝ)/((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)/4) = 1/2 := by field_simp; norm_num
  rw [mul_sub, hhalf]
  linarith

end BoundedSumEntropy
