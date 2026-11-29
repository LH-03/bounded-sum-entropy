import BoundedSumEntropy.RoundingVariance

/-! # Exact even moments of fair sign sums -/

noncomputable section

namespace BoundedSumEntropy

theorem unit_sign_square (n : ℕ) : signMean (List.replicate n (1:ℝ)) (fun x => x^2) = n := by
  rw [signMean_square]
  simp

theorem unit_sign_fourth (n : ℕ) :
    signMean (List.replicate n (1:ℝ)) (fun x => x^4) = 3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => simp [signMean, signValues]
  | succ n ih =>
    rw [List.replicate_succ, signMean_cons, ← signMean_add, show (fun x : ℝ => (x+1)^4+(x-1)^4) =
      (fun x => (2*x^4+12*x^2)+2) by funext x; ring, signMean_add, signMean_add,
      signMean_mul_left, signMean_mul_left, signMean_const, ih, unit_sign_square]
    push_cast
    ring

theorem unit_sign_sixth (n : ℕ) :
    signMean (List.replicate n (1:ℝ)) (fun x => x^6) = 15*(n:ℝ)^3-30*(n:ℝ)^2+16*n := by
  induction n with
  | zero => simp [signMean, signValues]
  | succ n ih =>
    rw [List.replicate_succ, signMean_cons, ← signMean_add, show (fun x : ℝ => (x+1)^6+(x-1)^6) =
      (fun x => ((2*x^6+30*x^4)+30*x^2)+2) by funext x; ring, signMean_add, signMean_add,
      signMean_add, signMean_mul_left, signMean_mul_left, signMean_mul_left, signMean_const,
      ih, unit_sign_fourth, unit_sign_square]
    push_cast
    ring

end BoundedSumEntropy
