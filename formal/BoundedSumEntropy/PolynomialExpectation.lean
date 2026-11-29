import BoundedSumEntropy.Probability

/-! # Expectations and independent addition in the finite polynomial model -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-- Expectation against a mass polynomial, extended linearly to signed coefficients. -/
def polynomialScore (f : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := p.sum fun k a => a * f k
  map_add' p q := sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a p := by
    change (a • p).sum _ = a • p.sum _
    rw [Polynomial.sum_smul_index p a (fun k b => b * f k) (fun k => zero_mul (f k)), Polynomial.smul_sum]
    simp only [smul_eq_mul, mul_assoc]

theorem polynomialScore_support (f : ℕ → ℝ) (p : ℝ[X]) :
    polynomialScore f p = ∑ k ∈ p.support, p.coeff k * f k := rfl

theorem polynomialScore_range (f : ℕ → ℝ) {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    polynomialScore f p = ∑ k ∈ range (n+1), p.coeff k * f k :=
  p.sum_over_range' (f := fun k b => b * f k) (fun k => zero_mul (f k)) _ (Nat.lt_succ_of_le h)

theorem polynomialScore_C_mul (f : ℕ → ℝ) (a : ℝ) (p : ℝ[X]) :
    polynomialScore f (C a * p) = a * polynomialScore f p := by
  rw [← Polynomial.smul_eq_C_mul]
  exact map_smul (polynomialScore f) a p

theorem polynomialScore_monomial (f : ℕ → ℝ) (k : ℕ) (a : ℝ) :
    polynomialScore f (monomial k a) = a * f k :=
  sum_monomial_index a (fun j b => b * f j) (zero_mul (f k))

theorem polynomialScore_mul (f : ℕ → ℝ) (p q : ℝ[X]) :
    polynomialScore f (p*q) = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a*q.coeff b) * f (a+b) := by
  rw [Polynomial.mul_eq_sum_sum]
  simp only [Polynomial.sum_def, map_sum, polynomialScore_monomial]

theorem IsLaw.sum_support {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p) :
    ∑ k ∈ p.support, p.coeff k = 1 := by
  rw [← hp.eval_one, eval_eq_sum, Polynomial.sum_def]
  simp

end BoundedSumEntropy
