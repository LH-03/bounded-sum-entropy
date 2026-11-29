import BoundedSumEntropy.Entropy
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The candidate output as a convolution of actual input polynomials -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def binMass (m k : ℕ) : ℝ := (m.choose k : ℝ) / 2 ^ m

def binEntropy (m : ℕ) : ℝ := entropy (fun k : Fin (m+1) => binMass m k)

def endpointPoly (r : ℕ) : ℝ[X] := C (1/2 : ℝ) * (1 + X ^ r)

theorem binMass_sum (m : ℕ) : ∑ k : Fin (m+1), binMass m k = 1 := by
  unfold binMass
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun k => (m.choose k : ℝ)) (m+1)]
  have hc : (∑ k ∈ range (m+1), (m.choose k : ℝ)) = (2 : ℝ)^m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [hc, div_self (by positivity)]

theorem coeff_bin_poly (m k : ℕ) :
    ((C (1/2 : ℝ) * (1+X)) ^ m).coeff k = binMass m k := by
  rw [mul_pow, ← Polynomial.C_pow, coeff_C_mul, coeff_one_add_X_pow]
  simp [binMass, div_eq_mul_inv, mul_comm]

theorem endpoint_power_expand (r m : ℕ) :
    endpointPoly r ^ m = expand ℝ r ((C (1/2 : ℝ) * (1+X))^m) := by
  simp [endpointPoly, map_pow, map_mul, map_add]

theorem coeff_shifted_row {r : ℕ} (hr : 0 < r) (p : ℝ[X]) (k i j : ℕ)
    (hi : i < r) (hj : j < r) :
    ((expand ℝ r p) * X^i).coeff (k*r+j) = if i=j then p.coeff k else 0 := by
  by_cases h : i=j
  · subst j
    rw [coeff_mul_X_pow, coeff_expand_mul hr, ite_eq_left rfl]
  · rw [ite_eq_right h, coeff_mul_X_pow']
    split_ifs with hs
    · rw [coeff_expand hr, ite_eq_right]
      intro hd
      have hm : (k*r+j-i)%r = 0 := Nat.mod_eq_zero_of_dvd hd
      have he : ((k*r+j-i)+i)%r = (k*r+j)%r :=
        congrArg (· % r) (Nat.sub_add_cancel hs)
      rw [Nat.add_mod, hm, zero_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj] at he
      exact h he
    · rfl

/-- The distinguished law splits residue zero equally between 0 and r.
Every nonzero residue is represented by its unique interior symbol. -/
def freePoly {r : ℕ} [NeZero r] (w : Fin r → ℝ) : ℝ[X] :=
  ∑ j, if j = 0 then C (w j) * endpointPoly r else C (w j) * X^j.val

def rowDegree (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) := if j=0 then m+1 else m

theorem coeff_candidate {r : ℕ} [NeZero r] (m : ℕ) (w : Fin r → ℝ)
    (k : ℕ) (j : Fin r) :
    ((endpointPoly r)^m * freePoly w).coeff (k*r+j.val) =
      w j * binMass (rowDegree m j) k := by
  classical
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [freePoly, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have term (i : Fin r) :
      ((endpointPoly r)^m * (if i=0 then C (w i) * endpointPoly r
       else C (w i) * X^i.val)).coeff (k*r+j.val) =
       if i=j then w i * binMass (rowDegree m i) k else 0 := by
    by_cases hi : i=0
    · subst i
      rw [ite_eq_left rfl, show (endpointPoly r)^m * (C (w 0) * endpointPoly r) =
        C (w 0) * (endpointPoly r)^(m+1) by rw [pow_succ]; ring,
        coeff_C_mul, endpoint_power_expand, coeff_expand hr]
      by_cases hj : j=0
      · subst j
        have hc : ((C (2 : ℝ)⁻¹ * (1+X))^(m+1)).coeff k = binMass (m+1) k := by
          simpa only [one_div] using coeff_bin_poly (m+1) k
        simp [rowDegree, hc, hr.ne']
      · have hpos : (0 : ℕ) < j.val := by
          have : j.val ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
          omega
        have hnd : ¬r ∣ (k*r+j.val) := by
          intro hd
          have := Nat.mod_eq_zero_of_dvd hd
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt] at this
          omega
        simp [hnd, Ne.symm hj]
    · rw [ite_eq_right hi, show (endpointPoly r)^m * (C (w i) * X^i.val) =
            C (w i) * ((endpointPoly r)^m * X^i.val) by ring, coeff_C_mul,
          endpoint_power_expand, coeff_shifted_row hr _ k _ _ i.isLt j.isLt, coeff_bin_poly]
      by_cases he : i=j
      · subst j; simp [rowDegree, hi]
      · have hv : i.val ≠ j.val := fun e => he (Fin.ext e)
        simp [hv, he]
  simp_rw [term]
  simp

theorem endpoint_eval_one (r : ℕ) : (endpointPoly r).eval 1 = 1 := by
  simp [endpointPoly]
  norm_num

theorem free_eval_one {r : ℕ} [NeZero r] (w : Fin r → ℝ) (hw : ∑ i, w i = 1) :
    (freePoly w).eval 1 = 1 := by
  classical
  rw [freePoly, Polynomial.eval_finsetSum]
  convert hw using 1
  apply sum_congr rfl
  intro j _
  split <;> simp [endpoint_eval_one]

/-- Entropy of the integer output, grouped by its residue. The outermost row may
contain trailing zeros; each integer is represented at most once. -/
def gridEntropy (n r : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ j : Fin r, entropy (fun k : Fin (n+1) => P.coeff (k.val*r+j.val))

theorem entropy_scale {ι : Type*} [Fintype ι] (p : ι → ℝ) (hw : ∑ i, p i = 1) (a : ℝ) :
    entropy (fun i => a * p i) = a * entropy p + Real.negMulLog a := by
  simp only [entropy, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, hw, one_mul, mul_sum]
  ring

private theorem paddedMass (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) :
    (∑ k : Fin (m+2), binMass (rowDegree m j) k) = 1 := by
  by_cases hj : j=0
  · simpa [rowDegree, hj] using binMass_sum (m+1)
  · simp only [rowDegree, ite_eq_right hj]
    rw [Fin.sum_univ_castSucc, ← binMass_sum m]
    simp [binMass]

private theorem paddedEntropy (m : ℕ) {r : ℕ} [NeZero r] (j : Fin r) :
    entropy (fun k : Fin (m+2) => binMass (rowDegree m j) k) = binEntropy (rowDegree m j) := by
  by_cases hj : j=0
  · simp only [rowDegree, ite_eq_left hj]
    rfl
  · rw [show rowDegree m j = m by simp [rowDegree, hj]]
    unfold binEntropy entropy
    rw [Fin.sum_univ_castSucc]
    simp [binMass]

theorem candidate_row_entropy {r : ℕ} [NeZero r] (m : ℕ) (w : Fin r → ℝ) :
    gridEntropy (m+1) r ((endpointPoly r)^m * freePoly w) =
      entropy w + ∑ j, w j * binEntropy (rowDegree m j) := by
  unfold gridEntropy
  simp_rw [coeff_candidate, entropy_scale _ (paddedMass _ _), paddedEntropy,
    sum_add_distrib, entropy]
  ring

theorem candidate_attains {r : ℕ} [NeZero r] (m : ℕ) :
    let h : Fin r → ℝ := fun j => binEntropy (rowDegree m j)
    gridEntropy (m+1) r ((endpointPoly r)^m * freePoly (gibbs h)) = Real.log (partition h) := by
  dsimp only
  rw [candidate_row_entropy]
  exact (entropy_score_eq_iff _ _ (fun j => (gibbs_pos _ j).le) (sum_gibbs _)).mpr rfl

end BoundedSumEntropy
