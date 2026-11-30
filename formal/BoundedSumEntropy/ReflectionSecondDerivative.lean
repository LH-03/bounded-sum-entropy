import BoundedSumEntropy.ReflectionDisk
import BoundedSumEntropy.ReflectionOrthogonality
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option linter.unusedSimpArgs false
noncomputable section
open Finset Polynomial Complex
open scoped BigOperators Topology
namespace BoundedSumEntropy

/-- A single normalized exponential term in the reflection sum. -/
def reflectionKernel (N : ℕ) (a z : ℂ) : ℂ :=
  Complex.exp (a * z) / Complex.cos (z / 2) ^ N

private def cosinePowerDeriv (N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ) * Complex.cos (z / 2) ^ (N - 1) * (-Complex.sin (z / 2) / 2)

private theorem cosinePower_hasDerivAt (N : ℕ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.cos (z / 2) ^ N) (cosinePowerDeriv N z) z := by
  convert (((hasDerivAt_id z).div_const 2).ccos.pow N) using 1
  · funext x
    simp [Pi.pow_apply]
  · simp [cosinePowerDeriv]
    ring

private theorem cosinePowerDeriv_hasDerivAt_zero (N : ℕ) :
    HasDerivAt (cosinePowerDeriv N) (-(N : ℂ) / 4) 0 := by
  have hc := ((hasDerivAt_id (0 : ℂ)).div_const 2).ccos
  have hs := (((hasDerivAt_id (0 : ℂ)).div_const 2).csin.neg.div_const 2)
  convert ((hc.pow (N - 1)).const_mul (N : ℂ)).mul hs using 1
  · funext x
    simp [cosinePowerDeriv, Pi.mul_apply, Pi.pow_apply]
  · simp
    ring

private def reflectionKernelDeriv (N : ℕ) (a z : ℂ) : ℂ :=
  ((a * Complex.exp (a * z)) * Complex.cos (z / 2) ^ N -
    Complex.exp (a * z) * cosinePowerDeriv N z) / (Complex.cos (z / 2) ^ N) ^ 2

private theorem reflectionKernel_hasDerivAt (N : ℕ) (a z : ℂ)
    (hz : Complex.cos (z / 2) ≠ 0) :
    HasDerivAt (reflectionKernel N a) (reflectionKernelDeriv N a z) z := by
  convert (((hasDerivAt_id z).const_mul a).cexp.div (cosinePower_hasDerivAt N z)
    (pow_ne_zero N hz)) using 1
  · funext x
    simp [reflectionKernel, Pi.div_apply]
  · simp [reflectionKernelDeriv, mul_comm]

/-- The second derivative includes the contribution of the cosine normalization. -/
theorem iteratedDeriv_two_reflectionKernel (N : ℕ) (a : ℂ) :
    iteratedDeriv 2 (reflectionKernel N a) 0 = a ^ 2 + (N : ℂ) / 4 := by
  have he := ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have hc := cosinePower_hasDerivAt N 0
  have hd := cosinePowerDeriv_hasDerivAt_zero N
  have hsecond : HasDerivAt (reflectionKernelDeriv N a) (a ^ 2 + (N : ℂ) / 4) 0 := by
    convert (((he.const_mul a).mul hc).sub (he.mul hd)).div (hc.pow 2) (by simp) using 1
    · funext x
      simp [reflectionKernelDeriv, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp [cosinePowerDeriv]
      ring
  have hne : ∀ᶠ z : ℂ in 𝓝 0, Complex.cos (z / 2) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => Complex.cos (z / 2)) 0 by fun_prop).eventually_ne (by simp)
  have heq : deriv (reflectionKernel N a) =ᶠ[𝓝 0] reflectionKernelDeriv N a :=
    hne.mono fun z hz => (reflectionKernel_hasDerivAt N a z hz).deriv
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    (hsecond.congr_of_eventuallyEq heq).deriv

/-- Orthogonality leaves exactly the pairs whose exponents agree modulo `r`. -/
theorem reflectionFrequencySum_eq_double_sum {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) (p : ι → ℝ[X]) (z : ℂ) :
    reflectionFrequencySum r p z = (r : ℂ) *
      ∑ s ∈ (∏ i, p i).support,
        ∑ t ∈ (∏ i, p i).support.filter (fun t : ℕ => (s : ZMod r) = (t : ZMod r)),
          (((∏ i, p i).coeff s : ℂ) * ((∏ i, p i).coeff t : ℂ)) *
            reflectionKernel (2 * Fintype.card ι) (Complex.I * ((s : ℂ) - t) / r) z := by
  classical
  unfold reflectionFrequencySum characteristicPair
  rw [← sum_div, scaledChar_frequency_sum hr]
  simp_rw [mul_div_assoc, sum_div]
  apply congrArg ((r : ℂ) * ·)
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  unfold reflectionKernel
  rw [show Complex.I * z * (((s : ℂ) - t) / r) = Complex.I * (((s : ℂ) - t) / r) * z by ring]
  ring

private theorem reflectionKernel_contDiffAt (N : ℕ) (a : ℂ) :
    ContDiffAt ℂ 2 (reflectionKernel N a) 0 := by
  unfold reflectionKernel
  fun_prop (disch := simp)

/-- The quadratic Taylor coefficient is an explicit finite sum over congruent exponents.
The subtraction in the frequency difference takes place in `ℝ`. -/
theorem reflectionFrequencySum_second_coefficient {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) (p : ι → ℝ[X]) :
    (iteratedDeriv 2 (reflectionFrequencySum r p) 0 / 2).re =
      (r : ℝ) * ∑ s ∈ (∏ i, p i).support,
        ∑ t ∈ (∏ i, p i).support.filter (fun t : ℕ => (s : ZMod r) = (t : ZMod r)),
          (∏ i, p i).coeff s * (∏ i, p i).coeff t *
            ((Fintype.card ι : ℝ) / 4 - (((s : ℝ) - t) / r) ^ 2 / 2) := by
  classical
  let P : ℝ[X] := ∏ i, p i
  let N := 2 * Fintype.card ι
  let a (s t : ℕ) : ℂ := Complex.I * ((s : ℂ) - t) / r
  let c (s t : ℕ) : ℂ := (P.coeff s : ℂ) * (P.coeff t : ℂ)
  have hcd (s t : ℕ) : ContDiffAt ℂ 2 (fun z => c s t * reflectionKernel N (a s t) z) 0 :=
    contDiffAt_const.mul (reflectionKernel_contDiffAt N (a s t))
  have hfun : reflectionFrequencySum r p = fun z => (r : ℂ) *
      ∑ s ∈ P.support, ∑ t ∈ P.support.filter (fun t : ℕ => (s : ZMod r) = (t : ZMod r)),
        c s t * reflectionKernel N (a s t) z :=
    funext (reflectionFrequencySum_eq_double_sum hr p)
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum (fun s _ => ContDiffAt.sum (fun t _ => hcd s t))]
  simp_rw [iteratedDeriv_fun_sum (fun t _ => hcd _ t), iteratedDeriv_const_mul_field,
    iteratedDeriv_two_reflectionKernel]
  rw [mul_div_assoc, sum_div]
  simp_rw [sum_div]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  have ha2 : (a s t) ^ 2 = (-( (((s : ℝ) - t) / r) ^ 2 ) : ℝ) := by
    dsimp [a]
    push_cast
    rw [div_pow, mul_pow, Complex.I_sq]
    ring
  rw [ha2]
  have hterm : c s t * ((-( (((s : ℝ) - t) / r) ^ 2 ) : ℝ) + (N : ℂ) / 4) / 2 =
      ((P.coeff s * P.coeff t * ((Fintype.card ι : ℝ) / 4 - (((s : ℝ) - t) / r) ^ 2 / 2) : ℝ) : ℂ) := by
    dsimp [c, N]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

end BoundedSumEntropy
