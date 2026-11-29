import BoundedSumEntropy.Candidate
import BoundedSumEntropy.StirlingRemainder
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A uniform expansion of the fair binomial score -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

def standardizedBinPoint (n k : ℕ) : ℝ := (2*(k:ℝ)-(n:ℝ))/(n:ℝ)

def fairBinomialScoreApprox (n k : ℕ) : ℝ :=
  let t := standardizedBinPoint n k
  (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) + (n:ℝ)/2*t^2 + (n:ℝ)/12*t^4 - t^2/2 + 1/(4*(n:ℝ))

def fairBinomialScoreError (n k : ℕ) : ℝ :=
  let t := standardizedBinPoint n k
  (n:ℝ)*t^6 + t^4 + t^2/(n:ℝ) + 1/(n:ℝ)^2

private def logPoly5 (t : ℝ) : ℝ := t-t^2/2+t^3/3-t^4/4+t^5/5

private theorem log_taylor5 {t : ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (1+t)-logPoly5 t| ≤ 2*t^6 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith [ht]) 5
  have hpoly : (∑ i ∈ range 5, (-t)^(i+1)/((i:ℝ)+1)) = -logPoly5 t := by
    norm_num [sum_range_succ, logPoly5]
    ring
  rw [hpoly, sub_neg_eq_add, abs_neg, neg_add_eq_sub] at h
  refine h.trans ?_
  have ht' : 0 < 1-|t| := by linarith
  have hf : |t|^6 = t^6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hf, div_le_iff₀ ht']
  nlinarith [mul_nonneg (show 0 ≤ t^6 by positivity) (show 0 ≤ 1/2-|t| by linarith)]

private theorem log_pair_taylor {N t : ℝ} (hN : 1 ≤ N) (ht : |t| ≤ 1/2) :
    let F := (N/2*(1+t)+1/2)*Real.log (1+t) + (N/2*(1-t)+1/2)*Real.log (1-t)
    |F-(N/2*t^2+N/12*t^4-t^2/2)| ≤ 9*N*t^6+t^4 := by
  dsimp only
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  let cp := N/2*(1+t)+1/2
  let cm := N/2*(1-t)+1/2
  let ep := Real.log (1+t)-logPoly5 t
  let em := Real.log (1-t)-logPoly5 (-t)
  have hcp0 : 0 ≤ cp := add_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hcm0 : 0 ≤ cm := add_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hcp : cp ≤ 2*N := by
    have h := mul_le_mul_of_nonneg_left (show 1+t ≤ 2 by linarith) (show 0 ≤ N/2 by linarith)
    dsimp [cp]
    linarith
  have hcm : cm ≤ 2*N := by
    have h := mul_le_mul_of_nonneg_left (show 1-t ≤ 2 by linarith) (show 0 ≤ N/2 by linarith)
    dsimp [cm]
    linarith
  have hep : |ep| ≤ 2*t^6 := log_taylor5 ht
  have hem : |em| ≤ 2*t^6 := by
    have h := log_taylor5 (t := -t) (by simpa using ht)
    rw [show (-t)^6=t^6 by ring] at h
    simpa [em, sub_eq_add_neg] using h
  have h₁ : |cp*ep| ≤ 4*N*t^6 := by
    rw [abs_mul, abs_of_nonneg hcp0]
    exact (mul_le_mul hcp hep (abs_nonneg _) (by linarith)).trans (by ring_nf; exact le_rfl)
  have h₂ : |cm*em| ≤ 4*N*t^6 := by
    rw [abs_mul, abs_of_nonneg hcm0]
    exact (mul_le_mul hcm hem (abs_nonneg _) (by linarith)).trans (by ring_nf; exact le_rfl)
  have h₃ : |N/5*t^6| ≤ N*t^6 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₄ : |t^4/4| ≤ t^4 := by rw [abs_of_nonneg (by positivity)]; linarith [show 0 ≤ t^4 by positivity]
  have he : cp*Real.log (1+t)+cm*Real.log (1-t)-(N/2*t^2+N/12*t^4-t^2/2) =
      (cp*ep+cm*em)+N/5*t^6+-(t^4/4) := by
    dsimp [cp, cm, ep, em, logPoly5]
    ring
  rw [he]
  have h : |(cp*ep+cm*em)+N/5*t^6+-(t^4/4)| ≤
      |cp*ep+cm*em|+|N/5*t^6|+|-(t^4/4)| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_neg] at h
  exact h.trans (by linarith [abs_add_le (cp*ep) (cm*em), h₁, h₂, h₃, h₄])

theorem log_binMass_eq_factorial (n k : ℕ) (hk : k ≤ n) :
    -Real.log (binMass n k) = (n:ℝ)*Real.log 2-Real.log n.factorial+Real.log k.factorial+Real.log (n-k).factorial := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ) = (n.factorial:ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hl := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity)] at hl
  rw [binMass, Real.log_div hc.ne' (by positivity), Real.log_pow]
  linarith

private theorem factorialLogCore_binDiff {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (hp : |standardizedBinPoint n k| ≤ 1/2) :
    let t := standardizedBinPoint n k
    (n:ℝ)*Real.log 2-factorialLogCore n+factorialLogCore k+factorialLogCore (n-k) =
      (1/2:ℝ)*Real.log (Real.pi*(n:ℝ)/2) +
      ((n:ℝ)/2*(1+t)+1/2)*Real.log (1+t) + ((n:ℝ)/2*(1-t)+1/2)*Real.log (1-t) := by
  dsimp only
  let N := (n:ℝ)
  let t := standardizedBinPoint n k
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  have hplus : (k:ℝ) = N/2*(1+t) := by dsimp [N,t,standardizedBinPoint]; field_simp; ring
  have hminus : ((n-k:ℕ):ℝ) = N/2*(1-t) := by
    rw [Nat.cast_sub hk]
    change N-(k:ℝ) = _
    rw [hplus]
    ring
  have hklog : Real.log (k:ℝ) = Real.log N-Real.log 2 + Real.log (1+t) := by
    rw [hplus, Real.log_mul (by positivity) (by change 1+standardizedBinPoint n k ≠ 0; linarith),
      Real.log_div hN.ne' (by norm_num)]
  have hjlog : Real.log ((n-k:ℕ):ℝ) = Real.log N-Real.log 2 + Real.log (1-t) := by
    rw [hminus, Real.log_mul (by positivity) (by change 1-standardizedBinPoint n k ≠ 0; linarith),
      Real.log_div hN.ne' (by norm_num)]
  have hmain : Real.log (Real.pi*N/2) = Real.log Real.pi+Real.log N-Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul Real.pi_pos.ne' hN.ne']
  change N*Real.log 2-factorialLogCore n+factorialLogCore k+factorialLogCore (n-k) =
    (1/2:ℝ)*Real.log (Real.pi*N/2) + (N/2*(1+t)+1/2)*Real.log (1+t) + (N/2*(1-t)+1/2)*Real.log (1-t)
  rw [factorialLogCore, factorialLogCore, factorialLogCore, hklog, hjlog, hplus, hminus, hmain,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne']
  change N*_ - ((N+1/2)*Real.log N-N+_) + _ + _ = _
  ring

private theorem centered_point_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) : |standardizedBinPoint n k| ≤ 1 := by
  have hN : 0 < (n:ℝ) := by positivity
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  unfold standardizedBinPoint
  apply abs_le.mpr
  rw [le_div_iff₀ hN, div_le_iff₀ hN]
  exact ⟨by linarith, by linarith⟩

private theorem fair_score_bounds {n k : ℕ} (hk : k ≤ n) :
    0 ≤ -Real.log (binMass n k) ∧ -Real.log (binMass n k) ≤ (n:ℝ) := by
  have hchoose : 1 ≤ (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hb : 0 < binMass n k := by unfold binMass; positivity
  let j : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hsum := single_le_sum (f := fun i : Fin (n+1) => binMass n i.val)
    (fun i _ => by unfold binMass; positivity) (mem_univ j)
  rw [binMass_sum] at hsum
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hb.le hsum), ?_⟩
  rw [binMass, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  have hw := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ) by positivity)
  linarith [Real.log_nonneg hchoose]

private theorem reciprocal_square_bound {N x : ℝ} (hN : 0 < N) (hx : N/4 ≤ x) :
    1/(12*x^2) ≤ 2/N^2 := by
  have hx' : 0 < x := by linarith
  rw [show 2/N^2 = 1/(N^2/2) by ring]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+N/4 by linarith)]

private theorem fair_score_expansion_central {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (ht : |standardizedBinPoint n k| ≤ 1/2) :
    |-Real.log (binMass n k)-fairBinomialScoreApprox n k| ≤ 10*fairBinomialScoreError n k := by
  let N := (n:ℝ)
  let t := standardizedBinPoint n k
  let s := n-k
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have ht' : |t| ≤ 1/2 := ht
  obtain ⟨hlo,hhi⟩ := abs_le.mp ht'
  have hplus : (k:ℝ) = N/2*(1+t) := by dsimp [N,t,standardizedBinPoint]; field_simp; ring
  have hminus : (s:ℝ) = N/2*(1-t) := by
    rw [show s = n-k from rfl, Nat.cast_sub hk]
    change N-(k:ℝ) = _
    rw [hplus]
    ring
  have hK : N/4 ≤ (k:ℝ) := by
    rw [hplus]
    nlinarith [mul_nonneg hN.le (show 0 ≤ 1/2+t by linarith)]
  have hS : N/4 ≤ (s:ℝ) := by
    rw [hminus]
    nlinarith [mul_nonneg hN.le (show 0 ≤ 1/2-t by linarith)]
  have hk' : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have hs' : 1 ≤ s := by exact_mod_cast (show 0 < (s:ℝ) by linarith)
  let e (a : ℕ) := Real.log a.factorial - factorialLogCore a - 1/(12*(a:ℝ))
  have henk : |e k| ≤ 2/N^2 := (log_factorial_second_order k hk').trans (reciprocal_square_bound hN hK)
  have hens : |e s| ≤ 2/N^2 := (log_factorial_second_order s hs').trans (reciprocal_square_bound hN hS)
  have henn : |e n| ≤ 2/N^2 := (log_factorial_second_order n hn).trans (reciprocal_square_bound hN (by linarith))
  have herr : |(e k+e s)-e n| ≤ 6/N^2 := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    calc
      _ ≤ (|e k|+|e s|)+|e n| := add_le_add_left (abs_add_le _ _) _
      _ ≤ 2/N^2+2/N^2+2/N^2 := add_le_add (add_le_add henk hens) henn
      _ = _ := by ring
  let L := (N/2*(1+t)+1/2)*Real.log (1+t) + (N/2*(1-t)+1/2)*Real.log (1-t)
  let L0 := N/2*t^2+N/12*t^4-t^2/2
  let R := 1/(12*(k:ℝ))+1/(12*(s:ℝ))-1/(12*N)-1/(4*N)
  have hLog : |L-L0| ≤ 9*N*t^6+t^4 := log_pair_taylor hN' ht'
  have ht2 : t^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-t by linarith) (show 0 ≤ 1/2+t by linarith)]
  have hr : R = t^2/(3*N*(1-t^2)) := by
    have hp : 1+t ≠ 0 := by linarith
    have hm : 1-t ≠ 0 := by linarith
    have hd : 1-t^2 ≠ 0 := by linarith
    dsimp [R]
    rw [hplus, hminus]
    field_simp
    ring
  have hden : N ≤ 3*N*(1-t^2) := by
    nlinarith [mul_nonneg hN.le (show 0 ≤ 3*(1-t^2)-1 by linarith)]
  have hR : |R| ≤ t^2/N := by
    rw [hr, abs_of_nonneg (div_nonneg (sq_nonneg _) (hN.le.trans hden))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hN hden
  have hid : -Real.log (binMass n k)-fairBinomialScoreApprox n k = ((L-L0)+R)+(e k+e s-e n) := by
    rw [log_binMass_eq_factorial n k hk]
    have hCore := factorialLogCore_binDiff hk hn ht
    dsimp only at hCore
    change N * Real.log 2 - Real.log n.factorial + Real.log k.factorial + Real.log s.factorial -
      ((1/2:ℝ)*Real.log (Real.pi*N/2)+N/2*t^2+N/12*t^4-t^2/2+1/(4*N)) = _
    dsimp only [e, R, L0, L, t, N, s]
    linear_combination hCore
  rw [hid]
  change _ ≤ 10*(N*t^6+t^4+t^2/N+1/N^2)
  have h := (abs_add_le ((L-L0)+R) (e k+e s-e n)).trans (add_le_add_left (abs_add_le (L-L0) R) _)
  have hnonneg₁ : 0 ≤ N*t^6 := mul_nonneg hN.le (by positivity)
  have hnonneg₂ : 0 ≤ t^4 := by positivity
  have hnonneg₃ : 0 ≤ t^2/N := div_nonneg (sq_nonneg _) hN.le
  have hlim : 6/N^2 ≤ 10*(1/N^2) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  calc
    _ ≤ (9*N*t^6+t^4)+t^2/N+6/N^2 := h.trans (add_le_add (add_le_add hLog hR) herr)
    _ ≤ _ := by linarith only [hnonneg₁, hnonneg₂, hnonneg₃, hlim]

/-- The estimate extends across the entire support. Outside the middle half, the
sixth-power term is already large enough to dominate the crude score bound. -/
theorem fairBinomialScore_expansion (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    |-Real.log (binMass n k)-fairBinomialScoreApprox n k| ≤ 512*fairBinomialScoreError n k := by
  let N := (n:ℝ)
  let t := standardizedBinPoint n k
  have hN : 0 < N := by dsimp [N]; positivity
  have hn' : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hx : |t| ≤ 1 := centered_point_bound hn hk
  have hEnv : 0 ≤ fairBinomialScoreError n k := by unfold fairBinomialScoreError; positivity
  by_cases ht : |t| ≤ 1/2
  · exact (fair_score_expansion_central hn hk ht).trans (mul_le_mul_of_nonneg_right (by norm_num) hEnv)
  · have hQ : 0 ≤ (1/2:ℝ)*Real.log (Real.pi*N/2) ∧ (1/2:ℝ)*Real.log (Real.pi*N/2) ≤ N := by
      have hπ := Real.pi_gt_three
      have hp : 1 ≤ Real.pi*N/2 := by
        nlinarith [mul_nonneg (show 0 ≤ Real.pi-2 by linarith) hN.le]
      refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hp), ?_⟩
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < Real.pi*N/2 by positivity),
        mul_nonneg (show 0 ≤ 4-Real.pi by linarith [Real.pi_lt_four]) hN.le]
    have hi : t^2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg t) hx 2
      simpa [← abs_pow, abs_of_nonneg (sq_nonneg t)] using h
    have hj : t^4 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg t) hx 4
      simpa [← abs_pow, abs_of_nonneg (show 0 ≤ t^4 by positivity)] using h
    have hk1 : 1/(4*N) ≤ N := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h₁ : 0 ≤ N/2*t^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h₂ : 0 ≤ N/12*t^4 := mul_nonneg (by linarith) (by positivity)
    have h₃ : 0 ≤ 1/(4*N) := by positivity
    have h₄ : 0 ≤ t^2 := sq_nonneg _
    let X := (1/2:ℝ)*Real.log (Real.pi*N/2)+N/2*t^2+N/12*t^4-t^2/2+1/(4*N)
    have hb : -N ≤ X ∧ X ≤ 3*N := by
      dsimp only [X]
      refine ⟨by linarith [hQ.1], ?_⟩
      nlinarith [hQ.2, mul_nonneg (show 0 ≤ 1-t^2 by linarith) hN.le,
          mul_nonneg (show 0 ≤ 1-t^4 by linarith) hN.le]
    have hs := fair_score_bounds hk
    have hb' : |-Real.log (binMass n k)-fairBinomialScoreApprox n k| ≤ 4*N := by
      change |-Real.log (binMass n k)-X| ≤ 4*N
      have hs' : -Real.log (binMass n k) ≤ N := hs.2
      exact abs_le.mpr ⟨by linarith only [hs.1,hb.2,hN],by linarith only [hs',hb.1,hN]⟩
    have ht6 : (1/64:ℝ) ≤ t^6 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) (le_of_not_ge ht) 6
      norm_num [← abs_pow, abs_of_nonneg (show 0 ≤ t^6 by positivity)] at h ⊢
      exact h
    change _ ≤ 512*(N*t^6+t^4+t^2/N+1/N^2)
    have hh : N/64 ≤ N*t^6 := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ht6 hN.le
    have hz₁ : 0 ≤ t^4 := by positivity
    have hz₂ : 0 ≤ t^2/N := div_nonneg (sq_nonneg _) hN.le
    have hz₃ : 0 ≤ 1/N^2 := by positivity
    exact hb'.trans (by linarith only [hh, hz₁, hz₂, hz₃, hN])

end BoundedSumEntropy
