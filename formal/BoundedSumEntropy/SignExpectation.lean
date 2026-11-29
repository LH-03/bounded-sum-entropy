import BoundedSumEntropy.Rademacher
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Finite expectations for bounded Rademacher sums -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

/-- Each sum occurs once for every string of signs that produces it. -/
def signValues : List ℝ → List ℝ
  | [] => [0]
  | a :: w => (signValues w).map (· + a) ++ (signValues w).map (· - a)

theorem signValues_length (w : List ℝ) : (signValues w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [signValues]
  | cons a w ih => simp [signValues, ih, pow_succ, Nat.mul_two]

theorem signValues_neg (w : List ℝ) : ((signValues w).map Neg.neg).Perm (signValues w) := by
  induction w with
  | nil => simp [signValues]
  | cons a w ih =>
    have hmap : (signValues (a :: w)).map Neg.neg =
        ((signValues w).map Neg.neg).map (· - a) ++ ((signValues w).map Neg.neg).map (· + a) := by
      simp only [signValues, List.map_append, List.map_map]
      rw [show Neg.neg ∘ (· + a) = (· - a) ∘ Neg.neg by funext x; simp only [Function.comp_apply]; ring,
        show Neg.neg ∘ (· - a) = (· + a) ∘ Neg.neg by funext x; simp only [Function.comp_apply]; ring]
    rw [hmap, signValues]
    exact ((ih.map (· - a)).append (ih.map (· + a))).trans List.perm_append_comm

theorem signValues_abs (w : List ℝ) : (signValues (w.map abs)).Perm (signValues w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, signValues]
    have hp := (ih.map (· + |a|)).append (ih.map (· - |a|))
    rcases le_or_gt 0 a with ha | ha
    · simpa only [abs_of_nonneg ha] using hp
    · simp only [abs_of_neg ha, sub_eq_add_neg, neg_neg] at hp ⊢
      exact hp.trans List.perm_append_comm

theorem signValues_mem_abs_le (w : List ℝ) (hw : ∀ a ∈ w, |a| ≤ 1)
    {x : ℝ} (hx : x ∈ signValues w) : |x| ≤ w.length := by
  induction w generalizing x with
  | nil => simpa [signValues] using hx
  | cons a w ih =>
    simp only [signValues, List.mem_append, List.mem_map] at hx
    have ha := hw a (by simp)
    have hi (y : ℝ) (hy : y ∈ signValues w) : |y| ≤ w.length :=
      ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) hy
    obtain ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ := hx
    · simp only [List.length_cons, Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add (hi y hy) ha)
    · rw [sub_eq_add_neg]
      simp only [List.length_cons, Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add (hi y hy) (by simpa using ha))

theorem count_signValues_gt (w : List ℝ) (t : ℝ) :
    (signValues w).countP (fun z => decide (t < z)) = tailCount w t := by
  induction w generalizing t with
  | nil => simp [signValues, List.countP_cons, tailCount]
  | cons a w ih =>
    simp only [signValues, List.countP_append, List.countP_map, tailCount]
    congr 1
    · rw [← ih]
      congr 1
      funext z
      simp [sub_lt_iff_lt_add]
    · rw [← ih]
      congr 1
      funext z
      simp [lt_sub_iff_add_lt]

theorem count_signValues_lt (w : List ℝ) (t : ℝ) :
    (signValues w).countP (fun z => decide (z < -t)) = tailCount w t := by
  rw [← count_signValues_gt]
  have hp := (signValues_neg w).countP_eq (fun z => decide (t < z))
  rwa [List.countP_map, show ((fun z : ℝ => decide (t < z)) ∘ Neg.neg) =
    (fun z => decide (z < -t)) by
      funext z
      have h : t < -z ↔ z < -t := ⟨fun h => by linarith, fun h => by linarith⟩
      simp only [Function.comp_apply, h]] at hp

def signMean (w : List ℝ) (f : ℝ → ℝ) : ℝ := ((signValues w).map f).sum / 2^w.length

theorem signMean_congr (w : List ℝ) {f g : ℝ → ℝ}
    (h : ∀ z ∈ signValues w, f z = g z) : signMean w f = signMean w g := by
  rw [signMean, signMean, List.map_congr_left h]

theorem signMean_const (w : List ℝ) (c : ℝ) : signMean w (fun _ => c) = c := by
  simp [signMean, signValues_length]

theorem signMean_cons (a : ℝ) (w : List ℝ) (f : ℝ → ℝ) :
    signMean (a::w) f = (signMean w (fun z => f (z+a)) + signMean w (fun z => f (z-a))) / 2 := by
  simp only [signMean, signValues, List.map_append, List.map_map, Function.comp_def,
    List.sum_append, List.length_cons, pow_succ, ← add_div, div_div]

theorem signMean_perm {w v : List ℝ} (hp : w.Perm v) (f : ℝ → ℝ) : signMean w f = signMean v f := by
  induction hp generalizing f with
  | nil => rfl
  | cons _ _ ih => simp only [signMean_cons, ih]
  | swap a b w =>
    simp only [signMean_cons]
    rw [show (fun z : ℝ => f (z + a + b)) = (fun z => f (z + b + a)) by funext z; congr 1; ring,
      show (fun z : ℝ => f (z - a - b)) = (fun z => f (z - b - a)) by funext z; congr 1; ring,
      show (fun z : ℝ => f (z - a + b)) = (fun z => f (z + b - a)) by funext z; congr 1; ring,
      show (fun z : ℝ => f (z + a - b)) = (fun z => f (z - b + a)) by funext z; congr 1; ring]
    ring
  | trans _ _ h1 h2 => exact (h1 _).trans (h2 _)

theorem signMean_abs (w : List ℝ) (f : ℝ → ℝ) : signMean (w.map abs) f = signMean w f := by
  simp only [signMean, List.length_map, ((signValues_abs w).map f).sum_eq]

theorem signMean_add (w : List ℝ) (f g : ℝ → ℝ) :
    signMean w (fun z => f z + g z) = signMean w f + signMean w g := by
  simp only [signMean, List.sum_map_add, add_div]

theorem signMean_mul_left (w : List ℝ) (a : ℝ) (f : ℝ → ℝ) :
    signMean w (fun z => a * f z) = a * signMean w f := by
  simp only [signMean, List.sum_map_mul_left, mul_div_assoc]

theorem signMean_jitter (a e : ℝ) (w : List ℝ) (f : ℝ → ℝ) :
    signMean (a::w) (fun z => (f (z+e) + f (z-e))/2) =
      (signMean ((a+e)::w) f + signMean ((a-e)::w) f)/2 := by
  have hhalf (p q : ℝ → ℝ) : signMean w (fun z => (p z + q z)/2) =
      (signMean w p + signMean w q)/2 := by
    simp only [div_eq_inv_mul, signMean_add, signMean_mul_left]
  simp only [signMean_cons, hhalf]
  have e₁ (z : ℝ) : z+a+e = z+(a+e) := by ring
  have e₂ (z : ℝ) : z+a-e = z+(a-e) := by ring
  have e₃ (z : ℝ) : z-a+e = z-(a-e) := by ring
  have e₄ (z : ℝ) : z-a-e = z-(a+e) := by ring
  simp only [e₁,e₂,e₃,e₄]
  ring

theorem signMean_sum (w : List ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    signMean w (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, signMean w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signMean_const]
  | insert i s hi ih => simp [sum_insert hi, signMean_add, ih]

private theorem list_sum_indicator (w : List ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (w.map fun x => if p x then (1:ℝ) else 0).sum = (w.countP (fun x => decide (p x)) : ℝ) := by
  induction w with
  | nil => simp
  | cons x w ih => by_cases hx : p x <;> simp [hx, ih, add_comm]

def centralIndicator (t x : ℝ) : ℝ := 1 - (if t < x then 1 else 0) - (if x < -t then 1 else 0)

theorem signMean_centralIndicator (w : List ℝ) (t : ℝ) :
    signMean w (centralIndicator t) = 1 - (2 * (tailCount w t : ℝ)) / 2 ^ w.length := by
  rw [show centralIndicator t = fun x => (1 + (-1) * (if t < x then 1 else 0)) +
      (-1) * (if x < -t then 1 else 0) by funext x; unfold centralIndicator; ring]
  rw [signMean_add, signMean_add, signMean_const, signMean_mul_left, signMean_mul_left]
  simp only [signMean, list_sum_indicator, count_signValues_gt, count_signValues_lt]
  ring

theorem signMean_centralIndicator_le (m : ℕ) (w : List ℝ) (hw : w.length = m+1)
    (hb : ∀ a ∈ w, 0 ≤ a ∧ a ≤ 1) (t : ℕ) (ht : (m+1+t)%2 = 0) :
    signMean (List.replicate m (1 : ℝ)) (centralIndicator t) ≤ signMean w (centralIndicator t) := by
  have h := weighted_sign_tail m w hw hb t ht
  have hc : (tailCount w (t:ℝ) : ℝ) ≤ 2 * (tailCount (List.replicate m (1 : ℝ)) (t:ℝ) : ℝ) := by
    exact_mod_cast h
  simp only [signMean_centralIndicator, List.length_replicate, hw, pow_succ]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (2:ℝ)^m by positivity)]

theorem signValues_mem_unit {m : ℕ} {z : ℝ} (h : z ∈ signValues (List.replicate m (1 : ℝ))) :
    ∃ k : ℕ, k ≤ m ∧ z = 2*(k:ℝ)-m := by
  induction m generalizing z with
  | zero =>
    simp [signValues] at h
    simp [h]
  | succ m ih =>
    simp only [List.replicate_succ, signValues, List.mem_append, List.mem_map] at h
    obtain ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ := h <;> obtain ⟨k,hk,rfl⟩ := ih hx
    · exact ⟨k+1, by omega, by push_cast; ring⟩
    · exact ⟨k, by omega, by push_cast; ring⟩

/-- Unnormalized centered sign sum converted to a quotient in `0, …, m` when
the original normalized sum is strictly between consecutive integers. -/
def roundedBin (m : ℕ) (z : ℝ) : ℕ := ⌊(z + ((m+1:ℕ):ℝ)) / 2⌋₊

theorem roundedBin_unit (m k : ℕ) : roundedBin m (2*(k:ℝ)-m) = k := by
  unfold roundedBin
  rw [show (2*(k:ℝ)-m + ((m+1:ℕ):ℝ))/2 = (k:ℝ)+1/2 by push_cast; ring]
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩

private theorem roundedBin_indicator (m j : ℕ) (hj : j < m/2) (z : ℝ)
    (hz : |z| ≤ ((m+1:ℕ):ℝ))
    (hz' : ∀ k : ℕ, (z+((m+1:ℕ):ℝ))/2 ≠ (k:ℝ)) :
    centralIndicator ((m-1-2*j : ℕ) : ℝ) z =
      if j < min (roundedBin m z) (m-roundedBin m z) then 1 else 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  let x := (z+((m+1:ℕ):ℝ))/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxu : x < ((m+1:ℕ):ℝ) := lt_of_le_of_ne (by dsimp [x]; linarith) (hz' _)
  have hfloor : roundedBin m z ≤ m := by
    exact Nat.le_of_lt_succ ((Nat.floor_lt hx).mpr hxu)
  have ht : ((m-1-2*j : ℕ) : ℝ) = (m:ℝ)-1-2*j := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2*j ≤ m-1)]
    ring
  have hright : ((m-1-2*j : ℕ) : ℝ) < z ↔ m-j ≤ roundedBin m z := by
    change _ ↔ m-j ≤ ⌊x⌋₊
    rw [Nat.le_floor_iff hx, Nat.cast_sub (by omega : j ≤ m), ht]
    have hxne := hz' (m-j)
    rw [Nat.cast_sub (by omega : j ≤ m)] at hxne
    dsimp [x]
    push_cast at hxne ⊢
    constructor
    · intro h; linarith
    · intro h
      have hh := lt_of_le_of_ne h (Ne.symm hxne)
      linarith
  have hleft : z < -((m-1-2*j : ℕ) : ℝ) ↔ roundedBin m z ≤ j := by
    change _ ↔ ⌊x⌋₊ ≤ j
    rw [← Nat.lt_succ_iff, Nat.floor_lt hx, ht]
    dsimp [x]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [centralIndicator, hright, hleft]
  split_ifs <;> norm_num <;> omega

private theorem roundedBin_score (m : ℕ) (f : ℕ → ℝ)
    (hsym : ∀ k ≤ m, f (m-k) = f k) (z : ℝ) (hz : |z| ≤ ((m+1:ℕ):ℝ))
    (hz' : ∀ k : ℕ, (z+((m+1:ℕ):ℝ))/2 ≠ (k:ℝ)) :
    f (roundedBin m z) = f 0 + ∑ j ∈ range (m/2),
      (f (j+1)-f j) * centralIndicator ((m-1-2*j : ℕ) : ℝ) z := by
  let k := roundedBin m z
  let a := min k (m-k)
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hx : 0 ≤ (z+((m+1:ℕ):ℝ))/2 := by linarith
  have hxu : (z+((m+1:ℕ):ℝ))/2 < ((m+1:ℕ):ℝ) := lt_of_le_of_ne (by linarith) (hz' _)
  have hk : k ≤ m := Nat.le_of_lt_succ ((Nat.floor_lt hx).mpr hxu)
  have ha : a ≤ m/2 := by dsimp [a]; omega
  have he : f k = f a := by
    dsimp [a]
    rw [min_def]
    split_ifs <;> first | rfl | exact (hsym k hk).symm
  have hsum : (∑ j ∈ range (m/2), (f (j+1)-f j) * centralIndicator ((m-1-2*j : ℕ) : ℝ) z) =
      ∑ j ∈ range a, (f (j+1)-f j) := by
    calc
      _ = ∑ j ∈ range (m/2), if j < a then f (j+1)-f j else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [roundedBin_indicator m j (mem_range.mp hj) z hz hz']
        change _ * (if j < a then 1 else 0) = _
        split <;> simp
      _ = _ := by
        rw [← sum_subset (range_mono ha) (fun j _ hj => by
          simp only [mem_range] at hj
          simp [hj])]
        apply sum_congr rfl
        intro j hj
        simp [mem_range.mp hj]
  rw [he, hsum, sum_range_sub]
  ring

/-- Discrete symmetric scores increasing toward the center can only improve under
the sharp rounded Rademacher comparison when no sum lies on a bin boundary. -/
theorem signMean_rounded_score_le (m : ℕ) (w : List ℝ) (hw : w.length = m+1)
    (hb : ∀ a ∈ w, 0 ≤ a ∧ a ≤ 1)
    (hno : ∀ z ∈ signValues w, ∀ k : ℕ, (z+((m+1:ℕ):ℝ))/2 ≠ (k:ℝ))
    (f : ℕ → ℝ) (hsym : ∀ k ≤ m, f (m-k) = f k)
    (hmono : ∀ j < m/2, f j ≤ f (j+1)) :
    signMean (List.replicate m (1 : ℝ)) (f ∘ roundedBin m) ≤ signMean w (f ∘ roundedBin m) := by
  have hre (v : List ℝ) (hva : ∀ z ∈ signValues v, |z| ≤ ((m+1:ℕ):ℝ))
      (hvn : ∀ z ∈ signValues v, ∀ k : ℕ, (z+((m+1:ℕ):ℝ))/2 ≠ (k:ℝ)) :
      signMean v (f ∘ roundedBin m) = f 0 + ∑ j ∈ range (m/2),
        (f (j+1)-f j) * signMean v (centralIndicator ((m-1-2*j : ℕ) : ℝ)) := by
    calc
      _ = signMean v (fun z => f 0 + ∑ j ∈ range (m/2),
          (f (j+1)-f j) * centralIndicator ((m-1-2*j : ℕ) : ℝ) z) := by
        exact signMean_congr v (fun z hz => roundedBin_score m f hsym z (hva z hz) (hvn z hz))
      _ = _ := by simp only [signMean_add, signMean_const, signMean_sum, signMean_mul_left]
  rw [hre w (fun z hz => by
    simpa [hw] using signValues_mem_abs_le w (fun a ha => by rw [abs_of_nonneg (hb a ha).1]; exact (hb a ha).2) hz) hno]
  rw [hre (List.replicate m 1) (fun z hz => by
    obtain ⟨k,hk,rfl⟩ := signValues_mem_unit hz
    have hkr : (k:ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := by positivity
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩) (fun z hz k he => by
      obtain ⟨i,_,rfl⟩ := signValues_mem_unit hz
      push_cast at he
      have h : (2*(i:ℝ)+1) = 2*(k:ℝ) := by linarith
      have hi : 2*i+1 = 2*k := by exact_mod_cast h
      omega)]
  apply add_le_add_right
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left
  · exact signMean_centralIndicator_le m w hw hb (m-1-2*j) (by
      have hj' := mem_range.mp hj
      omega)
  · exact sub_nonneg.mpr (hmono j (mem_range.mp hj))

end BoundedSumEntropy
