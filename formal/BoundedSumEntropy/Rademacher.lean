import Mathlib.Data.List.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper tails of bounded Rademacher sums

The count enumerates both independent sign choices at each coordinate, including
both choices when a weight is zero. The reference count uses unit weights.
-/

noncomputable section

namespace BoundedSumEntropy

/-- Number of sign strings whose weighted sum is strictly above the threshold. -/
def tailCount : List ℝ → ℝ → ℕ
  | [], t => if t < 0 then 1 else 0
  | a :: w, t => tailCount w (t - a) + tailCount w (t + a)

theorem tailCount_antitone (w : List ℝ) : Antitone (tailCount w) := by
  induction w with
  | nil =>
    intro x y h
    simp only [tailCount]
    split_ifs <;> first | decide | linarith
  | cons a w ih =>
    intro x y h
    exact Nat.add_le_add (ih (sub_le_sub_right h a)) (ih (add_le_add_left h a))

theorem tailCount_perm {w v : List ℝ} (h : w.Perm v) (t : ℝ) :
    tailCount w t = tailCount v t := by
  induction h generalizing t with
  | nil => rfl
  | cons a _ ih => simp only [tailCount, ih]
  | swap a b w =>
    simp only [tailCount, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  | trans _ _ h1 h2 => exact (h1 _).trans (h2 _)

theorem tailCount_scale (w : List ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    tailCount (w.map (fun b => b / a)) t = tailCount w (a * t) := by
  induction w generalizing t with
  | nil =>
    simp only [List.map_nil, tailCount]
    by_cases ht : t < 0
    · simp [ht, mul_neg_of_pos_of_neg ha ht]
    · simp [ht, not_lt_of_ge (mul_nonneg ha.le (le_of_not_gt ht))]
  | cons b w ih =>
    simp only [List.map_cons, tailCount, ih]
    have hm : a * (b / a) = b := by field_simp
    rw [mul_sub, mul_add, hm]

theorem tailCount_pair_le (w : List ℝ) (t : ℝ) :
    tailCount w t + tailCount w (-t) ≤ 2 ^ w.length := by
  induction w generalizing t with
  | nil =>
    simp only [tailCount, List.length_nil, pow_zero]
    split_ifs <;> first | decide | linarith
  | cons a w ih =>
    have h1 := ih (t - a)
    have h2 := ih (t + a)
    simp only [tailCount, List.length_cons, pow_succ]
    rw [show -t-a=-(t+a) by ring, show -t+a=-(t-a) by ring]
    omega

theorem unitTail_pair (n : ℕ) (t : ℤ) (hp : ((n : ℤ) + t) % 2 = 1) :
    tailCount (List.replicate n (1 : ℝ)) (t : ℝ) +
      tailCount (List.replicate n (1 : ℝ)) (-(t : ℝ)) = 2 ^ n := by
  induction n generalizing t with
  | zero =>
    have ht : t ≠ 0 := by omega
    rcases lt_or_gt_of_ne ht with hn | hn
    · have hr : (t : ℝ) < 0 := by exact_mod_cast hn
      simp [tailCount, hr, not_lt_of_ge (by linarith : 0 ≤ -(t : ℝ))]
    · have hr : 0 < (t : ℝ) := by exact_mod_cast hn
      simp [tailCount, not_lt_of_ge hr.le, neg_neg_of_pos hr]
  | succ n ih =>
    have hm := ih (t-1) (by push_cast at hp; omega)
    have hp' := ih (t+1) (by push_cast at hp; omega)
    push_cast at hm hp'
    simp only [List.replicate_succ, tailCount, pow_succ]
    rw [show -(t : ℝ)-1=-((t : ℝ)+1) by ring,
        show -(t : ℝ)+1=-((t : ℝ)-1) by ring]
    omega

private theorem tailCount_zero_weights (w : List ℝ) (hw : ∀ x ∈ w, x = 0)
    (t : ℝ) (ht : 0 ≤ t) : tailCount w t = 0 := by
  induction w with
  | nil => simp [tailCount, not_lt_of_ge ht]
  | cons a w ih =>
    have ha := hw a (by simp)
    simp only [tailCount, ha, sub_zero, add_zero]
    rw [ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

/- The sharp upper-tail comparison at thresholds of the same parity as the dimension. -/
private theorem tailCount_bound_sorted (n : ℕ) :
    ∀ (w : List ℝ), w.length = n+1 → w.Pairwise (· ≥ ·) →
    (∀ x ∈ w, 0 ≤ x ∧ x ≤ 1) →
    ∀ t : ℕ, (n+1+t) % 2 = 0 →
      tailCount w (t : ℝ) ≤ 2 * tailCount (List.replicate n (1 : ℝ)) (t : ℝ) := by
  induction n with
  | zero =>
    intro w hlen _ hb t hp
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    obtain ⟨ha, ha'⟩ := hb a (by simp)
    have hh : 0 ≤ (t : ℝ) - a := by linarith
    have hh' : 0 ≤ (t : ℝ) + a := by linarith
    simp [tailCount, not_lt_of_ge hh, not_lt_of_ge hh']
  | succ n ih =>
    intro w hlen hsort hb t hpar
    cases w with
    | nil => simp at hlen
    | cons a w =>
      obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hsort
      have hw : w.length = n+1 := by simpa using hlen
      obtain ⟨ha0, ha1⟩ := hb a (by simp)
      cases t with
      | zero =>
        have left := tailCount_pair_le (a :: w) 0
        have right := unitTail_pair (n+1) 0 (by push_cast; omega)
        simp only [neg_zero] at left
        simp only [Int.cast_zero, neg_zero] at right
        rw [hlen, pow_succ] at left
        simp only [Nat.cast_zero]
        omega
      | succ t =>
        by_cases haz : a = 0
        · have hzero : ∀ x ∈ a :: w, x = 0 := by
            intro x hx
            rcases List.mem_cons.mp hx with h | h
            · exact h.trans haz
            · exact le_antisymm ((hhead x h).trans_eq haz) (hb x hx).1
          rw [tailCount_zero_weights _ hzero _ (by positivity)]
          exact Nat.zero_le _
        have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
        let v := w.map (fun b => b/a)
        have hv : v.length = n+1 := by simpa [v] using hw
        have hs : v.Pairwise (· ≥ ·) := by
          apply List.pairwise_map.mpr
          exact hrest.imp (fun {_ _} h => div_le_div_of_nonneg_right h ha.le)
        have hunit : ∀ x ∈ v, 0 ≤ x ∧ x ≤ 1 := by
          intro x hx
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
          exact ⟨div_nonneg (hb z (List.mem_cons_of_mem _ hz)).1 ha.le,
            (div_le_one ha).mpr (hhead z hz)⟩
        have left := ih v hv hs hunit t (by omega)
        have right := ih v hv hs hunit (t+2) (by omega)
        calc
          tailCount (a::w) (t.succ : ℝ) ≤ tailCount (a::w) (a * (t.succ : ℝ)) :=
            tailCount_antitone _ (mul_le_of_le_one_left (by positivity) ha1)
          _ = tailCount ((a::w).map (fun b => b/a)) (t.succ : ℝ) :=
            (tailCount_scale _ ha _).symm
          _ = tailCount v (t : ℝ) + tailCount v ((t+2 : ℕ) : ℝ) := by
            simp only [List.map_cons, div_self haz, tailCount, Nat.cast_succ, add_sub_cancel_right]
            change tailCount v (t : ℝ) + tailCount v (t + 1 + 1) = _
            ring_nf
          _ ≤ 2 * tailCount (List.replicate (n+1) (1 : ℝ)) (t.succ : ℝ) := by
            simp only [List.replicate_succ, tailCount, Nat.cast_succ, add_sub_cancel_right]
            have add : ((t+2 : ℕ) : ℝ) = (t:ℝ) + 1 + 1 := by push_cast; ring
            rw [add] at right
            omega

/-- Sharp upper-tail bound for arbitrary weights in the unit interval. The right-hand
side counts the sign strings with one zero coefficient and all other coefficients one. -/
theorem weighted_sign_tail (n : ℕ) (w : List ℝ) (hlen : w.length = n+1)
    (hb : ∀ x ∈ w, 0 ≤ x ∧ x ≤ 1) (t : ℕ) (hp : (n+1+t) % 2 = 0) :
    tailCount w (t : ℝ) ≤ 2 * tailCount (List.replicate n (1 : ℝ)) (t : ℝ) := by
  let v := w.mergeSort (· ≥ ·)
  have perm : v.Perm w := List.mergeSort_perm _ _
  rw [← tailCount_perm perm]
  apply tailCount_bound_sorted n v (perm.length_eq.trans hlen) (List.pairwise_mergeSort' _ w)
  · intro x hx
    exact hb x (perm.mem_iff.mp hx)
  · exact hp

end BoundedSumEntropy
