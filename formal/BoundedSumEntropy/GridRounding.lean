import BoundedSumEntropy.BinomialScore

/-! # Rounded binomial scores on the actual integer grid -/

noncomputable section

open Finset
open scoped BigOperators

namespace BoundedSumEntropy

def gridBinScore (m r s : ℕ) : ℝ :=
  if s % r = 0 then binScore (m+1) (s/r) else binScore m (s/r)

private theorem grid_decomp (r s : ℕ) :
    (s:ℝ) = (s/r : ℕ)*(r:ℝ)+(s%r : ℕ) := by
  exact_mod_cast (show s = (s/r)*r+s%r by rw [mul_comm (s/r), add_comm, Nat.mod_add_div])

private theorem floor_grid_up {r : ℕ} (hr : 0 < r) (s : ℕ) :
    ⌊((s:ℝ)+1/2)/r⌋₊ = s/r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ : (0:ℝ) ≤ (s%r:ℕ) := by positivity
  have h₂ : ((s%r:ℕ):ℝ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt s hr)
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · rw [le_div_iff₀ hr', grid_decomp r s]
    linarith
  · rw [div_lt_iff₀ hr', grid_decomp r s, add_mul]
    linarith

theorem grid_quotient_pos {r s : ℕ} (hs : 0 < s) (hr : s%r = 0) : 1 ≤ s/r := by
  rcases Nat.eq_zero_or_pos (s/r) with h | h
  · have he := Nat.mod_add_div s r
    simp [h, hr] at he
    omega
  · exact h

private theorem floor_grid_down {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ⌊((s:ℝ)-1/2)/r⌋₊ = if s%r = 0 then s/r-1 else s/r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : 0 ≤ ((s:ℝ)-1/2)/r := div_nonneg (by linarith) hr'.le
  have hu : ((s%r:ℕ):ℝ) < r := by exact_mod_cast Nat.mod_lt s hr
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hs0 : s%r = 0
  · rw [ite_eq_left hs0]
    have hk := grid_quotient_pos hs hs0
    apply (Nat.floor_eq_iff hpos).mpr
    rw [le_div_iff₀ hr', div_lt_iff₀ hr', Nat.cast_sub hk, Nat.cast_one, grid_decomp r s, hs0]
    push_cast
    constructor <;> nlinarith
  · rw [ite_eq_right hs0]
    have hl : (1:ℝ) ≤ (s%r:ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero hs0)
    apply (Nat.floor_eq_iff hpos).mpr
    rw [le_div_iff₀ hr', div_lt_iff₀ hr', grid_decomp r s, add_mul]
    constructor <;> linarith

private theorem grid_half_not_integer {r : ℕ} (hr : 0 < r) (s k : ℕ) :
    ((s:ℝ)+1/2)/r ≠ (k:ℝ) ∧ ((s:ℝ)-1/2)/r ≠ (k:ℝ) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  constructor <;> intro he
  · have h := (div_eq_iff hr'.ne').mp he
    have hcast : (2*(s:ℝ)+1) = 2*((k*r:ℕ):ℝ) := by push_cast; linarith
    have hnat : 2*s+1 = 2*(k*r) := by exact_mod_cast hcast
    omega
  · have h := (div_eq_iff hr'.ne').mp he
    have hcast : (2*(s:ℝ)) = 2*((k*r:ℕ):ℝ)+1 := by push_cast; linarith
    have hnat : 2*s = 2*(k*r)+1 := by exact_mod_cast hcast
    omega

private theorem roundedBin_grid_jitter {m r s : ℕ} {z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hz : (z+((m+1:ℕ):ℝ))/2 = (s:ℝ)/r) (f : ℕ → ℝ) :
    (f (roundedBin m (z+(1:ℝ)/r)) + f (roundedBin m (z-(1:ℝ)/r)))/2 =
      (f (s/r) + f (if s%r=0 then s/r-1 else s/r))/2 := by
  have hplus : (z+1/r+((m+1:ℕ):ℝ))/2 = ((s:ℝ)+1/2)/r := by
    linear_combination hz
  have hminus : (z-1/r+((m+1:ℕ):ℝ))/2 = ((s:ℝ)-1/2)/r := by
    linear_combination hz
  unfold roundedBin
  rw [hplus, hminus, floor_grid_up hr, floor_grid_down hr hs]

theorem gridBinScore_jitter_bound (m r s : ℕ) (hs : 0 < s) :
    (binScore m (s/r) + binScore m (if s%r=0 then s/r-1 else s/r))/2 ≤ gridBinScore m r s := by
  unfold gridBinScore
  split_ifs with hs0
  · have hk := grid_quotient_pos hs hs0
    have h := binScore_integer_boundary m (s/r-1)
    rw [Nat.sub_add_cancel hk] at h
    rw [add_comm]
    exact h
  · linarith

private theorem signMean_le {w : List ℝ} {f g : ℝ → ℝ}
    (h : ∀ z ∈ signValues w, f z ≤ g z) : signMean w f ≤ signMean w g := by
  unfold signMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum (l : List ℝ) (hl : ∀ z ∈ l, f z ≤ g z) : (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => simp
    | cons a v ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hl _ (by simp)) (ih fun z hz => hl _ (List.mem_cons_of_mem _ hz))
  exact hsum _ h

private theorem jitter_mem {a e y : ℝ} {w : List ℝ} (hy : y ∈ signValues ((a+e)::w)) :
    ∃ z ∈ signValues (a::w), y = z+e ∨ y = z-e := by
  simp only [signValues, List.mem_append, List.mem_map] at hy
  obtain ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ := hy
  · exact ⟨z+a, List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩), Or.inl (by ring)⟩
  · exact ⟨z-a, List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩), Or.inr (by ring)⟩

/-- The half-grid shifts permit applying the rounded comparison to symmetric
orbits with an interior coordinate, provided the score of an integer atom bounds
the average of the scores on both adjacent bins. -/
theorem signMean_gridScore_le (m r : ℕ) (hr : 0 < r) (a : ℝ) (w : List ℝ)
    (hw : w.length = m) (ha : |a| ≤ 1-2/(r:ℝ)) (hb : ∀ b ∈ w, |b| ≤ 1)
    (hgrid : ∀ z ∈ signValues (a::w), ∃ s : ℕ, 0 < s ∧ (z+((m+1:ℕ):ℝ))/2 = (s:ℝ)/r)
    (f g : ℕ → ℝ) (hsym : ∀ k ≤ m, f (m-k) = f k) (hmono : ∀ k<m/2, f k ≤ f (k+1))
    (hbdy : ∀ s : ℕ, 0 < s → (f (s/r) + f (if s%r=0 then s/r-1 else s/r))/2 ≤ g s)
    (F : ℝ → ℝ) (hF : ∀ z ∈ signValues (a::w), ∀ s : ℕ, (z+((m+1:ℕ):ℝ))/2 = (s:ℝ)/r → F z = g s) :
    signMean (List.replicate m (1:ℝ)) (f ∘ roundedBin m) ≤ signMean (a::w) F := by
  let e := (1:ℝ)/r
  let f' := f ∘ roundedBin m
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hbound (d : ℝ) (hd : |d| ≤ e) : ∀ b ∈ (a+d)::w, |b| ≤ 1 := by
    intro b h
    rcases List.mem_cons.mp h with rfl | h
    · apply (abs_add_le _ _).trans
      have h' : 2/(r:ℝ) = 2*e := by dsimp [e]; ring
      linarith
    · exact hb b h
  have hjitter (d : ℝ) (hd : d = e ∨ d = -e) :
      signMean (List.replicate m (1:ℝ)) f' ≤ signMean ((a+d)::w) f' := by
    rw [← signMean_abs ((a+d)::w) f']
    refine signMean_rounded_score_le m _ ?_ ?_ ?_ f hsym hmono
    · simp [hw]
    · intro b h
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp h
      exact ⟨abs_nonneg _, hbound d (by rcases hd with rfl | rfl <;> simp [abs_of_nonneg he]) _ hb'⟩
    · intro y hy k
      have hy' := (signValues_abs ((a+d)::w)).mem_iff.mp hy
      obtain ⟨z,hz,hy⟩ := jitter_mem hy'
      obtain ⟨s,_,hzs⟩ := hgrid z hz
      have hp' : (z+e+((m+1:ℕ):ℝ))/2 = ((s:ℝ)+1/2)/r := by
        dsimp [e]; linear_combination hzs
      have hm' : (z-e+((m+1:ℕ):ℝ))/2 = ((s:ℝ)-1/2)/r := by
        dsimp [e]; linear_combination hzs
      rcases hd with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [hp']; exact (grid_half_not_integer hr s k).1
      · rw [hm']; exact (grid_half_not_integer hr s k).2
      · rw [← sub_eq_add_neg, hm']; exact (grid_half_not_integer hr s k).2
      · rw [sub_neg_eq_add, hp']; exact (grid_half_not_integer hr s k).1
  calc
    _ ≤ (signMean ((a+e)::w) f' + signMean ((a-e)::w) f')/2 := by
      have hp := hjitter e (Or.inl rfl)
      have hm : signMean (List.replicate m (1:ℝ)) f' ≤ signMean ((a-e)::w) f' := by
        simpa only [sub_eq_add_neg] using hjitter (-e) (Or.inr rfl)
      linarith
    _ = signMean (a::w) (fun z => (f' (z+e)+f' (z-e))/2) := (signMean_jitter _ _ _ _).symm
    _ ≤ signMean (a::w) F := by
      apply signMean_le
      intro z hz
      obtain ⟨s,hs,hzs⟩ := hgrid z hz
      rw [hF z hz s hzs]
      exact (roundedBin_grid_jitter hr hs hzs f).le.trans (hbdy s hs)

end BoundedSumEntropy
