import BoundedSumEntropy.CollisionOrbits

/-! # The symmetric rounding variance deficit -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

def centeredQuadratic (d k : ℕ) : ℝ := (d:ℝ)/4 - ((k:ℝ)-(d:ℝ)/2)^2

def gridQuadratic (m r s : ℕ) : ℝ :=
  if s%r=0 then centeredQuadratic (m+1) (s/r) else centeredQuadratic m (s/r)

private theorem centeredQuadratic_symm (m k : ℕ) (hk : k ≤ m) :
    centeredQuadratic m (m-k) = centeredQuadratic m k := by
  rw [centeredQuadratic, centeredQuadratic, Nat.cast_sub hk]
  ring

private theorem centeredQuadratic_mono (m k : ℕ) (hk : k < m/2) :
    centeredQuadratic m k ≤ centeredQuadratic m (k+1) := by
  have h : 2*(k:ℝ)+2 ≤ m := by exact_mod_cast (show 2*k+2 ≤ m by omega)
  simp only [centeredQuadratic, Nat.cast_add, Nat.cast_one]
  nlinarith

private theorem gridQuadratic_jitter (m r s : ℕ) (hs : 0 < s) :
    (centeredQuadratic m (s/r) + centeredQuadratic m (if s%r=0 then s/r-1 else s/r))/2 ≤
      gridQuadratic m r s := by
  unfold gridQuadratic
  split_ifs with h
  · simp only [centeredQuadratic, Nat.cast_add, Nat.cast_one, Nat.cast_sub (grid_quotient_pos hs h)]
    nlinarith
  · linarith

theorem signMean_square (w : List ℝ) : signMean w (fun z => z^2) = (w.map (·^2)).sum := by
  induction w with
  | nil => simp [signMean, signValues]
  | cons a w ih =>
    rw [signMean_cons, ← signMean_add, show (fun z : ℝ => (z+a)^2+(z-a)^2) =
      (fun z => 2*z^2+2*a^2) by funext z; ring, signMean_add, signMean_mul_left, signMean_const, ih]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem unit_centeredQuadratic (m : ℕ) :
    signMean (List.replicate m (1:ℝ)) (centeredQuadratic m ∘ roundedBin m) = 0 := by
  have h := signMean_congr (List.replicate m (1:ℝ))
    (f := centeredQuadratic m ∘ roundedBin m) (g := fun z => (m:ℝ)/4+(-1/4)*z^2)
    (by intro z hz; obtain ⟨k,_,rfl⟩ := signValues_mem_unit hz;
        rw [Function.comp_apply, roundedBin_unit]; unfold centeredQuadratic; ring)
  rw [h, signMean_add, signMean_const, signMean_mul_left, signMean_square]
  simp
  ring

private theorem orbit_gridQuadratic_nonneg {m r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1)))
    (hlen : xs.length = m+1) : 0 ≤ polynomialScore (gridQuadratic m r) (xs.map orbitPoly).prod := by
  classical
  by_cases h : ∀ x ∈ xs, x.val = 0 ∨ x.val = r
  · rw [endpoint_orbit_score hr xs hlen h (centeredQuadratic (m+1)) _ (fun k _ => by
      simp [gridQuadratic, Nat.mul_div_cancel _ hr]), unit_centeredQuadratic]
  · push Not at h
    obtain ⟨x,hx,hx0,hxr⟩ := h
    have hcompare := interior_orbit_score_ge hr xs hlen ⟨x,hx,Nat.pos_of_ne_zero hx0,
      lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) hxr⟩ _ _ (centeredQuadratic_symm m) (centeredQuadratic_mono m)
      (gridQuadratic_jitter m r)
    rw [unit_centeredQuadratic] at hcompare
    exact hcompare

/-- Lemma 2.2, equation (10), on the grid. The expectation uses `d_J=n` on
residue zero and `d_J=n−1` otherwise. -/
theorem symmetric_rounding_variance_deficit {m r : ℕ} (hr : 0 < r)
    (p : Fin (m+1) → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (hs : ∀ i, (p i).reflect r = p i) :
    0 ≤ polynomialScore (gridQuadratic m r) (∏ i, p i) :=
  symmetric_orbit_score_ge p hp hs _ _ (orbit_gridQuadratic_nonneg hr)

end BoundedSumEntropy
