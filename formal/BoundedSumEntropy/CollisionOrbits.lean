import BoundedSumEntropy.GridRounding
import BoundedSumEntropy.PolynomialExpectation
import Mathlib.Algebra.BigOperators.Fin

/-! # The collision score of a product of symmetric input laws -/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

private theorem polynomialScore_mul_X_pow (f : ℕ → ℝ) (p : ℝ[X]) (j : ℕ) :
    polynomialScore f (p * X^j) = polynomialScore (fun k => f (k+j)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]
    simp only [C_mul_X_pow_eq_monomial, polynomialScore_monomial]

def orbitPoly {r : ℕ} (x : Fin (r+1)) : ℝ[X] := reflectMean r (X^x.val)

theorem orbitPoly_formula {r : ℕ} (x : Fin (r+1)) :
    orbitPoly x = C (1/2:ℝ) * (X^x.val + X^(r-x.val)) := by
  rw [orbitPoly, reflectMean, reflect_monomial, revAt_le (Nat.le_of_lt_succ x.isLt)]

def orbitValues {r : ℕ} : List (Fin (r+1)) → List ℕ
  | [] => [0]
  | x::xs => (orbitValues xs).map (· + x.val) ++ (orbitValues xs).map (· + (r-x.val))

def orbitWeight {r : ℕ} (x : Fin (r+1)) : ℝ := 2*(x.val:ℝ)/(r:ℝ)-1

theorem orbitWeight_abs_le {r : ℕ} (hr : 0 < r) (x : Fin (r+1)) : |orbitWeight x| ≤ 1 := by
  have hu : (x.val:ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have hv : 2*(x.val:ℝ)/(r:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 ≤ 2*(x.val:ℝ)/(r:ℝ) := by positivity
  exact abs_le.mpr ⟨by unfold orbitWeight; linarith, by unfold orbitWeight; linarith⟩

theorem orbitWeight_interior {r : ℕ} (hr : 0 < r) (x : Fin (r+1))
    (hlo : 0 < x.val) (hhi : x.val < r) : |orbitWeight x| ≤ 1 - 2/(r:ℝ) := by
  have hl : (1:ℝ) ≤ x.val := by exact_mod_cast hlo
  have hh : (x.val:ℝ)+1 ≤ r := by exact_mod_cast hhi
  have h₁ : 2/(r:ℝ) ≤ 2*(x.val:ℝ)/(r:ℝ) := by
    gcongr
    linarith
  have h₂ : 2*(x.val:ℝ)/(r:ℝ) + 2/(r:ℝ) ≤ 2 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith
  exact abs_le.mpr ⟨by unfold orbitWeight; linarith, by unfold orbitWeight; linarith⟩

theorem signValues_orbit {r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1))) :
    signValues (xs.map orbitWeight) = (orbitValues xs).map (fun s : ℕ => 2*(s:ℝ)/(r:ℝ)-xs.length) := by
  induction xs with
  | nil => simp [signValues, orbitValues]
  | cons x xs ih =>
    simp only [List.map_cons, signValues, orbitValues, List.length_cons, ih, List.map_append,
      List.map_map, Function.comp_def]
    have hx : x.val ≤ r := Nat.le_of_lt_succ x.isLt
    have hr' : (r:ℝ) ≠ 0 := by positivity
    have h₁ (s : ℕ) : 2*(s:ℝ)/(r:ℝ)-xs.length+orbitWeight x =
        2*((s+x.val:ℕ):ℝ)/(r:ℝ)-(xs.length+1:ℕ) := by
      simp only [orbitWeight, Nat.cast_add, Nat.cast_one]
      ring
    have h₂ (s : ℕ) : 2*(s:ℝ)/(r:ℝ)-xs.length-orbitWeight x =
        2*((s+(r-x.val):ℕ):ℝ)/(r:ℝ)-(xs.length+1:ℕ) := by
      simp only [orbitWeight, Nat.cast_add, Nat.cast_sub hx, Nat.cast_one]
      field_simp
      ring
    simp only [h₁, h₂]

theorem orbit_product_score {r : ℕ} (xs : List (Fin (r+1))) (f : ℕ → ℝ) :
    polynomialScore f (xs.map orbitPoly).prod = ((orbitValues xs).map f).sum / 2^xs.length := by
  induction xs generalizing f with
  | nil =>
    simp only [List.map_nil, List.prod_nil, orbitValues, List.map_cons, List.sum_cons, List.sum_nil,
      add_zero, List.length_nil, pow_zero, div_one]
    rw [polynomialScore_range f (by simp : (1:ℝ[X]).natDegree ≤ 0)]
    simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, orbitPoly_formula, mul_assoc, add_mul, polynomialScore_C_mul,
      map_add, mul_comm (X^x.val), mul_comm (X^(r-x.val)), polynomialScore_mul_X_pow, ih,
      orbitValues, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      ← add_div, List.length_cons, pow_succ]
    ring

private theorem orbit_product_signMean {r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1)))
    (f : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : ∀ s : ℕ, F (2*(s:ℝ)/(r:ℝ)-xs.length) = f s) :
    polynomialScore f (xs.map orbitPoly).prod = signMean (xs.map orbitWeight) F := by
  rw [orbit_product_score, signMean, signValues_orbit hr, List.length_map, List.map_map]
  rw [show F ∘ (fun s : ℕ => 2*(s:ℝ)/(r:ℝ)-xs.length) = f from funext hF]

private theorem headed_orbit_score_ge {m r : ℕ} (hr : 0 < r) (x : Fin (r+1))
    (hx : 0 < x.val ∧ x.val < r) (xs : List (Fin (r+1))) (hlen : xs.length = m)
    (f g : ℕ → ℝ) (hsym : ∀ k ≤ m, f (m-k) = f k) (hmono : ∀ k<m/2, f k ≤ f (k+1))
    (hbdy : ∀ s : ℕ, 0 < s → (f (s/r) + f (if s%r=0 then s/r-1 else s/r))/2 ≤ g s) :
    signMean (List.replicate m (1:ℝ)) (f ∘ roundedBin m) ≤ polynomialScore g (((x::xs).map orbitPoly).prod) := by
  let F (z : ℝ) := g ⌊(r:ℝ)*((z+((m+1:ℕ):ℝ))/2)⌋₊
  have hF (z : ℝ) (s : ℕ) (hs : (z+((m+1:ℕ):ℝ))/2 = (s:ℝ)/r) : F z = g s := by
    unfold F
    rw [hs, mul_comm, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  have hv : ∀ z ∈ signValues (orbitWeight x :: xs.map orbitWeight),
      ∃ s : ℕ, 0 < s ∧ (z+((m+1:ℕ):ℝ))/2 = (s:ℝ)/r := by
    intro z hz
    change z ∈ signValues ((x::xs).map orbitWeight) at hz
    rw [signValues_orbit hr] at hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    have hpos : 0 < s := by
      simp only [orbitValues, List.mem_append, List.mem_map] at hs
      obtain ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ := hs <;> omega
    exact ⟨s,hpos,by simp only [List.length_cons, hlen]; ring⟩
  have h := signMean_gridScore_le m r hr (orbitWeight x) (xs.map orbitWeight)
    (by simpa using hlen) (orbitWeight_interior hr x hx.1 hx.2)
    (fun b hb => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb; exact orbitWeight_abs_le hr i)
    hv f g hsym hmono hbdy F (fun z _ s hs => hF z s hs)
  rw [orbit_product_signMean hr _ _ F (fun s => hF _ s (by simp only [List.length_cons, hlen]; ring))]
  exact h

theorem endpoint_orbit_score {m r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1)))
    (hlen : xs.length = m) (hxs : ∀ x ∈ xs, x.val = 0 ∨ x.val = r)
    (f g : ℕ → ℝ) (hg : ∀ k ≤ m, g (k*r) = f k) :
    polynomialScore g ((xs.map orbitPoly).prod) = signMean (List.replicate m (1:ℝ)) (f ∘ roundedBin m) := by
  let F (z : ℝ) := g ⌊(r:ℝ)*((z+(m:ℝ))/2)⌋₊
  have hF (z : ℝ) (s : ℕ) (hs : (z+(m:ℝ))/2 = (s:ℝ)/r) : F z = g s := by
    unfold F
    rw [hs, mul_comm, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  have hmap : (xs.map orbitWeight).map abs = List.replicate m (1:ℝ) := by
    rw [← hlen, List.map_map]
    clear hlen
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      congr 1
      · rcases hxs x (by simp) with h | h
        · simp [orbitWeight, h]
        · norm_num [orbitWeight, h, show (r:ℝ) ≠ 0 from by positivity]
      · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  rw [orbit_product_signMean hr _ _ F (fun s => hF _ s (by rw [hlen]; ring)), ← signMean_abs, hmap]
  apply signMean_congr
  intro z hz
  obtain ⟨k,hk,rfl⟩ := signValues_mem_unit hz
  have hdiv : ((k*r:ℕ):ℝ)/(r:ℝ) = k := by push_cast; exact mul_div_cancel_right₀ _ (by positivity)
  rw [hF _ (k*r) (by rw [hdiv]; ring), Function.comp_apply, roundedBin_unit, hg k hk]

theorem interior_orbit_score_ge {m r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1))) (hlen : xs.length = m+1)
    (hi : ∃ x ∈ xs, 0 < x.val ∧ x.val < r)
    (f g : ℕ → ℝ) (hsym : ∀ k ≤ m, f (m-k) = f k) (hmono : ∀ k<m/2, f k ≤ f (k+1))
    (hbdy : ∀ s : ℕ, 0 < s → (f (s/r) + f (if s%r=0 then s/r-1 else s/r))/2 ≤ g s) :
    signMean (List.replicate m (1:ℝ)) (f ∘ roundedBin m) ≤ polynomialScore g ((xs.map orbitPoly).prod) := by
  classical
  obtain ⟨x,hx,hix⟩ := hi
  have hperm := List.perm_cons_erase hx
  rw [(hperm.map orbitPoly).prod_eq]
  have hlen' : (xs.erase x).length = m := by
    have h := hperm.length_eq
    simp only [hlen, List.length_cons] at h
    omega
  exact headed_orbit_score_ge hr x hix _ hlen' f g hsym hmono hbdy

theorem orbit_score_ge {m r : ℕ} (hr : 0 < r) (xs : List (Fin (r+1))) (hlen : xs.length = m+1) :
    1 ≤ polynomialScore (gridBinScore m r) ((xs.map orbitPoly).prod) := by
  classical
  by_cases h : ∀ x ∈ xs, x.val = 0 ∨ x.val = r
  · rw [endpoint_orbit_score hr xs hlen h (binScore (m+1)) _ (fun k _ => by
      simp [gridBinScore, Nat.mul_div_cancel _ hr]), unit_binScore]
  · push Not at h
    obtain ⟨x,hx,hx0,hxr⟩ := h
    rw [← unit_binScore m]
    exact interior_orbit_score_ge hr xs hlen ⟨x,hx,Nat.pos_of_ne_zero hx0,
      lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) hxr⟩ _ _ (binScore_symm m) (binScore_le_succ m)
      (gridBinScore_jitter_bound m r)

private def reflectMeanLinear (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := reflectMean r
  map_add' p q := by
    simp only [reflectMean, reflect_add]
    ring
  map_smul' a p := by
    simp only [RingHom.id_apply, reflectMean, Polynomial.smul_eq_C_mul, reflect_C_mul]
    ring

private theorem symmetric_law_decompose {r : ℕ} {p : ℝ[X]} (hp : IsLaw r p)
    (hs : p.reflect r = p) : p = ∑ x : Fin (r+1), C (p.coeff x.val) * orbitPoly x := by
  have hp' := p.sum_over_range' (f := fun n a => monomial n a) (fun _ => monomial_zero_right _)
    (r+1) (Nat.lt_succ_of_le hp.degree_le)
  rw [sum_monomial_eq, ← Fin.sum_univ_eq_sum_range] at hp'
  calc
    p = reflectMeanLinear r p := by
      change p = reflectMean r p
      rw [reflectMean, hs, ← two_mul, ← C_ofNat, ← mul_assoc, ← C_mul]
      norm_num
    _ = reflectMeanLinear r (∑ x : Fin (r+1), monomial x.val (p.coeff x.val)) := congrArg _ hp'
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro x _
      rw [← C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
      rfl

theorem symmetric_orbit_score_ge {m r : ℕ} (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hs : ∀ i, (p i).reflect r = p i) (f : ℕ → ℝ) (v : ℝ)
    (hOrb : ∀ xs : List (Fin (r+1)), xs.length = m+1 → v ≤ polynomialScore f (xs.map orbitPoly).prod) :
    v ≤ polynomialScore f (∏ i, p i) := by
  classical
  let S := Fintype.piFinset (fun _ : Fin (m+1) => (univ : Finset (Fin (r+1))))
  let w (x : Fin (m+1) → Fin (r+1)) := ∏ i, (p i).coeff (x i).val
  have hsProd : (∏ i, p i) = ∑ x ∈ S, ∏ i, C ((p i).coeff (x i).val) * orbitPoly (x i) := by
    calc
      _ = ∏ i, ∑ x : Fin (r+1), C ((p i).coeff x.val) * orbitPoly x :=
        prod_congr rfl (fun i _ => symmetric_law_decompose (hp i) (hs i))
      _ = _ := Finset.prod_univ_sum _ _
  have hsum : ∑ x ∈ S, w x = 1 := by
    unfold S w
    rw [← Finset.prod_univ_sum (fun _ : Fin (m+1) => (univ : Finset (Fin (r+1))))
      (fun i j => (p i).coeff j.val)]
    have h (i : Fin (m+1)) : ∑ j : Fin (r+1), (p i).coeff j.val = 1 := by
      rw [Fin.sum_univ_eq_sum_range, (hp i).sum_coeff]
    simp_rw [h, prod_const_one]
  rw [hsProd, map_sum]
  calc
    v = ∑ x ∈ S, w x * v := by rw [← sum_mul, hsum, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [Finset.prod_mul_distrib, ← map_prod, polynomialScore_C_mul]
      change w x * v ≤ w x * polynomialScore f (∏ i, orbitPoly (x i))
      have hw : 0 ≤ w x := prod_nonneg (fun i _ => (hp i).nonneg _)
      have horb := hOrb (List.ofFn x) (by simp)
      rw [List.map_ofFn, List.prod_ofFn] at horb
      exact mul_le_mul_of_nonneg_left horb hw

theorem symmetric_gridBinScore_ge {m r : ℕ} (hr : 0 < r) (p : Fin (m+1) → ℝ[X])
    (hp : ∀ i, IsLaw r (p i)) (hs : ∀ i, (p i).reflect r = p i) :
    1 ≤ polynomialScore (gridBinScore m r) (∏ i, p i) :=
  symmetric_orbit_score_ge p hp hs _ _ (orbit_score_ge hr)

end BoundedSumEntropy
