import BoundedSumEntropy.UniformVarianceLower
import BoundedSumEntropy.ExactShannon

/-! # Uniform approximation and stability (Theorem 1.2)

Proves **Theorem 1.2** (equations (3) and (4) of the paper):
1. Uniformly for all `n, r ≥ 2`,
   `0 ≤ M_{n,r} - log Z_{n,r} ≤ C n^{-41/40}` and
   `|M_{n,r} - (log r + (1/2) log(π e n / 2) - (1 - 1/r)/(2 n))| ≤ C n^{-41/40}`.
2. For any `p ∈ inputSimplex n r` with `H(S) ≥ log Z_{n,r}`, there is an index `iStar : Fin n` with:
   - `∑_{j ≠ iStar} E[min(U_j, 1 - U_j)] ≤ C n^{-1/80}`,
   - `W_1(p_{iStar}, f^*_{n,r}) ≤ C n^{-1/80}`,
   - `∑_{j ≠ iStar} W_1(p_j, e)^2 ≤ C n^{-1/40}`,
   where `W_1` is the genuine optimal-transport 1-Wasserstein distance (infimum of `E|X - Y|`
   over all couplings of the two distributions on `{0/r, 1/r, ..., r/r}`).
-/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

/-! ### Section 1: Genuine finite optimal-transport `W₁` on `{0/r, 1/r, …, 1}` -/

/-- A coupling of two distributions `p, q : Fin (r + 1) → ℝ`. -/
def IsCoupling (r : ℕ) (p q : Fin (r + 1) → ℝ) (π : Fin (r + 1) × Fin (r + 1) → ℝ) : Prop :=
  (∀ a b, 0 ≤ π (a, b)) ∧
  (∀ a, ∑ b : Fin (r + 1), π (a, b) = p a) ∧
  (∀ b, ∑ a : Fin (r + 1), π (a, b) = q b)

/-- Expected `L¹` transport cost `E|X/r - Y/r|` of a coupling `π`. -/
def transportCost (r : ℕ) (π : Fin (r + 1) × Fin (r + 1) → ℝ) : ℝ :=
  ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), π (a, b) * |(a.val : ℝ) / r - (b.val : ℝ) / r|

/-- Genuine optimal-transport 1-Wasserstein distance `W₁(p, q)` on `{0/r, 1/r, …, 1}`:
the infimum of `E|X - Y|` over all couplings of `p` and `q`. -/
def wasserstein1 (r : ℕ) (p q : Fin (r + 1) → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ π, IsCoupling r p q π ∧ transportCost r π = c }

/-- The fair endpoint law `e` on `Fin (r + 1)` putting mass `1/2` at `0` and `1/2` at `r`. -/
def fairEndpointLaw (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = r then 1 / 2 else 0

/-- The distinguished Shannon law `f*_{n,r}` of equation (2) on `Fin (r + 1)`. -/
def shannonDistinguished (n r : ℕ) (k : Fin (r + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = r then Real.exp (binEntropy n) / (2 * shannonZ n r)
  else Real.exp (binEntropy (n - 1)) / shannonZ n r

/-- Uniform residue law lifted to `Fin (r + 1)` by splitting the mass at `0` equally between `0` and `r`. -/
def uniformLift (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = r then 1 / (2 * (r : ℝ)) else 1 / (r : ℝ)

private theorem transportCost_nonneg {r : ℕ} {p q : Fin (r + 1) → ℝ}
    {π : Fin (r + 1) × Fin (r + 1) → ℝ} (hπ : IsCoupling r p q π) :
    0 ≤ transportCost r π :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hπ.1 a b) (abs_nonneg _)

private theorem wasserstein1_le_of_coupling {r : ℕ} {p q : Fin (r + 1) → ℝ}
    {π : Fin (r + 1) × Fin (r + 1) → ℝ} (hπ : IsCoupling r p q π) :
    wasserstein1 r p q ≤ transportCost r π := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro c ⟨π', hπ', rfl⟩
  exact transportCost_nonneg hπ'

private theorem wasserstein1_nonneg {r : ℕ} {p q : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    0 ≤ wasserstein1 r p q := by
  have hprod : IsCoupling r p q (fun ab => p ab.1 * q ab.2) := by
    refine ⟨fun a b => mul_nonneg (hp0 a) (hq0 b), fun a => ?_, fun b => ?_⟩
    · dsimp only; rw [← mul_sum, hq1, mul_one]
    · dsimp only; rw [← sum_mul, hp1, one_mul]
  refine Real.sInf_nonneg ?_
  rintro c ⟨π, hπ, rfl⟩
  exact transportCost_nonneg hπ

private theorem wasserstein1_le_one {r : ℕ} (hr : 0 < r) {p q : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    wasserstein1 r p q ≤ 1 := by
  have hprod : IsCoupling r p q (fun ab => p ab.1 * q ab.2) := by
    refine ⟨fun a b => mul_nonneg (hp0 a) (hq0 b), fun a => ?_, fun b => ?_⟩
    · dsimp only; rw [← mul_sum, hq1, mul_one]
    · dsimp only; rw [← sum_mul, hp1, one_mul]
  refine (wasserstein1_le_of_coupling hprod).trans ?_
  have hr_pos : (0 : ℝ) < r := by positivity
  calc
    transportCost r (fun ab => p ab.1 * q ab.2)
      ≤ ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), p a * q b * 1 := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 a) (hq0 b))
        have ha0 : 0 ≤ (a.val : ℝ) / r := by positivity
        have ha1 : (a.val : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)
        have hb0 : 0 ≤ (b.val : ℝ) / r := by positivity
        have hb1 : (b.val : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ b.isLt)
        rw [abs_le]; constructor <;> linarith
    _ = 1 := by simp only [mul_one, ← mul_sum, hq1, hp1]

private theorem wasserstein1_triangle {r : ℕ} {p q s : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (hs0 : ∀ c, 0 ≤ s c) (hs1 : ∑ c, s c = 1) :
    wasserstein1 r p s ≤ wasserstein1 r p q + wasserstein1 r q s := by
  have hprod_pq : IsCoupling r p q (fun ab => p ab.1 * q ab.2) :=
    ⟨fun a b => mul_nonneg (hp0 a) (hq0 b),
     fun a => by dsimp only; rw [← mul_sum, hq1, mul_one],
     fun b => by dsimp only; rw [← sum_mul, hp1, one_mul]⟩
  have hprod_qs : IsCoupling r q s (fun bc => q bc.1 * s bc.2) :=
    ⟨fun b c => mul_nonneg (hq0 b) (hs0 c),
     fun b => by dsimp only; rw [← mul_sum, hs1, mul_one],
     fun c => by dsimp only; rw [← sum_mul, hq1, one_mul]⟩
  have hglue (π₁ π₂ : Fin (r + 1) × Fin (r + 1) → ℝ)
      (h₁ : IsCoupling r p q π₁) (h₂ : IsCoupling r q s π₂) :
      wasserstein1 r p s ≤ transportCost r π₁ + transportCost r π₂ := by
    let π : Fin (r + 1) × Fin (r + 1) → ℝ := fun ac =>
      ∑ b : Fin (r + 1), if q b = 0 then 0 else π₁ (ac.1, b) * π₂ (b, ac.2) / q b
    have hq_zero_1 (a b : Fin (r + 1)) (hqb : q b = 0) : π₁ (a, b) = 0 := by
      have hsum : ∑ a' : Fin (r + 1), π₁ (a', b) = 0 := (h₁.2.2 b).trans hqb
      exact (sum_eq_zero_iff_of_nonneg (fun a' _ => h₁.1 a' b)).mp hsum a (mem_univ a)
    have hq_zero_2 (b c : Fin (r + 1)) (hqb : q b = 0) : π₂ (b, c) = 0 := by
      have hsum : ∑ c' : Fin (r + 1), π₂ (b, c') = 0 := (h₂.2.1 b).trans hqb
      exact (sum_eq_zero_iff_of_nonneg (fun c' _ => h₂.1 b c')).mp hsum c (mem_univ c)
    have hπ : IsCoupling r p s π := by
      refine ⟨fun a c => sum_nonneg fun b _ => ?_, fun a => ?_, fun c => ?_⟩
      · split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (h₁.1 a b) (h₂.1 b c)) (hq0 b)
      · dsimp only [π]; rw [sum_comm]
        have hterm (b : Fin (r + 1)) :
            (∑ c : Fin (r + 1), if q b = 0 then 0 else π₁ (a, b) * π₂ (b, c) / q b) = π₁ (a, b) := by
          by_cases hqb : q b = 0
          · simp [hqb, hq_zero_1 a b hqb]
          · simp only [ite_eq_right hqb, ← sum_div, ← mul_sum, h₂.2.1 b, mul_div_cancel_right₀ _ hqb]
        simp_rw [hterm]; exact h₁.2.1 a
      · dsimp only [π]; rw [sum_comm]
        have hterm (b : Fin (r + 1)) :
            (∑ a : Fin (r + 1), if q b = 0 then 0 else π₁ (a, b) * π₂ (b, c) / q b) = π₂ (b, c) := by
          by_cases hqb : q b = 0
          · simp [hqb, hq_zero_2 b c hqb]
          · simp only [ite_eq_right hqb, ← sum_div, ← sum_mul, h₁.2.2 b, mul_div_cancel_left₀ _ hqb]
        simp_rw [hterm]; exact h₂.2.2 c
    refine (wasserstein1_le_of_coupling hπ).trans ?_
    unfold transportCost
    have htri (a b c : Fin (r + 1)) :
        |(a.val : ℝ) / r - (c.val : ℝ) / r| ≤
          |(a.val : ℝ) / r - (b.val : ℝ) / r| + |(b.val : ℝ) / r - (c.val : ℝ) / r| := by
      simpa only [sub_add_sub_cancel] using abs_add_le ((a.val : ℝ) / r - (b.val : ℝ) / r) ((b.val : ℝ) / r - (c.val : ℝ) / r)
    have hle : ∑ a : Fin (r + 1), ∑ c : Fin (r + 1), π (a, c) * |(a.val : ℝ) / r - (c.val : ℝ) / r| ≤
        ∑ a : Fin (r + 1), ∑ c : Fin (r + 1), ∑ b : Fin (r + 1),
          (if q b = 0 then 0 else π₁ (a, b) * π₂ (b, c) / q b) *
            (|(a.val : ℝ) / r - (b.val : ℝ) / r| + |(b.val : ℝ) / r - (c.val : ℝ) / r|) := by
      refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
      dsimp only [π]; rw [sum_mul]
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (htri a b c) ?_
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (h₁.1 a b) (h₂.1 b c)) (hq0 b)
    refine hle.trans_eq ?_
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    · rw [sum_congr rfl (fun a _ => sum_comm)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases hqb : q b = 0
      · simp [hqb, hq_zero_1 a b hqb]
      · simp only [ite_eq_right hqb, ← sum_mul, ← sum_div, ← mul_sum, h₂.2.1 b, mul_div_cancel_right₀ _ hqb]
    · rw [sum_comm]
      trans (∑ b : Fin (r + 1), ∑ c : Fin (r + 1), π₂ (b, c) * |(b.val : ℝ) / r - (c.val : ℝ) / r|)
      · rw [sum_congr rfl (fun c _ => sum_comm), sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        by_cases hqb : q b = 0
        · simp [hqb, hq_zero_2 b c hqb]
        · simp only [ite_eq_right hqb, ← sum_mul, ← sum_div, h₁.2.2 b, mul_div_cancel_left₀ _ hqb]
      · rfl
  have h1 : ∀ c₂ ∈ { c : ℝ | ∃ π, IsCoupling r q s π ∧ transportCost r π = c },
      wasserstein1 r p s - c₂ ≤ wasserstein1 r p q := by
    rintro c₂ ⟨π₂, h₂, rfl⟩
    refine le_csInf ⟨transportCost r (fun ab => p ab.1 * q ab.2), _, hprod_pq, rfl⟩ ?_
    rintro c₁ ⟨π₁, h₁, rfl⟩
    linarith [hglue π₁ π₂ h₁ h₂]
  have h2 : wasserstein1 r p s - wasserstein1 r p q ≤ wasserstein1 r q s := by
    refine le_csInf ⟨transportCost r (fun bc => q bc.1 * s bc.2), _, hprod_qs, rfl⟩ ?_
    intro c₂ hc₂
    linarith [h1 c₂ hc₂]
  linarith

/-- Total variation upper bound: `W₁(p, q) ≤ (1/2) ∑ |p(a) - q(a)|`. -/
private theorem wasserstein1_le_tv {r : ℕ} (hr : 0 < r) {p q : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    wasserstein1 r p q ≤ (1 / 2 : ℝ) * ∑ a : Fin (r + 1), |p a - q a| := by
  let m (a : Fin (r + 1)) : ℝ := min (p a) (q a)
  let t : ℝ := 1 - ∑ a : Fin (r + 1), m a
  have hp_sub : ∑ a : Fin (r + 1), (p a - m a) = t := by
    rw [sum_sub_distrib, hp1]
  have hq_sub : ∑ a : Fin (r + 1), (q a - m a) = t := by
    rw [sum_sub_distrib, hq1]
  have ht_eq : t = (1 / 2 : ℝ) * ∑ a : Fin (r + 1), |p a - q a| := by
    have hpt (a : Fin (r + 1)) : (p a - m a) + (q a - m a) = |p a - q a| := by
      dsimp only [m]
      rcases le_total (p a) (q a) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hsum : ∑ a : Fin (r + 1), |p a - q a| = 2 * t := by
      rw [← sum_congr rfl (fun a _ => hpt a), sum_add_distrib, hp_sub, hq_sub]; ring
    linarith
  have ht_nn : 0 ≤ t := by rw [← hp_sub]; exact sum_nonneg fun a _ => sub_nonneg.mpr (min_le_left _ _)
  by_cases ht0 : t = 0
  · have hpq : p = q := by
      funext a
      have hpa : p a - m a = 0 :=
        (sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (min_le_left _ _)).mp (hp_sub.trans ht0) a (mem_univ a)
      have hqa : q a - m a = 0 :=
        (sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (min_le_right _ _)).mp (hq_sub.trans ht0) a (mem_univ a)
      linarith
    rw [← ht_eq, ht0, hpq]
    let π : Fin (r + 1) × Fin (r + 1) → ℝ := fun ab => if ab.1 = ab.2 then q ab.1 else 0
    have hπ : IsCoupling r q q π := by
      refine ⟨fun a b => by dsimp [π]; split_ifs; exact hq0 a; exact le_rfl,
        fun a => by simp [π], fun b => by simp [π]⟩
    refine (wasserstein1_le_of_coupling hπ).trans_eq ?_
    unfold transportCost
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    dsimp [π]; split_ifs with h
    · subst h; simp
    · simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
    let π : Fin (r + 1) × Fin (r + 1) → ℝ := fun ab =>
      (if ab.1 = ab.2 then m ab.1 else 0) + (p ab.1 - m ab.1) * (q ab.2 - m ab.2) / t
    have hπ : IsCoupling r p q π := by
      refine ⟨fun a b => add_nonneg (by split_ifs; exact le_min (hp0 a) (hq0 a); exact le_rfl)
          (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))) ht_nn),
        fun a => ?_, fun b => ?_⟩
      · simp only [π, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div, ← mul_sum, hq_sub,
          mul_div_cancel_right₀ _ ht_pos.ne']; ring
      · simp only [π, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div, ← sum_mul, hp_sub,
          mul_div_cancel_left₀ _ ht_pos.ne']; ring
    rw [← ht_eq]
    refine (wasserstein1_le_of_coupling hπ).trans ?_
    unfold transportCost
    have hr_pos : (0 : ℝ) < r := by positivity
    calc
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), π (a, b) * |(a.val : ℝ) / r - (b.val : ℝ) / r|
        = ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            ((p a - m a) * (q b - m b) / t) * |(a.val : ℝ) / r - (b.val : ℝ) / r| := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          dsimp only [π]; split_ifs with h
          · subst h; simp
          · simp
      _ ≤ ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ((p a - m a) * (q b - m b) / t) * 1 := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))) ht_nn)
          have ha0 : 0 ≤ (a.val : ℝ) / r := by positivity
          have ha1 : (a.val : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)
          have hb0 : 0 ≤ (b.val : ℝ) / r := by positivity
          have hb1 : (b.val : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ b.isLt)
          rw [abs_le]; constructor <;> linarith
      _ = t := by
          simp only [mul_one, ← sum_div, ← mul_sum, hq_sub, ← sum_mul, hp_sub]; exact mul_div_cancel_right₀ t ht_pos.ne'

/-- Explicit rounding coupling bound: `W₁(q, e) ≤ 2 E_q[g(U)] + |E_q[U] - 1/2|`. -/
private theorem wasserstein1_to_fairEndpoint_le {r : ℕ} (hr : 0 < r) {q : Fin (r + 1) → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    wasserstein1 r q (fairEndpointLaw r) ≤
      2 * (∑ a : Fin (r + 1), q a * ((a.val : ℝ) / r * (1 - (a.val : ℝ) / r))) +
      |∑ a : Fin (r + 1), q a * ((a.val : ℝ) / r) - 1 / 2| := by
  let μ : ℝ := ∑ a : Fin (r + 1), q a * ((a.val : ℝ) / r)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hμ0 : 0 ≤ μ := sum_nonneg fun a _ => mul_nonneg (hq0 a) (by positivity)
  have hμ1 : μ ≤ 1 := by
    calc
      μ ≤ ∑ a : Fin (r + 1), q a * 1 := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left ((div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)) (hq0 a)
      _ = 1 := by simp [hq1]
  let eμ : Fin (r + 1) → ℝ := fun b => if b.val = 0 then 1 - μ else if b.val = r then μ else 0
  have heμ0 (b : Fin (r + 1)) : 0 ≤ eμ b := by dsimp [eμ]; split_ifs <;> linarith
  have heμ1 : ∑ b : Fin (r + 1), eμ b = 1 := by
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : ∑ b : Fin (r + 1), eμ b = eμ ⟨0, Nat.succ_pos r⟩ + eμ ⟨r, Nat.lt_succ_self r⟩ := by
      rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
      · rw [sum_pair h0]
      · intro b _ hb
        simp only [mem_insert, mem_singleton, not_or] at hb
        have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
        have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
        dsimp [eμ]; rw [ite_eq_right hb0, ite_eq_right hbr]
    rw [hsum]; dsimp [eμ]; simp [hr.ne']
  have hfe0 (b : Fin (r + 1)) : 0 ≤ fairEndpointLaw r b := by dsimp [fairEndpointLaw]; split_ifs <;> norm_num
  have hfe1 : ∑ b : Fin (r + 1), fairEndpointLaw r b = 1 := by
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : ∑ b : Fin (r + 1), fairEndpointLaw r b =
        fairEndpointLaw r ⟨0, Nat.succ_pos r⟩ + fairEndpointLaw r ⟨r, Nat.lt_succ_self r⟩ := by
      rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
      · rw [sum_pair h0]
      · intro b _ hb
        simp only [mem_insert, mem_singleton, not_or] at hb
        have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
        have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
        simp [fairEndpointLaw, hb0, hbr]
    rw [hsum]; dsimp [fairEndpointLaw]; norm_num
  -- Explicit rounding coupling from `q` to `eμ`
  let π : Fin (r + 1) × Fin (r + 1) → ℝ := fun ab =>
    if ab.2.val = 0 then q ab.1 * (1 - (ab.1.val : ℝ) / r)
    else if ab.2.val = r then q ab.1 * ((ab.1.val : ℝ) / r)
    else 0
  have hπ : IsCoupling r q eμ π := by
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · dsimp [π]; split_ifs
      · exact mul_nonneg (hq0 a) (sub_nonneg.mpr ((div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)))
      · exact mul_nonneg (hq0 a) (by positivity)
      · exact le_rfl
    · have hsum : ∑ b : Fin (r + 1), π (a, b) = π (a, ⟨0, Nat.succ_pos r⟩) + π (a, ⟨r, Nat.lt_succ_self r⟩) := by
        rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
        · rw [sum_pair h0]
        · intro b _ hb
          simp only [mem_insert, mem_singleton, not_or] at hb
          have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
          have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
          dsimp [π]; rw [ite_eq_right hb0, ite_eq_right hbr]
      rw [hsum]; dsimp [π]; simp only [ite_true, hr.ne', ite_false]; ring
    · dsimp [π, eμ]; split_ifs with hb0 hbr
      · simp_rw [mul_sub, mul_one, sum_sub_distrib, hq1]; rfl
      · rfl
      · simp
  have hW1_qe : wasserstein1 r q eμ ≤ 2 * ∑ a : Fin (r + 1), q a * ((a.val : ℝ) / r * (1 - (a.val : ℝ) / r)) := by
    refine (wasserstein1_le_of_coupling hπ).trans_eq ?_
    unfold transportCost
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hsum : ∑ b : Fin (r + 1), π (a, b) * |(a.val : ℝ) / r - (b.val : ℝ) / r| =
        π (a, ⟨0, Nat.succ_pos r⟩) * |(a.val : ℝ) / r - 0 / r| +
        π (a, ⟨r, Nat.lt_succ_self r⟩) * |(a.val : ℝ) / r - (r : ℝ) / r| := by
      rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
      · rw [sum_pair h0]; simp
      · intro b _ hb
        simp only [mem_insert, mem_singleton, not_or] at hb
        have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
        have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
        dsimp [π]; rw [ite_eq_right hb0, ite_eq_right hbr, zero_mul]
    rw [hsum]; dsimp [π]; simp only [ite_true, hr.ne', ite_false, zero_div, sub_zero, div_self hr_pos.ne']
    have ha0 : 0 ≤ (a.val : ℝ) / r := by positivity
    have ha1 : (a.val : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)
    rw [abs_of_nonneg ha0, abs_of_nonpos (sub_nonpos.mpr ha1)]; ring
  have hW1_ee : wasserstein1 r eμ (fairEndpointLaw r) ≤ |μ - 1 / 2| := by
    refine (wasserstein1_le_tv hr heμ0 heμ1 hfe0 hfe1).trans_eq ?_
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : ∑ a : Fin (r + 1), |eμ a - fairEndpointLaw r a| =
        |eμ ⟨0, Nat.succ_pos r⟩ - fairEndpointLaw r ⟨0, Nat.succ_pos r⟩| +
        |eμ ⟨r, Nat.lt_succ_self r⟩ - fairEndpointLaw r ⟨r, Nat.lt_succ_self r⟩| := by
      rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
      · rw [sum_pair h0]
      · intro b _ hb
        simp only [mem_insert, mem_singleton, not_or] at hb
        have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
        have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
        dsimp [eμ, fairEndpointLaw]; rw [ite_eq_right hb0, ite_eq_right hbr, ite_eq_right (not_or.mpr ⟨hb0, hbr⟩), sub_self, abs_zero]
    rw [hsum]; dsimp [eμ, fairEndpointLaw]; simp only [ite_true, hr.ne', ite_false, or_true]
    rw [show 1 - μ - 1 / 2 = -(μ - 1 / 2) by ring, abs_neg]; ring
  exact (wasserstein1_triangle hq0 hq1 heμ0 heμ1 hfe0 hfe1).trans (add_le_add hW1_qe hW1_ee)

/-! ### Section 2: 1D monotone coupling & dual circle bound for `W₁` -/

/-- Cumulative distribution function `F_p(k) = ∑_{a < k} p(a)` for `k : ℕ` (`0 ≤ k ≤ r + 1`). -/
private def cdf (r : ℕ) (p : Fin (r + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ a : Fin (r + 1), if a.val < k then p a else 0

private theorem cdf_zero (r : ℕ) (p : Fin (r + 1) → ℝ) : cdf r p 0 = 0 := by
  simp [cdf]

private theorem cdf_top (r : ℕ) {p : Fin (r + 1) → ℝ} (hp1 : ∑ a, p a = 1) :
    cdf r p (r + 1) = 1 := by
  unfold cdf
  simp only [Fin.is_lt, ite_true, hp1]

private theorem cdf_succ (r : ℕ) (p : Fin (r + 1) → ℝ) (a : Fin (r + 1)) :
    cdf r p (a.val + 1) - cdf r p a.val = p a := by
  unfold cdf
  rw [← sum_sub_distrib]
  have hterm (x : Fin (r + 1)) :
      (if x.val < a.val + 1 then p x else 0) - (if x.val < a.val then p x else 0) =
        if x = a then p x else 0 := by
    by_cases hx : x = a
    · subst hx; simp
    · have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
      have hiff : x.val < a.val + 1 ↔ x.val < a.val := by omega
      simp [hx, hiff]
  simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]

private theorem cdf_mono (r : ℕ) {p : Fin (r + 1) → ℝ} (hp0 : ∀ a, 0 ≤ p a) :
    Monotone (cdf r p) := by
  intro i j hij
  refine sum_le_sum fun a _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact hp0 a
  · exact le_rfl

/-- Elementary interval-overlap identity: for `u₁ ≤ u₂` and `v₁ ≤ v₂`,
`max 0 (min u₂ v₂ - max u₁ v₁) = clamp u₁ u₂ v₂ - clamp u₁ u₂ v₁` where `clamp a b x = max a (min b x)`. -/
private theorem overlap_eq_clamp_sub {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    max 0 (min u₂ v₂ - max u₁ v₁) = max u₁ (min u₂ v₂) - max u₁ (min u₂ v₁) := by
  by_cases h1 : v₂ ≤ u₁
  · have hv1 : v₁ ≤ u₁ := hv.trans h1
    rw [min_eq_right (h1.trans hu), min_eq_right (hv1.trans hu), max_eq_left h1, max_eq_left hv1, sub_self,
      max_eq_left (by linarith [le_max_left u₁ v₁])]
  · push Not at h1
    by_cases h2 : u₂ ≤ v₁
    · have hv2 : u₂ ≤ v₂ := h2.trans hv
      rw [min_eq_left hv2, min_eq_left h2, max_eq_right hu, sub_self,
        max_eq_left (by linarith [le_max_right u₁ v₁])]
    · push Not at h2
      have hle : max u₁ v₁ ≤ min u₂ v₂ := max_le (le_min hu h1.le) (le_min h2.le hv)
      rw [max_eq_right (sub_nonneg.mpr hle)]
      have hl : max u₁ (min u₂ v₂) = min u₂ v₂ := max_eq_right (le_min hu h1.le)
      have hr : max u₁ (min u₂ v₁) = max u₁ v₁ := by rw [min_eq_right h2.le]
      rw [hl, hr]

/-- 1D CDF upper bound on `W₁` via the explicit monotone (quantile) coupling. -/
private theorem wasserstein1_le_cdf_l1 {r : ℕ} (hr : 0 < r) {p q : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    wasserstein1 r p q ≤ (1 / (r : ℝ)) * ∑ k : Fin r, |cdf r p (k.val + 1) - cdf r q (k.val + 1)| := by
  let π : Fin (r + 1) × Fin (r + 1) → ℝ := fun ab =>
    max 0 (min (cdf r p (ab.1.val + 1)) (cdf r q (ab.2.val + 1)) -
      max (cdf r p ab.1.val) (cdf r q ab.2.val))
  have hFp_mono := cdf_mono r hp0
  have hFq_mono := cdf_mono r hq0
  have hrow_sum (a : Fin (r + 1)) (k : ℕ) (hk : k ≤ r + 1) :
      (∑ b ∈ range k, max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) -
        max (cdf r p a.val) (cdf r q b))) =
      max (cdf r p a.val) (min (cdf r p (a.val + 1)) (cdf r q k)) - cdf r p a.val := by
    induction k with
    | zero =>
      simp only [sum_range_zero, cdf_zero]
      have ha0 : 0 ≤ cdf r p a.val := by rw [← cdf_zero r p]; exact hFp_mono (Nat.zero_le _)
      have ha1 : 0 ≤ cdf r p (a.val + 1) := by rw [← cdf_zero r p]; exact hFp_mono (Nat.zero_le _)
      rw [min_eq_right ha1, max_eq_left ha0, sub_self]
    | succ k ih =>
      rw [sum_range_succ, ih (by omega),
        overlap_eq_clamp_sub (hFp_mono (Nat.le_succ _)) (hFq_mono (Nat.le_succ _))]
      ring
  have hcol_sum (b : Fin (r + 1)) (k : ℕ) (hk : k ≤ r + 1) :
      (∑ a ∈ range k, max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) -
        max (cdf r p a) (cdf r q b.val))) =
      max (cdf r q b.val) (min (cdf r q (b.val + 1)) (cdf r p k)) - cdf r q b.val := by
    induction k with
    | zero =>
      simp only [sum_range_zero, cdf_zero]
      have hb0 : 0 ≤ cdf r q b.val := by rw [← cdf_zero r q]; exact hFq_mono (Nat.zero_le _)
      have hb1 : 0 ≤ cdf r q (b.val + 1) := by rw [← cdf_zero r q]; exact hFq_mono (Nat.zero_le _)
      rw [min_eq_right hb1, max_eq_left hb0, sub_self]
    | succ k ih =>
      rw [sum_range_succ, ih (by omega), min_comm (cdf r p (k + 1)), max_comm (cdf r p k),
        overlap_eq_clamp_sub (hFq_mono (Nat.le_succ _)) (hFp_mono (Nat.le_succ _))]
      ring
  have hπ : IsCoupling r p q π := by
    refine ⟨fun a b => le_max_left _ _, fun a => ?_, fun b => ?_⟩
    · dsimp [π]
      rw [Fin.sum_univ_eq_sum_range (fun b => max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) -
        max (cdf r p a.val) (cdf r q b))), hrow_sum a (r + 1) le_rfl, cdf_top r hq1]
      have ha1 : cdf r p (a.val + 1) ≤ 1 := by rw [← cdf_top r hp1]; exact hFp_mono (Nat.succ_le_of_lt a.isLt)
      rw [min_eq_left ha1, max_eq_right (hFp_mono (Nat.le_succ _)), cdf_succ]
    · dsimp [π]
      rw [Fin.sum_univ_eq_sum_range (fun a => max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) -
        max (cdf r p a) (cdf r q b.val))), hcol_sum b (r + 1) le_rfl, cdf_top r hp1]
      have hb1 : cdf r q (b.val + 1) ≤ 1 := by rw [← cdf_top r hq1]; exact hFq_mono (Nat.succ_le_of_lt b.isLt)
      rw [min_eq_left hb1, max_eq_right (hFq_mono (Nat.le_succ _)), cdf_succ]
  refine (wasserstein1_le_of_coupling hπ).trans_eq ?_
  unfold transportCost
  have hr_pos : (0 : ℝ) < r := by positivity
  -- Rewrite `|a/r - b/r| = (1/r) ∑_{k : Fin r} (1_{a ≤ k < b} + 1_{b ≤ k < a})`
  have habs_sum (a b : Fin (r + 1)) :
      |(a.val : ℝ) / r - (b.val : ℝ) / r| =
        (1 / (r : ℝ)) * ∑ k : Fin r,
          ((if a.val ≤ k.val ∧ k.val < b.val then (1 : ℝ) else 0) +
           (if b.val ≤ k.val ∧ k.val < a.val then (1 : ℝ) else 0)) := by
    rw [← sub_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, mul_comm, one_div]
    congr 1
    have hcount (x y : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hxy : x ≤ y) :
        (∑ k : Fin r, if x ≤ k.val ∧ k.val < y then (1 : ℝ) else 0) = (y : ℝ) - (x : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if x ≤ k ∧ k < y then (1 : ℝ) else 0),
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (range r).filter (fun k => x ≤ k ∧ k < y) = Finset.Ico x y := by
        ext k; simp only [mem_filter, mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico, Nat.cast_sub hxy]
    rcases le_total a.val b.val with h | h
    · have hzero : ∀ k : Fin r, ¬(b.val ≤ k.val ∧ k.val < a.val) := fun k hk => by omega
      simp_rw [ite_eq_right (hzero _), add_zero]
      rw [hcount a.val b.val (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring
    · have hzero : ∀ k : Fin r, ¬(a.val ≤ k.val ∧ k.val < b.val) := fun k hk => by omega
      simp_rw [ite_eq_right (hzero _), zero_add]
      rw [hcount b.val a.val (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ a.isLt) h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  simp_rw [habs_sum, ← mul_assoc, mul_comm (π _), mul_assoc, ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_add, sum_add_distrib]
  -- Evaluate `∑_{a ≤ k, b > k} π(a, b) = max 0 (F_p(k+1) - F_q(k+1))`
  have hpos_part :
      (∑ b : Fin (r + 1), ∑ a : Fin (r + 1), π (a, b) * (if a.val ≤ k.val ∧ k.val < b.val then (1 : ℝ) else 0)) =
        max 0 (cdf r p (k.val + 1) - cdf r q (k.val + 1)) := by
    rw [sum_comm]
    have hinner (a : Fin (r + 1)) :
        (∑ b : Fin (r + 1), π (a, b) * (if a.val ≤ k.val ∧ k.val < b.val then (1 : ℝ) else 0)) =
          if a.val ≤ k.val then
            (cdf r p (a.val + 1) - max (cdf r p a.val) (min (cdf r p (a.val + 1)) (cdf r q (k.val + 1))))
          else 0 := by
      by_cases ha : a.val ≤ k.val
      · rw [ite_eq_left ha]
        have hsub : (∑ b : Fin (r + 1), π (a, b) * (if a.val ≤ k.val ∧ k.val < b.val then (1 : ℝ) else 0)) =
            (∑ b : Fin (r + 1), π (a, b)) - ∑ b ∈ range (k.val + 1),
              max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b)) := by
          rw [Fin.sum_univ_eq_sum_range (fun b => max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) -
            max (cdf r p a.val) (cdf r q b)))]
          have h1 : (∑ b : Fin (r + 1), π (a, b) * (if a.val ≤ k.val ∧ k.val < b.val then (1 : ℝ) else 0)) =
              ∑ b ∈ range (r + 1), if k.val < b then
                max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b)) else 0 := by
            rw [Fin.sum_univ_eq_sum_range (fun b =>
              max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b)) *
                (if a.val ≤ k.val ∧ k.val < b then (1 : ℝ) else 0))]
            refine sum_congr rfl fun b _ => ?_
            by_cases hb : k.val < b
            · simp [ha, hb]
            · simp [ha, hb]
          rw [h1]
          have hsplit : (∑ b ∈ range (r + 1),
              max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b))) =
              (∑ b ∈ range (k.val + 1),
                max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b))) +
              (∑ b ∈ range (r + 1), if k.val < b then
                max 0 (min (cdf r p (a.val + 1)) (cdf r q (b + 1)) - max (cdf r p a.val) (cdf r q b)) else 0) := by
            have hle : k.val + 1 ≤ r + 1 := by omega
            rw [← sum_range_add_sum_Ico _ hle]
            congr 1
            rw [← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext b; simp only [Finset.mem_Ico, mem_filter, mem_range]; omega
          linarith
        rw [hsub, hπ.2.1 a, ← cdf_succ r p a, hrow_sum a (k.val + 1) (by omega)]; ring
      · rw [ite_eq_right ha]
        refine sum_eq_zero fun b _ => by simp [ha]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ k.val then
      cdf r p (a + 1) - max (cdf r p a) (min (cdf r p (a + 1)) (cdf r q (k.val + 1))) else 0)]
    have hfilt : (∑ a ∈ range (r + 1), if a ≤ k.val then
        cdf r p (a + 1) - max (cdf r p a) (min (cdf r p (a + 1)) (cdf r q (k.val + 1))) else 0) =
        ∑ a ∈ range (k.val + 1),
          (cdf r p (a + 1) - max (cdf r p a) (min (cdf r p (a + 1)) (cdf r q (k.val + 1)))) := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
    have htele (m : ℕ) :
        (∑ a ∈ range m, (cdf r p (a + 1) - max (cdf r p a) (min (cdf r p (a + 1)) (cdf r q (k.val + 1))))) =
          max 0 (cdf r p m - cdf r q (k.val + 1)) := by
      induction m with
      | zero =>
        simp only [sum_range_zero, cdf_zero, zero_sub]
        have hq0' : 0 ≤ cdf r q (k.val + 1) := by rw [← cdf_zero r q]; exact hFq_mono (Nat.zero_le _)
        rw [max_eq_left (by linarith)]
      | succ m ihm =>
        rw [sum_range_succ, ihm]
        have hm := hFp_mono (Nat.le_succ m)
        set u := cdf r p m
        set v := cdf r p (m + 1)
        set c := cdf r q (k.val + 1)
        rcases le_total c u with hcu | huc
        · rw [max_eq_right (sub_nonneg.mpr hcu), min_eq_right (hcu.trans hm), max_eq_left hcu,
            max_eq_right (sub_nonneg.mpr (hcu.trans hm))]; ring
        · rw [max_eq_left (sub_nonpos.mpr huc)]
          rcases le_total c v with hcv | hvc
          · rw [min_eq_right hcv, max_eq_right huc, max_eq_right (sub_nonneg.mpr hcv)]; ring
          · rw [min_eq_left hvc, max_eq_right hm, max_eq_left (sub_nonpos.mpr hvc)]; ring
    exact htele (k.val + 1)
  -- Symmetrically `∑_{b ≤ k, a > k} π(a, b) = max 0 (F_q(k+1) - F_p(k+1))`
  have hneg_part :
      (∑ b : Fin (r + 1), ∑ a : Fin (r + 1), π (a, b) * (if b.val ≤ k.val ∧ k.val < a.val then (1 : ℝ) else 0)) =
        max 0 (cdf r q (k.val + 1) - cdf r p (k.val + 1)) := by
    have hinner (b : Fin (r + 1)) :
        (∑ a : Fin (r + 1), π (a, b) * (if b.val ≤ k.val ∧ k.val < a.val then (1 : ℝ) else 0)) =
          if b.val ≤ k.val then
            (cdf r q (b.val + 1) - max (cdf r q b.val) (min (cdf r q (b.val + 1)) (cdf r p (k.val + 1))))
          else 0 := by
      by_cases hb : b.val ≤ k.val
      · rw [ite_eq_left hb]
        have hsub : (∑ a : Fin (r + 1), π (a, b) * (if b.val ≤ k.val ∧ k.val < a.val then (1 : ℝ) else 0)) =
            (∑ a : Fin (r + 1), π (a, b)) - ∑ a ∈ range (k.val + 1),
              max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val)) := by
          rw [Fin.sum_univ_eq_sum_range (fun a => max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) -
            max (cdf r p a) (cdf r q b.val)))]
          have h1 : (∑ a : Fin (r + 1), π (a, b) * (if b.val ≤ k.val ∧ k.val < a.val then (1 : ℝ) else 0)) =
              ∑ a ∈ range (r + 1), if k.val < a then
                max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val)) else 0 := by
            rw [Fin.sum_univ_eq_sum_range (fun a =>
              max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val)) *
                (if b.val ≤ k.val ∧ k.val < a then (1 : ℝ) else 0))]
            refine sum_congr rfl fun a _ => ?_
            by_cases ha : k.val < a
            · simp [hb, ha]
            · simp [hb, ha]
          rw [h1]
          have hsplit : (∑ a ∈ range (r + 1),
              max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val))) =
              (∑ a ∈ range (k.val + 1),
                max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val))) +
              (∑ a ∈ range (r + 1), if k.val < a then
                max 0 (min (cdf r p (a + 1)) (cdf r q (b.val + 1)) - max (cdf r p a) (cdf r q b.val)) else 0) := by
            have hle : k.val + 1 ≤ r + 1 := by omega
            rw [← sum_range_add_sum_Ico _ hle]
            congr 1
            rw [← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext a; simp only [Finset.mem_Ico, mem_filter, mem_range]; omega
          linarith
        rw [hsub, hπ.2.2 b, ← cdf_succ r q b, hcol_sum b (k.val + 1) (by omega)]; ring
      · rw [ite_eq_right hb]
        refine sum_eq_zero fun a _ => by simp [hb]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun b => if b ≤ k.val then
      cdf r q (b + 1) - max (cdf r q b) (min (cdf r q (b + 1)) (cdf r p (k.val + 1))) else 0)]
    have hfilt : (∑ b ∈ range (r + 1), if b ≤ k.val then
        cdf r q (b + 1) - max (cdf r q b) (min (cdf r q (b + 1)) (cdf r p (k.val + 1))) else 0) =
        ∑ b ∈ range (k.val + 1),
          (cdf r q (b + 1) - max (cdf r q b) (min (cdf r q (b + 1)) (cdf r p (k.val + 1)))) := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
    have htele (m : ℕ) :
        (∑ b ∈ range m, (cdf r q (b + 1) - max (cdf r q b) (min (cdf r q (b + 1)) (cdf r p (k.val + 1))))) =
          max 0 (cdf r q m - cdf r p (k.val + 1)) := by
      induction m with
      | zero =>
        simp only [sum_range_zero, cdf_zero, zero_sub]
        have hp0' : 0 ≤ cdf r p (k.val + 1) := by rw [← cdf_zero r p]; exact hFp_mono (Nat.zero_le _)
        rw [max_eq_left (by linarith)]
      | succ m ihm =>
        rw [sum_range_succ, ihm]
        have hm := hFq_mono (Nat.le_succ m)
        set u := cdf r q m
        set v := cdf r q (m + 1)
        set c := cdf r p (k.val + 1)
        rcases le_total c u with hcu | huc
        · rw [max_eq_right (sub_nonneg.mpr hcu), min_eq_right (hcu.trans hm), max_eq_left hcu,
            max_eq_right (sub_nonneg.mpr (hcu.trans hm))]; ring
        · rw [max_eq_left (sub_nonpos.mpr huc)]
          rcases le_total c v with hcv | hvc
          · rw [min_eq_right hcv, max_eq_right huc, max_eq_right (sub_nonneg.mpr hcv)]; ring
          · rw [min_eq_left hvc, max_eq_right hm, max_eq_left (sub_nonpos.mpr hvc)]; ring
    exact htele (k.val + 1)
  rw [hpos_part, hneg_part]
  set d := cdf r p (k.val + 1) - cdf r q (k.val + 1)
  rw [show cdf r q (k.val + 1) - cdf r p (k.val + 1) = -d by ring]
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right hd, max_eq_left (by linarith), abs_of_nonneg hd, add_zero]
  · rw [max_eq_left hd, max_eq_right (by linarith), abs_of_nonpos hd, zero_add]

/-- Circle-dual decomposition of `W₁(p, q)`:
there exists a circle test function `g : ZMod r → ℝ` with `g 0 = 0` and
`|g(x + y) - g(x)| ≤ 2 * min(y/r, 1 - y/r)` such that
`W₁(p, q) ≤ |∑ a, (p a - q a) * g (a.val : ZMod r)| + |E_p[U] - E_q[U]|`. -/
private theorem wasserstein1_le_circle_dual {r : ℕ} [NeZero r] (hr : 0 < r) {p q : Fin (r + 1) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∃ g : ZMod r → ℝ, g 0 = 0 ∧ (∀ x : ZMod r, |g x| ≤ 1) ∧
      (∀ (x : ZMod r) (y : Fin (r + 1)),
        |g (x + (y.val : ZMod r)) - g x| ≤ 2 * min ((y.val : ℝ) / r) (1 - (y.val : ℝ) / r)) ∧
      wasserstein1 r p q ≤
        |∑ a : Fin (r + 1), (p a - q a) * g (a.val : ZMod r)| +
        |∑ a : Fin (r + 1), (p a - q a) * ((a.val : ℝ) / r)| := by
  let sgn (k : ℕ) : ℝ := if cdf r p (k + 1) ≤ cdf r q (k + 1) then 1 else -1
  let f (j : ℕ) : ℝ := (1 / (r : ℝ)) * ∑ k ∈ range j, sgn k
  have hf_lip (a b : ℕ) : |f a - f b| ≤ |(a : ℝ) - (b : ℝ)| / r := by
    have hr_pos : (0 : ℝ) < r := by positivity
    have hstep (u v : ℕ) (huv : u ≤ v) : |f v - f u| ≤ ((v : ℝ) - (u : ℝ)) / r := by
      dsimp only [f]
      rw [← mul_sub, ← sum_Ico_eq_sub _ huv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r)]
      calc
        (1 / (r : ℝ)) * |∑ k ∈ Finset.Ico u v, sgn k|
          ≤ (1 / (r : ℝ)) * ∑ k ∈ Finset.Ico u v, |sgn k| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ = (1 / (r : ℝ)) * ∑ _k ∈ Finset.Ico u v, (1 : ℝ) := by
            congr 1; refine sum_congr rfl fun k _ => by dsimp [sgn]; split_ifs <;> norm_num
        _ = ((v : ℝ) - (u : ℝ)) / r := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub huv]; ring
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
      exact hstep a b h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact hstep b a h
  -- Abel summation: `∑_a (p a - q a) f a = (1/r) ∑_{k : Fin r} |F_p(k+1) - F_q(k+1)|`
  have habel : (∑ a : Fin (r + 1), (p a - q a) * f a.val) =
      (1 / (r : ℝ)) * ∑ k : Fin r, |cdf r p (k.val + 1) - cdf r q (k.val + 1)| := by
    dsimp only [f]
    simp_rw [← mul_assoc, mul_comm (p _ - q _), mul_assoc, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => |cdf r p (k + 1) - cdf r q (k + 1)|)]
    have hswap : (∑ a : Fin (r + 1), ∑ k ∈ range a.val, (p a - q a) * sgn k) =
        ∑ k ∈ range r, (∑ a : Fin (r + 1), if k < a.val then (p a - q a) else 0) * sgn k := by
      have hpad (a : Fin (r + 1)) : (∑ k ∈ range a.val, (p a - q a) * sgn k) =
          ∑ k ∈ range r, if k < a.val then (p a - q a) * sgn k else 0 := by
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [mem_filter, mem_range]; have := a.isLt; omega
      simp_rw [hpad]; rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [hswap]
    refine sum_congr rfl fun k hk => ?_
    have htail : (∑ a : Fin (r + 1), if k < a.val then (p a - q a) else 0) =
        cdf r q (k + 1) - cdf r p (k + 1) := by
      have h1 (x : Fin (r + 1) → ℝ) (hx1 : ∑ a, x a = 1) :
          (∑ a : Fin (r + 1), if k < a.val then x a else 0) = 1 - cdf r x (k + 1) := by
        unfold cdf
        have hsum : (∑ a : Fin (r + 1), if k < a.val then x a else 0) +
            (∑ a : Fin (r + 1), if a.val < k + 1 then x a else 0) = ∑ a : Fin (r + 1), x a := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
          by_cases h : k < a.val
          · have h' : ¬(a.val < k + 1) := by omega
            simp [h, h']
          · have h' : a.val < k + 1 := by omega
            simp [h, h']
        linarith
      have hsub : (∑ a : Fin (r + 1), if k < a.val then (p a - q a) else 0) =
          (∑ a : Fin (r + 1), if k < a.val then p a else 0) -
          (∑ a : Fin (r + 1), if k < a.val then q a else 0) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [hsub, h1 p hp1, h1 q hq1]; ring
    rw [htail]; dsimp only [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [mul_neg_one, neg_sub, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  -- Define the periodicized 2-Lipschitz function `g0(j) = f(j) - f(r) * (j / r)` on `0 ≤ j ≤ r`
  let g0 (j : ℕ) : ℝ := f j - f r * ((j : ℝ) / r)
  have hg0_zero : g0 0 = 0 := by simp [g0, f]
  have hg0_top : g0 r = 0 := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    dsimp [g0]; rw [div_self hr0, mul_one, sub_self]
  have hfr_le : |f r| ≤ 1 := by
    have h := hf_lip r 0
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), div_self hr0] at h
    exact h
  have hg0_lip (a b : ℕ) : |g0 a - g0 b| ≤ 2 * (|(a : ℝ) - (b : ℝ)| / r) := by
    have h1 : g0 a - g0 b = (f a - f b) - f r * (((a : ℝ) - (b : ℝ)) / r) := by dsimp [g0]; ring
    rw [h1]
    have h2 := abs_sub (f a - f b) (f r * (((a : ℝ) - (b : ℝ)) / r))
    have h3 : |f r * (((a : ℝ) - (b : ℝ)) / r)| ≤ |(a : ℝ) - (b : ℝ)| / r := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r)]
      exact mul_le_of_le_one_left (by positivity) hfr_le
    linarith [hf_lip a b]
  let g : ZMod r → ℝ := fun x => g0 x.val
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · dsimp [g]; rw [ZMod.val_zero, hg0_zero]
  · intro x
    have hlt := ZMod.val_lt x
    have h1 : |g x| ≤ 2 * ((x.val : ℝ) / r) := by
      have h := hg0_lip x.val 0
      rw [hg0_zero, sub_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x.val)] at h
      exact h
    have h2 : |g x| ≤ 2 * (((r : ℝ) - (x.val : ℝ)) / r) := by
      have h := hg0_lip x.val r
      have hle : (x.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlt.le
      rw [hg0_top, sub_zero, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h
      exact h
    have hr_pos : (0 : ℝ) < r := by positivity
    have hsum : 2 * ((x.val : ℝ) / r) + 2 * (((r : ℝ) - (x.val : ℝ)) / r) = 2 := by
      field_simp [hr_pos.ne']; ring
    linarith
  · intro x y
    have hr_pos : (0 : ℝ) < r := by positivity
    have hxm : x.val < r := ZMod.val_lt x
    have hy_le : y.val ≤ r := Nat.le_of_lt_succ y.isLt
    by_cases hyr : y.val = r
    · have h0 : (y.val : ZMod r) = 0 := by rw [hyr, ZMod.natCast_self]
      rw [h0, add_zero, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (le_min (by positivity) (sub_nonneg.mpr ((div_le_one hr_pos).mpr (by exact_mod_cast hy_le))))
    · have hy_lt : y.val < r := lt_of_le_of_ne hy_le hyr
      have hval_add : (x + (y.val : ZMod r)).val =
          if x.val + y.val < r then x.val + y.val else x.val + y.val - r := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt hy_lt]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      -- First bound by `2 * (y / r)`
      have hb1 : |g (x + (y.val : ZMod r)) - g x| ≤ 2 * ((y.val : ℝ) / r) := by
        dsimp [g]; rw [hval_add]
        split_ifs with hlt
        · have h := hg0_lip (x.val + y.val) x.val
          rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y.val)] at h; exact h
        · have hsub : g0 (x.val + y.val - r) - g0 x.val =
              (g0 (x.val + y.val - r) - g0 0) + (g0 r - g0 x.val) := by rw [hg0_zero, hg0_top]; ring
          rw [hsub]
          have h1 := hg0_lip (x.val + y.val - r) 0
          have h2 := hg0_lip r x.val
          rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), Nat.cast_sub (by omega), Nat.cast_add] at h1
          have hle_xr : (x.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hxm.le
          rw [abs_of_nonneg (sub_nonneg.mpr hle_xr)] at h2
          have hadd : 2 * (((x.val : ℝ) + (y.val : ℝ) - (r : ℝ)) / r) + 2 * (((r : ℝ) - (x.val : ℝ)) / r) =
              2 * ((y.val : ℝ) / r) := by field_simp [hr_pos.ne']; ring
          linarith [abs_add_le (g0 (x.val + y.val - r) - g0 0) (g0 r - g0 x.val)]
      -- Second bound by `2 * (1 - y / r)`
      have hb2 : |g (x + (y.val : ZMod r)) - g x| ≤ 2 * (1 - (y.val : ℝ) / r) := by
        dsimp [g]; rw [hval_add]
        split_ifs with hlt
        · have hsub : g0 (x.val + y.val) - g0 x.val =
              (g0 (x.val + y.val) - g0 r) + (g0 0 - g0 x.val) := by rw [hg0_zero, hg0_top]; ring
          rw [hsub]
          have h1 := hg0_lip (x.val + y.val) r
          have h2 := hg0_lip 0 x.val
          have hle_xy : (x.val : ℝ) + (y.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlt.le
          rw [Nat.cast_add, abs_of_nonpos (sub_nonpos.mpr hle_xy), neg_sub] at h1
          rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h2
          have hadd : 2 * (((r : ℝ) - ((x.val : ℝ) + (y.val : ℝ))) / r) + 2 * ((x.val : ℝ) / r) =
              2 * (1 - (y.val : ℝ) / r) := by field_simp [hr_pos.ne']; ring
          linarith [abs_add_le (g0 (x.val + y.val) - g0 r) (g0 0 - g0 x.val)]
        · have h := hg0_lip (x.val + y.val - r) x.val
          have hle_yr : (y.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hy_le
          rw [Nat.cast_sub (by omega), Nat.cast_add,
            show (x.val : ℝ) + (y.val : ℝ) - (r : ℝ) - (x.val : ℝ) = -((r : ℝ) - (y.val : ℝ)) by ring,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr hle_yr)] at h
          have heq : 2 * (((r : ℝ) - (y.val : ℝ)) / r) = 2 * (1 - (y.val : ℝ) / r) := by
            field_simp [hr_pos.ne']
          linarith
      exact le_min hb1 hb2 |>.trans_eq (by rw [mul_min_of_nonneg _ _ (by norm_num)])
  · refine (wasserstein1_le_cdf_l1 hr hp0 hp1 hq0 hq1).trans ?_
    rw [← habel]
    have hsplit : (∑ a : Fin (r + 1), (p a - q a) * f a.val) =
        (∑ a : Fin (r + 1), (p a - q a) * g (a.val : ZMod r)) +
        f r * (∑ a : Fin (r + 1), (p a - q a) * ((a.val : ℝ) / r)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      have hga : g (a.val : ZMod r) = g0 a.val := by
        dsimp [g]
        by_cases har : a.val = r
        · rw [har, ZMod.natCast_self, ZMod.val_zero, hg0_zero, hg0_top]
        · rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega)]
      rw [hga]; dsimp only [g0]; ring
    rw [hsplit]
    calc
      _ ≤ |∑ a : Fin (r + 1), (p a - q a) * g (a.val : ZMod r)| +
          |f r * ∑ a : Fin (r + 1), (p a - q a) * ((a.val : ℝ) / r)| :=
        (le_abs_self _).trans (abs_add_le _ _)
      _ ≤ |∑ a : Fin (r + 1), (p a - q a) * g (a.val : ZMod r)| +
          |∑ a : Fin (r + 1), (p a - q a) * ((a.val : ℝ) / r)| := by
        rw [abs_mul]
        have h := mul_le_of_le_one_left (abs_nonneg (∑ a : Fin (r + 1), (p a - q a) * ((a.val : ℝ) / r))) hfr_le
        linarith

/-! ### Section 3: Helper bounds for Theorem 1.2 -/

/-- Exact uniform-grid average of `g(j/r) = (j/r)(1 - j/r)` equals `targetER r = (1 - 1/r²)/6`. -/
private theorem uniform_interiorMoment_avg {r : ℕ} (hr : 1 ≤ r) :
    (1 / (r : ℝ)) * ∑ j : Fin r, interiorMoment ((j.val : ℝ) / r) = targetER r := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsum_j (m : ℕ) : (∑ k ∈ range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum_j2 (m : ℕ) : (∑ k ∈ range m, (k : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k => interiorMoment ((k : ℝ) / r))]
  have hexp : (∑ k ∈ range r, interiorMoment ((k : ℝ) / r)) =
      (1 / (r : ℝ)) * (∑ k ∈ range r, (k : ℝ)) - (1 / (r : ℝ) ^ 2) * (∑ k ∈ range r, (k : ℝ) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => by unfold interiorMoment; field_simp [hr_pos.ne']
  rw [hexp, hsum_j r, hsum_j2 r]
  unfold targetER; field_simp [hr_pos.ne']; ring

/-- Total residue moment of `P` is within `(1/2) δ` of `targetER r`. -/
private theorem residueMoment_prod_sub_targetER_le {m r : ℕ} (hr : 1 ≤ r)
    {P : ℝ[X]} (hP : IsLaw ((m + 1) * r) P) :
    |residueMoment r P - targetER r| ≤
      (1 / 2 : ℝ) * totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r) := by
  have hr' : 0 < r := by omega
  have hrm : residueMoment r P = ∑ j : Fin r, rowMass (gridRows (m + 1) r P) j * interiorMoment ((j.val : ℝ) / r) := by
    unfold residueMoment
    rw [polynomialScore_range _ hP.degree_le]
    have hgrid : ∀ j : Fin r, rowMass (gridRows (m + 1) r P) j =
        ∑ k : Fin (m + 2), P.coeff (k.val * r + j.val) := fun _ => rfl
    simp_rw [hgrid, sum_mul]
    rw [sum_comm]
    -- Reindex `(k, j) ↦ k * r + j`
    have hsplit : (∑ s ∈ range ((m + 1) * r + 1), P.coeff s * interiorMoment (scaledResidue r s)) =
        ∑ k : Fin (m + 2), ∑ j : Fin r, P.coeff (k.val * r + j.val) * interiorMoment ((j.val : ℝ) / r) := by
      have hpad : (∑ s ∈ range ((m + 1) * r + 1), P.coeff s * interiorMoment (scaledResidue r s)) =
          ∑ s ∈ range ((m + 2) * r), P.coeff s * interiorMoment (scaledResidue r s) := by
        refine sum_subset (range_mono (by nlinarith)) fun s hs hnot => ?_
        rw [mem_range] at hs hnot
        rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt (by omega)), zero_mul]
      rw [hpad, ← Fin.sum_univ_eq_sum_range (fun s => P.coeff s * interiorMoment (scaledResidue r s))]
      let e : Fin (m + 2) × Fin r ≃ Fin ((m + 2) * r) := finProdFinEquiv
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun kj => ?_).symm
      have hev : (e kj).val = kj.1.val * r + kj.2.val := by simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring
      rw [hev]
      congr 2
      unfold scaledResidue
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt kj.2.isLt]
    exact hsplit
  rw [hrm, ← uniform_interiorMoment_avg hr, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j : Fin r, |rowMass (gridRows (m + 1) r P) j * interiorMoment ((j.val : ℝ) / r) -
        1 / (r : ℝ) * interiorMoment ((j.val : ℝ) / r)|
      = ∑ j : Fin r, |rowMass (gridRows (m + 1) r P) j - uniformMass r j| * interiorMoment ((j.val : ℝ) / r) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (interiorMoment_nonneg (by positivity)
          ((div_le_one (by positivity : (0 : ℝ) < r)).mpr (by exact_mod_cast j.isLt.le)))]
        rfl
    _ ≤ ∑ j : Fin r, |rowMass (gridRows (m + 1) r P) j - uniformMass r j| * (1 / 4 : ℝ) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        unfold interiorMoment; nlinarith [sq_nonneg ((j.val : ℝ) / r - 1 / 2)]
    _ = (1 / 2 : ℝ) * totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r) := by
        unfold totalVariation; rw [← sum_mul]; ring

/-- Circle perturbation bound for a product of laws:
`|E[g(X_{i*} mod r)] - E[g(S mod r)]| ≤ 2 ∑_{j ≠ i*} E[min(U_j, 1 - U_j)]`. -/
private theorem circle_test_prod_diff_le {n r : ℕ} [NeZero r]
    (p : Fin n → ℝ[X]) (hp : ∀ i, IsLaw r (p i)) (iStar : Fin n)
    (g : ZMod r → ℝ)
    (hg : ∀ (x : ZMod r) (y : Fin (r + 1)),
      |g (x + (y.val : ZMod r)) - g x| ≤ 2 * min ((y.val : ℝ) / r) (1 - (y.val : ℝ) / r)) :
    |polynomialScore (fun s => g (s : ZMod r)) (p iStar) -
      polynomialScore (fun s => g (s : ZMod r)) (∏ i, p i)| ≤
      2 * ∑ j ∈ univ.erase iStar,
        polynomialScore (fun s => min ((s : ℝ) / r) (1 - (s : ℝ) / r)) (p j) := by
  have hsingle {a : ℕ} {P Q : ℝ[X]} (hP : IsLaw a P) (hQ : IsLaw r Q) :
      |polynomialScore (fun s => g (s : ZMod r)) P -
        polynomialScore (fun s => g (s : ZMod r)) (P * Q)| ≤
        2 * polynomialScore (fun s => min ((s : ℝ) / r) (1 - (s : ℝ) / r)) Q := by
    have hmul : polynomialScore (fun s => g (s : ZMod r)) (P * Q) =
        ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1), P.coeff u * Q.coeff v * g (((u + v : ℕ) : ZMod r)) := by
      have hPQ : IsLaw (a + r) (P * Q) := hP.mul hQ
      rw [polynomialScore_range _ hPQ.degree_le]
      have hcoeff (s : ℕ) : (P * Q).coeff s = ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1),
          if u + v = s then P.coeff u * Q.coeff v else 0 := by
        rw [coeff_mul]
        have h1 : (∑ x ∈ Finset.antidiagonal s, P.coeff x.1 * Q.coeff x.2) =
            ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1), if u + v = s then P.coeff u * Q.coeff v else 0 := by
          trans (∑ x ∈ (range (a + 1) ×ˢ range (r + 1)).filter (fun x : ℕ × ℕ => x.1 + x.2 = s),
              P.coeff x.1 * Q.coeff x.2)
          · refine (sum_subset ?_ ?_).symm
            · intro x hx; rw [mem_filter] at hx; exact Finset.mem_antidiagonal.mpr hx.2
            · intro x hx hnot
              rw [Finset.mem_antidiagonal] at hx
              rw [mem_filter, mem_product, mem_range, mem_range] at hnot
              by_cases h1 : a < x.1
              · rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt h1), zero_mul]
              · have h2 : r < x.2 := by omega
                rw [coeff_eq_zero_of_natDegree_lt (hQ.degree_le.trans_lt h2), mul_zero]
          · rw [sum_filter, sum_product]
        exact h1
      simp_rw [hcoeff, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      have huv : u + v ∈ range (a + r + 1) := by rw [mem_range] at hu hv ⊢; omega
      have hterm (s : ℕ) : (if u + v = s then P.coeff u * Q.coeff v else 0) * g (s : ZMod r) =
          if u + v = s then P.coeff u * Q.coeff v * g (s : ZMod r) else 0 := by split_ifs <;> ring
      simp_rw [hterm, sum_ite_eq, ite_eq_left huv]
    have hP_eq : polynomialScore (fun s => g (s : ZMod r)) P =
        ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1), P.coeff u * Q.coeff v * g (u : ZMod r) := by
      rw [polynomialScore_range _ hP.degree_le]
      refine sum_congr rfl fun u _ => ?_
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hQ.sum_coeff, one_mul]
    rw [hP_eq, hmul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ u ∈ range (a + 1), |∑ v ∈ range (r + 1), P.coeff u * Q.coeff v * g (u : ZMod r) -
          ∑ v ∈ range (r + 1), P.coeff u * Q.coeff v * g (((u + v : ℕ) : ZMod r))|
        ≤ ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1),
            P.coeff u * Q.coeff v * |g (u : ZMod r) - g (((u + v : ℕ) : ZMod r))| := by
          refine sum_le_sum fun u _ => ?_
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hP.nonneg u) (hQ.nonneg v))]
      _ ≤ ∑ u ∈ range (a + 1), ∑ v ∈ range (r + 1),
            P.coeff u * Q.coeff v * (2 * min ((v : ℝ) / r) (1 - (v : ℝ) / r)) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hP.nonneg u) (hQ.nonneg v))
          rw [abs_sub_comm, Nat.cast_add]
          exact hg (u : ZMod r) ⟨v, mem_range.mp hv⟩
      _ = 2 * polynomialScore (fun s => min ((s : ℝ) / r) (1 - (s : ℝ) / r)) Q := by
          rw [polynomialScore_range _ hQ.degree_le, mul_sum, sum_comm]
          refine sum_congr rfl fun v _ => ?_
          simp_rw [mul_assoc, ← sum_mul, hP.sum_coeff, one_mul]; ring
  -- Now induct over `s : Finset (Fin n)` disjoint from `iStar`
  have hprod_split : ∏ i : Fin n, p i = p iStar * ∏ j ∈ univ.erase iStar, p j := by
    rw [← mul_prod_erase univ p (mem_univ iStar)]
  rw [hprod_split]
  have hind (s : Finset (Fin n)) :
      |polynomialScore (fun k => g (k : ZMod r)) (p iStar) -
        polynomialScore (fun k => g (k : ZMod r)) (p iStar * ∏ j ∈ s, p j)| ≤
        2 * ∑ j ∈ s, polynomialScore (fun k => min ((k : ℝ) / r) (1 - (k : ℝ) / r)) (p j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj, ← mul_assoc, sum_insert hj, mul_add]
      have hlaw_s : IsLaw (r + s.card * r) (p iStar * ∏ x ∈ s, p x) := by
        have h1 : IsLaw (s.card * r) (∏ x ∈ s, p x) := by
          simpa using IsLaw.prod (s := s) (fun x _ => hp x)
        exact (hp iStar).mul h1
      have hstep := hsingle hlaw_s (hp j)
      have htri := abs_add_le
        (polynomialScore (fun k => g (k : ZMod r)) (p iStar) -
          polynomialScore (fun k => g (k : ZMod r)) (p iStar * ∏ x ∈ s, p x))
        (polynomialScore (fun k => g (k : ZMod r)) (p iStar * ∏ x ∈ s, p x) -
          polynomialScore (fun k => g (k : ZMod r)) ((p iStar * ∏ x ∈ s, p x) * p j))
      rw [sub_add_sub_cancel] at htri
      have hmul_eq : p iStar * (p j * ∏ x ∈ s, p x) = (p iStar * ∏ x ∈ s, p x) * p j := by ring
      rw [show p iStar * p j * ∏ x ∈ s, p x = (p iStar * ∏ x ∈ s, p x) * p j by ring]
      linarith
  exact hind (univ.erase iStar)

/-- Total variation between `uniformLift r` and `shannonDistinguished n r` is `O(1/n)` for `n ≥ 1000`. -/
private theorem tv_uniformLift_shannonDistinguished_le {n r : ℕ} (hn : 1000 ≤ n) (hr : 2 ≤ r) :
    (1 / 2 : ℝ) * ∑ k : Fin (r + 1), |uniformLift r k - shannonDistinguished n r k| ≤ 50000 / (n : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  let a : ℝ := Real.exp (binEntropy n)
  let b : ℝ := Real.exp (binEntropy (n - 1))
  let Z : ℝ := shannonZ n r
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hZ_eq : Z = a + ((r : ℝ) - 1) * b := by
    dsimp [Z, a, b, shannonZ]
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have hZ_pos : 0 < Z := by
    rw [hZ_eq]; exact add_pos_of_pos_of_nonneg ha_pos (mul_nonneg (by linarith) hb_pos.le)
  -- Sum of `|uniformLift - shannonDistinguished|` splits into endpoints `{0, r}` and interior `{1, ..., r-1}`
  have hsum_eq : ∑ k : Fin (r + 1), |uniformLift r k - shannonDistinguished n r k| =
      |1 / (r : ℝ) - a / Z| + ((r : ℝ) - 1) * |1 / (r : ℝ) - b / Z| := by
    have h0r : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    let S : Finset (Fin (r + 1)) := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}
    rw [← sum_add_sum_compl S]
    have hS : ∑ k ∈ S, |uniformLift r k - shannonDistinguished n r k| = |1 / (r : ℝ) - a / Z| := by
      rw [sum_pair h0r]
      dsimp [uniformLift, shannonDistinguished, a, Z]
      simp only [ite_true, or_true]
      have h2 : 1 / (2 * (r : ℝ)) - Real.exp (binEntropy n) / (2 * shannonZ n r) =
          (1 / 2 : ℝ) * (1 / (r : ℝ) - Real.exp (binEntropy n) / shannonZ n r) := by ring
      rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have hSc : ∑ k ∈ Sᶜ, |uniformLift r k - shannonDistinguished n r k| =
        ((r : ℝ) - 1) * |1 / (r : ℝ) - b / Z| := by
      have hterm : ∀ k ∈ Sᶜ, |uniformLift r k - shannonDistinguished n r k| = |1 / (r : ℝ) - b / Z| := by
        intro k hk
        simp only [S, mem_compl, mem_insert, mem_singleton, not_or] at hk
        have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have hkr : k.val ≠ r := fun h => hk.2 (Fin.ext h)
        dsimp [uniformLift, shannonDistinguished, b, Z]
        rw [ite_eq_right (not_or.mpr ⟨hk0, hkr⟩), ite_eq_right (not_or.mpr ⟨hk0, hkr⟩)]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hcard : Sᶜ.card = r - 1 := by
        rw [card_compl, card_pair h0r, Fintype.card_fin]; omega
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hS, hSc]
  have htv_eq : (1 / 2 : ℝ) * ∑ k : Fin (r + 1), |uniformLift r k - shannonDistinguished n r k| =
      (((r : ℝ) - 1) / (r : ℝ)) * (|a - b| / Z) := by
    rw [hsum_eq]
    have h1 : 1 / (r : ℝ) - a / Z = (((r : ℝ) - 1) * (b - a)) / ((r : ℝ) * Z) := by
      field_simp [hr_pos.ne', hZ_pos.ne']; rw [hZ_eq]; ring
    have h2 : 1 / (r : ℝ) - b / Z = (a - b) / ((r : ℝ) * Z) := by
      field_simp [hr_pos.ne', hZ_pos.ne']; rw [hZ_eq]; ring
    have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
    rw [h1, h2, abs_div, abs_div, abs_mul, abs_of_nonneg hr1_nn, abs_of_pos (mul_pos hr_pos hZ_pos),
      abs_sub_comm b a]
    ring
  rw [htv_eq]
  have hratio : |a - b| / Z ≤ |Real.exp (binEntropy n - binEntropy (n - 1)) - 1| := by
    have h1 : |a - b| / Z = |Real.exp (binEntropy n - binEntropy (n - 1)) - 1| /
        (Real.exp (binEntropy n - binEntropy (n - 1)) + ((r : ℝ) - 1)) := by
      have hexp : Real.exp (binEntropy n - binEntropy (n - 1)) = a / b := Real.exp_sub _ _
      rw [hexp, hZ_eq]
      have hnum : |a / b - 1| = |a - b| / b := by
        rw [show a / b - 1 = (a - b) / b by field_simp [hb_pos.ne'], abs_div, abs_of_pos hb_pos]
      rw [hnum]; field_simp [hb_pos.ne', hZ_pos.ne']
    rw [h1]
    have hden : 1 ≤ Real.exp (binEntropy n - binEntropy (n - 1)) + ((r : ℝ) - 1) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith [Real.exp_pos (binEntropy n - binEntropy (n - 1))]
    exact div_le_self (abs_nonneg _) hden
  have hexp_le : |Real.exp (binEntropy n - binEntropy (n - 1)) - 1| ≤ 50000 / (n : ℝ) := by
    have hn_ge : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    set x := binEntropy n - binEntropy (n - 1)
    have hx_tight : |x| ≤ 32 / (n : ℝ) := by
      have h1 := fair_binomial_entropy_asymptotic n (by omega)
      have h2 := fair_binomial_entropy_asymptotic (n - 1) (by omega)
      have hg_diff : |gaussianEntropy n - gaussianEntropy (n - 1)| ≤ 1 / (n : ℝ) := by
        unfold gaussianEntropy
        rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
        have hdiv : Real.pi * Real.exp 1 * (n : ℝ) / 2 / (Real.pi * Real.exp 1 * ((n - 1 : ℕ) : ℝ) / 2) =
            (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
          field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hn1_pos.ne']
        rw [hdiv]
        have hge1 : 1 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
          rw [one_le_div hn1_pos]; exact_mod_cast (show n - 1 ≤ n by omega)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (Real.log_nonneg hge1)]
        have hlog_le : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hsub_le : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 ≤ 2 / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have h1' : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
            have : (n : ℝ) - 1 ≠ 0 := by linarith
            field_simp [this]; ring
          rw [h1', div_le_div_iff₀ (by linarith) hn_pos]; linarith
        have hhalf : (1 / 2 : ℝ) * (2 / (n : ℝ)) = 1 / (n : ℝ) := by ring
        linarith
      have hEq : x = (binEntropy n - gaussianEntropy n) + (gaussianEntropy n - gaussianEntropy (n - 1)) -
          (binEntropy (n - 1) - gaussianEntropy (n - 1)) := by dsimp [x]; ring
      have htri : |x| ≤ |binEntropy n - gaussianEntropy n| + |gaussianEntropy n - gaussianEntropy (n - 1)| +
          |binEntropy (n - 1) - gaussianEntropy (n - 1)| := by
        rw [hEq]
        have ha := abs_sub ((binEntropy n - gaussianEntropy n) + (gaussianEntropy n - gaussianEntropy (n - 1)))
          (binEntropy (n - 1) - gaussianEntropy (n - 1))
        have hb := abs_add_le (binEntropy n - gaussianEntropy n) (gaussianEntropy n - gaussianEntropy (n - 1))
        linarith
      have h_n2 : 10241 / (n : ℝ) ^ 2 ≤ 11 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      have h_nm1 : 10241 / ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 20 / (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_le_div_iff₀ (by nlinarith) hn_pos]; nlinarith
      have hsum32 : 11 / (n : ℝ) + 1 / (n : ℝ) + 20 / (n : ℝ) = 32 / (n : ℝ) := by ring
      linarith
    have hx_half : |x| ≤ 1 / 2 := hx_tight.trans (by rw [div_le_iff₀ hn_pos]; linarith)
    have hexp_abs : |Real.exp x - 1| ≤ 2 * |x| := by
      have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hhi : Real.exp x ≤ 1 + 2 * |x| := by
        have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
        have h2 : 1 - |x| ≤ Real.exp (-|x|) := by linarith [Real.add_one_le_exp (-|x|)]
        have h3 : Real.exp |x| ≤ 1 / (1 - |x|) := by
          rw [le_div_iff₀ (by linarith)]
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos |x|).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          exact hmul
        have h4 : 1 / (1 - |x|) ≤ 1 + 2 * |x| := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg x]
        linarith
      rw [abs_le]; constructor <;> linarith [neg_abs_le x]
    have h64 : 2 * (32 / (n : ℝ)) ≤ 50000 / (n : ℝ) := by
      rw [show 2 * (32 / (n : ℝ)) = 64 / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith [hx_tight]
  have hfrac_le : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  exact (mul_le_of_le_one_left (by positivity) hfrac_le).trans (hratio.trans hexp_le)

/-! ### Section 4: Main Theorem 1.2 -/

set_option maxHeartbeats 600000 in
/-- **Theorem 1.2 (uniform approximation and stability, equations (3) and (4))**.
There exists an absolute constant `C > 0` such that for all `n, r ≥ 2`:
1. `0 ≤ maximumEntropy n r - Real.log (shannonZ n r) ≤ C * n^{-41/40}`,
2. `|maximumEntropy n r - shannonLeading n r| ≤ C * n^{-41/40}` (uniformly in `r`),
3. For every `p ∈ inputSimplex n r` with `Real.log (shannonZ n r) ≤ independentEntropy p`,
   there exists a distinguished index `iStar : Fin n` such that:
   - `∑_{j ≠ iStar} E[min(U_j, 1 - U_j)] ≤ C * n^{-1/80}`,
   - `W₁(p_{iStar}, f*_{n,r}) ≤ C * n^{-1/80}`,
   - `∑_{j ≠ iStar} W₁(p_j, e)² ≤ C * n^{-1/40}`,
   where `W₁` is the genuine optimal-transport 1-Wasserstein distance. -/
theorem theorem_1_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r : ℕ}, 2 ≤ n → 2 ≤ r →
      (0 ≤ maximumEntropy n r - Real.log (shannonZ n r) ∧
       maximumEntropy n r - Real.log (shannonZ n r) ≤ C * (n : ℝ) ^ (-(41 : ℝ) / 40) ∧
       |maximumEntropy n r - shannonLeading n r| ≤ C * (n : ℝ) ^ (-(41 : ℝ) / 40)) ∧
      ∀ p ∈ inputSimplex n r,
        Real.log (shannonZ n r) ≤ independentEntropy p →
        ∃ iStar : Fin n,
          (∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1),
            p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r)) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 80) ∧
          wasserstein1 r (p iStar) (shannonDistinguished n r) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 80) ∧
          (∑ j ∈ univ.erase iStar, wasserstein1 r (p j) (fairEndpointLaw r) ^ 2) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / 40) := by
  -- Choose a single explicit absolute constant `C` that covers both large `n` and bounded `n < N₀`.
  -- For `n ≥ N₀ := (10 ^ 13) ^ 80`, we have `n^{-1/80} ≤ 10^{-13}` so `residueLoss_localizes` applies.
  -- Wait: even cleaner, split on `(n : ℝ) ^ (-(1 : ℝ) / 80) ≤ 10 ^ (-13 : ℝ)` vs `> 10 ^ (-13 : ℝ)`!
  -- Actually for `(n : ℝ) ^ (1 / 80 : ℝ) < 10 ^ 13`, `n < (10^13)^80 = 10^1040`, so `C = 10 ^ 1100` works!
  -- Even tighter: `10^12 * n^{-1/80} ≤ 1/10000` needs `n^{1/80} ≥ 10^16`, i.e. `n ≥ 10^1280`;
  -- choosing `C = (10 : ℝ) ^ 1400` works cleanly for ALL `n, r ≥ 2`!
  refine ⟨(10 : ℝ) ^ 1400, by positivity, ?_⟩
  intro n r hn hr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hr' : 0 < r := by omega
  let : NeZero r := ⟨hr'.ne'⟩
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN_ge2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hN_pos : 0 < N := by linarith
  have hN_1 : (1 : ℝ) ≤ N := by linarith
  have hpow40_pos : 0 < N ^ (-(1 : ℝ) / 40) := by positivity
  have hpow80_pos : 0 < N ^ (-(1 : ℝ) / 80) := by positivity
  have hpow41_pos : 0 < N ^ (-(41 : ℝ) / 40) := by positivity
  have hinvN_le_40 : 1 / N ≤ N ^ (-(1 : ℝ) / 40) := by
    rw [one_div, ← Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN_1 (by norm_num)
  have hinvN2_le_41 : 1 / N ^ 2 ≤ N ^ (-(41 : ℝ) / 40) := by
    have h1 : 1 / N ^ 2 = N ^ (-2 : ℝ) := by
      rw [one_div, Real.rpow_neg hN_pos.le, Real.rpow_two]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hN_1 (by norm_num)
  have h40_div_N : N ^ (-(1 : ℝ) / 40) / N = N ^ (-(41 : ℝ) / 40) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; congr 1; norm_num
  have h80_sq : (N ^ (-(1 : ℝ) / 80)) ^ 2 = N ^ (-(1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
  -- Core polynomial-level entropy upper bound and stability for any candidate `p ∈ inputSimplex (m + 1) r`
  have hcand (p : Fin (m + 1) → Fin (r + 1) → ℝ) (hp_mem : p ∈ inputSimplex (m + 1) r)
      (hH : Real.log (shannonZ (m + 1) r) ≤ independentEntropy p) :
      independentEntropy p - Real.log (shannonZ (m + 1) r) ≤ (3 * 10 ^ 9 : ℝ) * N ^ (-(41 : ℝ) / 40) ∧
      ∃ iStar : Fin (m + 1),
        (∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1),
          p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r)) ≤ (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 80) ∧
        wasserstein1 r (p iStar) (shannonDistinguished (m + 1) r) ≤ (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 80) ∧
        (∑ j ∈ univ.erase iStar, wasserstein1 r (p j) (fairEndpointLaw r) ^ 2) ≤
          (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 40) := by
    let P_i (i : Fin (m + 1)) : ℝ[X] := massPoly (p i)
    have hP_i (i : Fin (m + 1)) : IsLaw r (P_i i) := massPoly_isLaw (hp_mem i).1 (hp_mem i).2
    let P : ℝ[X] := ∏ i, P_i i
    have hP : IsLaw ((m + 1) * r) P := by simpa using IsLaw.prod (s := univ) (fun i _ => hP_i i)
    have hH_grid : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r P := by
      rwa [← independentEntropy_grid hr' p hp_mem]
    -- Apply eq. (7), eq. (8), Lemma 6.2, and variance decomposition
    have hbud7 := entropy_budget_of_candidate hm hr hP hH_grid
    have hbud8 := gridEntropy_gaussian_budget hr' hP
    have hlem62 := uniform_variance_lower hm hr P_i hP_i hH_grid
    have hdecomp := gridVarianceLoss_decomposition hr' P_i hP_i
    have hZ_asymp := shannon_normalizer_asymptotic (m + 1) r (by omega) hr
    obtain ⟨_, hδ_le, _, hA_le, _, hV_le⟩ := candidate_budget_consequences hm hr P_i hP_i hH_grid
    let D := residueEntropyDeficit r (rowMass (gridRows (m + 1) r P))
    let L := gridVarianceLoss (m + 1) r P
    let A := totalResidueMoment r P_i
    let B := totalMeanBias r P_i
    let V := betweenRowVariance m r P
    let δ := totalVariation (rowMass (gridRows (m + 1) r P)) (uniformMass r)
    have hD_nn : 0 ≤ D :=
      residueEntropyDeficit_nonneg r (rowMass (gridRows (m + 1) r P))
        (fun j => rowMass_nonneg (fun _ _ => hP.nonneg _) j)
        (gridRows_sum hr' hP)
    have hA_nn : 0 ≤ A := sum_nonneg fun i _ => residueMoment_nonneg hr' (hP_i i)
    have hB_nn : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
    have hV_nn : 0 ≤ V := by
      unfold V betweenRowVariance massVariance
      exact sum_nonneg fun _ _ => mul_nonneg (rowMass_nonneg (fun _ _ => hP.nonneg _) _) (sq_nonneg _)
    have hvr_nn : 0 ≤ targetVR r := targetVR_nonneg hr
    have hL_eq : L = A + B + V := hdecomp
    have hcr_eq : (1 - 1 / (r : ℝ)) / 2 = 2 * targetCR r := by unfold targetCR; ring
    have hsq_id : A + B + V - targetCR r =
        (A + 2 * Real.sqrt (V * targetVR r) - (targetCR r + targetVR r)) +
        B + (Real.sqrt V - Real.sqrt (targetVR r)) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hV_nn, Real.sq_sqrt hvr_nn, Real.sqrt_mul hV_nn]; ring
    -- Key consequences of (7) + (23):
    -- `L ≥ c_r - 10^9 N^{-1/40}` and `B + (√V - √v_r)^2 ≤ 2 * 10^9 N^{-1/40}`
    have hL_lower : targetCR r - (10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) ≤ L := by
      have hsq_nn : 0 ≤ (Real.sqrt V - Real.sqrt (targetVR r)) ^ 2 := sq_nonneg _
      linarith only [hL_eq, hsq_id, hlem62, hB_nn, hsq_nn]
    have hBV_upper : B + (Real.sqrt V - Real.sqrt (targetVR r)) ^ 2 ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) := by
      have hND_nn : 0 ≤ N * D := mul_nonneg hN_pos.le hD_nn
      have h1 : 2 * (L - targetCR r) ≤ 40975 / N := by
        linarith only [hbud7, hcr_eq, hND_nn]
      have h2 : 40975 / N ≤ 40975 * N ^ (-(1 : ℝ) / 40) := by
        have := mul_le_mul_of_nonneg_left hinvN_le_40 (by norm_num : (0 : ℝ) ≤ 40975)
        linarith only [this, show 40975 * (1 / N) = 40975 / N by ring]
      linarith only [hL_eq, hsq_id, hlem62, h1, h2, hpow40_pos]
    -- Part 1: Entropy upper bound (eq. (3))
    have hH_upper : independentEntropy p - Real.log (shannonZ (m + 1) r) ≤
        (3 * 10 ^ 9 : ℝ) * N ^ (-(41 : ℝ) / 40) := by
      rw [independentEntropy_grid hr' p hp_mem]
      have hlead : shannonLeading (m + 1) r =
          Real.log (r : ℝ) + gaussianEntropy (m + 1) - 2 * targetCR r / N := by
        unfold shannonLeading targetCR; ring
      have hZ_lo : shannonLeading (m + 1) r - 40967 / N ^ 2 ≤ Real.log (shannonZ (m + 1) r) := by
        linarith [(abs_le.mp hZ_asymp).1]
      have hdiff_L : 2 * (targetCR r - L) / N ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(41 : ℝ) / 40) := by
        have h1 : 2 * (targetCR r - L) ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) := by linarith only [hL_lower]
        have h2 := div_le_div_of_nonneg_right h1 hN_pos.le
        have hmul : (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) / N = (2 * 10 ^ 9 : ℝ) * (N ^ (-(1 : ℝ) / 40) / N) := by ring
        rw [hmul, h40_div_N] at h2
        exact h2
      have h40975 : 40975 / N ^ 2 ≤ 40975 * N ^ (-(41 : ℝ) / 40) := by
        have := mul_le_mul_of_nonneg_left hinvN2_le_41 (by norm_num : (0 : ℝ) ≤ 40975)
        linarith only [this, show 40975 * (1 / N ^ 2) = 40975 / N ^ 2 by ring]
      have h40967_8 : 40967 / N ^ 2 + 8 / N ^ 2 = 40975 / N ^ 2 := by ring
      have halg : 2 * targetCR r / N - 2 / N * L = 2 * (targetCR r - L) / N := by ring
      have hbud8' : gridEntropy (m + 1) r P ≤ Real.log (r : ℝ) - D + gaussianEntropy (m + 1) - 2 / N * L + 8 / N ^ 2 := hbud8
      linarith only [hbud8', hlead, hZ_lo, hdiff_L, h40975, h40967_8, halg, hD_nn, hpow41_pos]
    refine ⟨hH_upper, ?_⟩
    -- Part 2: Stability bounds (eq. (4))
    -- Case split on whether `N^{1/80}` is large enough for `residueLoss_localizes`
    by_cases hN_small : N ^ ((1 : ℝ) / 80) < (10 : ℝ) ^ 17
    · -- Bounded `n < 10^{1360}`: trivial support bounds with `iStar = ⟨0, ...⟩`
      let iStar : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      have hpow10_mono {a b : ℕ} (hab : a ≤ b) : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) hab
      have hN_lt : N < (10 : ℝ) ^ 1360 := by
        have h1 := Real.rpow_lt_rpow (by positivity) hN_small (by norm_num : (0 : ℝ) < 80)
        rw [← Real.rpow_mul hN_pos.le] at h1
        have h80 : (1 : ℝ) / 80 * 80 = 1 := by norm_num
        rw [h80, Real.rpow_one] at h1
        have h10 : ((10 : ℝ) ^ (17 : ℕ)) ^ (80 : ℝ) = (10 : ℝ) ^ (1360 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
        rw [h10] at h1; exact h1
      have hN_pow80_big : (10 : ℝ) ^ 1360 ≤ (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 80) := by
        rw [neg_div, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have h1 : (10 : ℝ) ^ 1360 * N ^ ((1 : ℝ) / 80) ≤ (10 : ℝ) ^ 1360 * (10 : ℝ) ^ 17 :=
          mul_le_mul_of_nonneg_left hN_small.le (by positivity)
        have h2 : (10 : ℝ) ^ 1360 * (10 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 1400 := by
          rw [← pow_add]; exact hpow10_mono (by omega)
        exact h1.trans h2
      have hN_pow40_big : (10 : ℝ) ^ 1360 ≤ (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 40) := by
        rw [neg_div, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have hN40_lt : N ^ ((1 : ℝ) / 40) < (10 : ℝ) ^ 34 := by
          have h1 := pow_lt_pow_left₀ hN_small (by positivity) (by norm_num : 2 ≠ 0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le] at h1
          have h2 : (1 : ℝ) / 80 * (2 : ℕ) = 1 / 40 := by norm_num
          rw [h2] at h1
          have h3 : ((10 : ℝ) ^ (17 : ℕ)) ^ 2 = (10 : ℝ) ^ (34 : ℕ) := by rw [← pow_mul]
          linarith only [h1, h3]
        have h1 : (10 : ℝ) ^ 1360 * N ^ ((1 : ℝ) / 40) ≤ (10 : ℝ) ^ 1360 * (10 : ℝ) ^ 34 :=
          mul_le_mul_of_nonneg_left hN40_lt.le (by positivity)
        have h2 : (10 : ℝ) ^ 1360 * (10 : ℝ) ^ 34 ≤ (10 : ℝ) ^ 1400 := by
          rw [← pow_add]; exact hpow10_mono (by omega)
        exact h1.trans h2
      refine ⟨iStar, ?_, ?_, ?_⟩
      · have hsum_le : (∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1),
            p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r)) ≤ N := by
          calc
            _ ≤ ∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1), p j k * 1 := by
                refine sum_le_sum fun j _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ((hp_mem j).1 k)
                exact (min_le_left _ _).trans ((div_le_one (by positivity : (0 : ℝ) < r)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt))
            _ = ∑ _j ∈ univ.erase iStar, (1 : ℝ) := by
                refine sum_congr rfl fun j _ => by simp [(hp_mem j).2]
            _ ≤ N := by
                rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ iStar), card_fin]
                dsimp [N]; exact_mod_cast Nat.sub_le (m + 1) 1
        exact hsum_le.trans (hN_lt.le.trans hN_pow80_big)
      · have hZ_pos : 0 < shannonZ (m + 1) r := by
          unfold shannonZ; have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
          exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
        have hdist0 : ∀ k, 0 ≤ shannonDistinguished (m + 1) r k := fun k => by
          dsimp [shannonDistinguished]; split_ifs
          · exact div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hZ_pos.le)
          · exact div_nonneg (Real.exp_pos _).le hZ_pos.le
        have hdist1 : ∑ k : Fin (r + 1), shannonDistinguished (m + 1) r k = 1 := by
          have hsh : ∀ k : Fin (r + 1), shannonDistinguished (m + 1) r k = (shannonInput m r).coeff k.val := by
            intro k; rw [shannonInput_coeff m r k.val (Nat.le_of_lt_succ k.isLt)]; simp [shannonDistinguished]
          simp_rw [hsh]; rw [Fin.sum_univ_eq_sum_range (fun k => (shannonInput m r).coeff k)]
          exact (shannonInput_isLaw m r).sum_coeff
        have hW1 : wasserstein1 r (p iStar) (shannonDistinguished (m + 1) r) ≤ 1 :=
          wasserstein1_le_one hr' (hp_mem iStar).1 (hp_mem iStar).2 hdist0 hdist1
        have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ 1360 := one_le_pow₀ (by norm_num)
        exact hW1.trans (h1_le.trans hN_pow80_big)
      · have hfe0 : ∀ k, 0 ≤ fairEndpointLaw r k := fun k => by dsimp [fairEndpointLaw]; split_ifs <;> norm_num
        have hfe1 : ∑ k : Fin (r + 1), fairEndpointLaw r k = 1 := by
          have h0r : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
          · rw [sum_pair h0r]; dsimp [fairEndpointLaw]; norm_num
          · intro b _ hb
            simp only [mem_insert, mem_singleton, not_or] at hb
            have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
            have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
            simp [fairEndpointLaw, hb0, hbr]
        have hsum_le : (∑ j ∈ univ.erase iStar, wasserstein1 r (p j) (fairEndpointLaw r) ^ 2) ≤ N := by
          calc
            _ ≤ ∑ _j ∈ univ.erase iStar, (1 : ℝ) := by
                refine sum_le_sum fun j _ => ?_
                have h0 := wasserstein1_nonneg (hp_mem j).1 (hp_mem j).2 hfe0 hfe1
                have h1 := wasserstein1_le_one hr' (hp_mem j).1 (hp_mem j).2 hfe0 hfe1
                nlinarith
            _ ≤ N := by
                rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ iStar), card_fin]
                dsimp [N]; exact_mod_cast Nat.sub_le (m + 1) 1
        exact hsum_le.trans (hN_lt.le.trans hN_pow40_big)
    · -- Large `n`: `N^{1/80} ≥ 10^{17}`, so `N^{-1/80} ≤ 10^{-17}` and `N ≥ 1000`
      push Not at hN_small
      have hpow80_le : N ^ (-(1 : ℝ) / 80) ≤ (10 : ℝ) ^ (-17 : ℤ) := by
        rw [neg_div, Real.rpow_neg hN_pos.le, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)]
        simpa using hN_small
      have hN_ge_1000 : 1000 ≤ m + 1 := by
        have h1 : (1000 : ℝ) ≤ N := by
          have h2 : (10 : ℝ) ^ 3 ≤ N ^ ((1 : ℝ) / 80) := by linarith [show (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 17 by norm_num]
          have h3 : N ^ ((1 : ℝ) / 80) ≤ N :=
            (Real.rpow_le_rpow_of_exponent_le hN_1 (by norm_num : (1 : ℝ) / 80 ≤ 1)).trans_eq (Real.rpow_one N)
          linarith [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num]
        dsimp [N] at h1; exact_mod_cast h1
      -- Step A: Bound `|√V - √v_r|`, `|V - v_r|`, `|A - e_r|`, `residueLoss r P_i`
      have hB_le : B ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) := by
        linarith only [hBV_upper, sq_nonneg (Real.sqrt V - Real.sqrt (targetVR r))]
      have hsqrtV_diff : |Real.sqrt V - Real.sqrt (targetVR r)| ≤ (5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        have hsq : (Real.sqrt V - Real.sqrt (targetVR r)) ^ 2 ≤ ((5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80)) ^ 2 := by
          rw [mul_pow, h80_sq]
          linarith only [hBV_upper, hB_nn, hpow40_pos]
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have hV_diff : |V - targetVR r| ≤ (10 ^ 7 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        have hfac : V - targetVR r = (Real.sqrt V - Real.sqrt (targetVR r)) * (Real.sqrt V + Real.sqrt (targetVR r)) := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hV_nn, Real.sq_sqrt hvr_nn]
        have hsum_le : Real.sqrt V + Real.sqrt (targetVR r) ≤ 145 := by
          have h1 : Real.sqrt V ≤ 144 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hV_le]⟩
          have h2 : Real.sqrt (targetVR r) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [targetVR_le_one_twelfth hr]⟩
          linarith
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        calc
          _ ≤ ((5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80)) * 145 :=
            mul_le_mul hsqrtV_diff hsum_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
          _ ≤ (10 ^ 7 : ℝ) * N ^ (-(1 : ℝ) / 80) := by linarith only [hpow80_pos]
      have hpow40_le_80 : N ^ (-(1 : ℝ) / 40) ≤ N ^ (-(1 : ℝ) / 80) :=
        Real.rpow_le_rpow_of_exponent_le hN_1 (by norm_num)
      have hinvN_le_80 : 1 / N ≤ N ^ (-(1 : ℝ) / 80) := hinvN_le_40.trans hpow40_le_80
      have hinvSqrtN_le_80 : 1 / Real.sqrt N ≤ N ^ (-(1 : ℝ) / 80) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hN_1 (by norm_num)
      have hA_diff : |A - targetER r| ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        have her_eq : targetCR r - targetVR r = targetER r := targetCR_sub_targetVR (by omega)
        have hND_nn : 0 ≤ N * D := mul_nonneg hN_pos.le hD_nn
        have hL_hi : A + B + V ≤ targetCR r + 40975 / (2 * N) := by
          have hbud7' : N * D + 2 * L ≤ (1 - 1 / (r : ℝ)) / 2 + 40975 / N := hbud7
          have h2N : 40975 / (2 * N) = (1 / 2 : ℝ) * (40975 / N) := by ring
          linarith only [hL_eq, hbud7', hcr_eq, hND_nn, h2N]
        have hA_hi : A - targetER r ≤ (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
          have h1 : 40975 / (2 * N) ≤ 40975 * N ^ (-(1 : ℝ) / 80) := by
            have := mul_le_mul_of_nonneg_left hinvN_le_80 (by norm_num : (0 : ℝ) ≤ 40975)
            have h2N : 40975 / (2 * N) = (1 / 2 : ℝ) * (40975 / N) := by ring
            linarith only [this, h2N, show 40975 * (1 / N) = 40975 / N by ring, show (0 : ℝ) ≤ 40975 / N by positivity]
          linarith only [hL_hi, her_eq, hB_nn, (abs_le.mp hV_diff).1, h1, hpow80_pos]
        have hA_lo : -(2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) ≤ A - targetER r := by
          have h1 : 2 * Real.sqrt (V * targetVR r) - 2 * targetVR r ≤ (10 ^ 5 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
            rw [Real.sqrt_mul hV_nn]
            have h2 : 2 * (Real.sqrt V * Real.sqrt (targetVR r)) - 2 * targetVR r =
                2 * Real.sqrt (targetVR r) * (Real.sqrt V - Real.sqrt (targetVR r)) := by
              calc
                2 * (Real.sqrt V * Real.sqrt (targetVR r)) - 2 * targetVR r
                  = 2 * (Real.sqrt V * Real.sqrt (targetVR r)) - 2 * (Real.sqrt (targetVR r) * Real.sqrt (targetVR r)) := by
                    rw [Real.mul_self_sqrt hvr_nn]
                _ = 2 * Real.sqrt (targetVR r) * (Real.sqrt V - Real.sqrt (targetVR r)) := by ring
            rw [h2]
            have h3 : Real.sqrt (targetVR r) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [targetVR_le_one_twelfth hr]⟩
            have h4 : Real.sqrt V - Real.sqrt (targetVR r) ≤ (5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80) :=
              (abs_le.mp hsqrtV_diff).2
            nlinarith only [h3, h4, Real.sqrt_nonneg (targetVR r), hpow80_pos]
          have hlem62' : targetCR r + targetVR r - (10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 40) ≤ A + 2 * Real.sqrt (V * targetVR r) := hlem62
          linarith only [hlem62', her_eq, h1, hpow40_le_80, hpow80_pos]
        exact abs_le.mpr ⟨by linarith only [hA_lo], hA_hi⟩
      have hrmP_diff : |residueMoment r P - targetER r| ≤ 102 * N ^ (-(1 : ℝ) / 80) := by
        have h1 := residueMoment_prod_sub_targetER_le (m := m) (by omega : 1 ≤ r) hP
        have h2 : (1 / 2 : ℝ) * δ ≤ (1 / 2 : ℝ) * (203 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hδ_le (by norm_num)
        have h3 : (1 / 2 : ℝ) * (203 / Real.sqrt N) ≤ 102 * N ^ (-(1 : ℝ) / 80) := by
          have := mul_le_mul_of_nonneg_left hinvSqrtN_le_80 (by norm_num : (0 : ℝ) ≤ 102)
          have h203 : (1 / 2 : ℝ) * (203 / Real.sqrt N) = (203 / 2 : ℝ) * (1 / Real.sqrt N) := by ring
          linarith only [this, h203, show (0 : ℝ) ≤ 1 / Real.sqrt N by positivity]
        linarith only [h1, h2, h3]
      have hW_le : residueLoss r P_i ≤ (3 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        unfold residueLoss
        have h1 : (∑ i, residueMoment r (P_i i)) - residueMoment r (∏ i, P_i i) =
            (A - targetER r) - (residueMoment r P - targetER r) := by change A - residueMoment r P = _; ring
        rw [h1]
        linarith only [(abs_le.mp hA_diff).2, (abs_le.mp hrmP_diff).1, hpow80_pos]
      -- Step B: Apply Lemma 2.3 (`residueLoss_localizes`)!
      have hA_ge : (1 / 10 : ℝ) ≤ ∑ i, residueMoment r (P_i i) := by
        have her_ge : (1 / 8 : ℝ) ≤ targetER r := by
          unfold targetER
          have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
          have h1 : 1 / (r : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hr2])
          linarith
        have hsmall_A : (2 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) ≤ 1 / 40 := by
          have h1 := mul_le_mul_of_nonneg_left hpow80_le (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 9)
          norm_num at h1; linarith
        change (1 / 10 : ℝ) ≤ A
        linarith only [her_ge, (abs_le.mp hA_diff).1, hsmall_A]
      have hW_small : residueLoss r P_i ≤ 1 / 10000 := by
        have h1 := mul_le_mul_of_nonneg_left hpow80_le (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 9)
        norm_num at h1; linarith only [hW_le, h1]
      obtain ⟨iStar, hiStar⟩ := residueLoss_localizes hr' P_i hP_i hA_ge hW_small
      -- Bound 1 in eq. (4): `∑_{j ≠ iStar} E[min(U_j, 1 - U_j)] ≤ 2 * ∑_{j ≠ iStar} E[g(U_j)] ≤ 84 * 10^9 N^{-1/80}`
      have hrm_sum_le : (∑ j ∈ univ.erase iStar, residueMoment r (P_i j)) ≤
          (42 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        linarith only [hiStar, hW_le]
      have hmin_le_2rm (j : Fin (m + 1)) :
          (∑ k : Fin (r + 1), p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r)) ≤
            2 * residueMoment r (P_i j) := by
        rw [residueMoment_singleton hr' (hP_i j), polynomialScore_range _ (hP_i j).degree_le,
          ← Fin.sum_univ_eq_sum_range (fun k => (P_i j).coeff k * interiorMoment ((k : ℝ) / r)), mul_sum]
        refine sum_le_sum fun k _ => ?_
        have hcoef : (P_i j).coeff k.val = p j k := massPoly_coeff (p j) k
        rw [hcoef]
        have hk0 : 0 ≤ (k.val : ℝ) / r := by positivity
        have hk1 : (k.val : ℝ) / r ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < r)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
        have hpt : min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r) ≤ 2 * interiorMoment ((k.val : ℝ) / r) := by
          unfold interiorMoment
          rcases le_total ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r) with h | h
          · rw [min_eq_left h]; nlinarith only [h, hk0, hk1]
          · rw [min_eq_right h]; nlinarith only [h, hk0, hk1]
        have := mul_le_mul_of_nonneg_left hpt ((hp_mem j).1 k)
        linarith
      have hbound1 : (∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1),
          p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r)) ≤
          (84 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        calc
          _ ≤ ∑ j ∈ univ.erase iStar, 2 * residueMoment r (P_i j) := sum_le_sum fun j _ => hmin_le_2rm j
          _ = 2 * ∑ j ∈ univ.erase iStar, residueMoment r (P_i j) := (mul_sum _ _ _).symm
          _ ≤ (84 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by linarith only [hrm_sum_le]
      -- Bound 2 in eq. (4): `W₁(p iStar, shannonDistinguished (m+1) r)`
      have hul0 : ∀ k, 0 ≤ uniformLift r k := fun k => by dsimp [uniformLift]; split_ifs <;> positivity
      have hul1 : ∑ k : Fin (r + 1), uniformLift r k = 1 := by
        have h0r : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        let S : Finset (Fin (r + 1)) := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}
        rw [← sum_add_sum_compl S]
        have hS : ∑ k ∈ S, uniformLift r k = 1 / (r : ℝ) := by
          rw [sum_pair h0r]; dsimp [uniformLift]; simp only [ite_true, or_true]; ring
        have hSc : ∑ k ∈ Sᶜ, uniformLift r k = ((r : ℝ) - 1) / (r : ℝ) := by
          have hterm : ∀ k ∈ Sᶜ, uniformLift r k = 1 / (r : ℝ) := by
            intro k hk
            simp only [S, mem_compl, mem_insert, mem_singleton, not_or] at hk
            have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hkr : k.val ≠ r := fun h => hk.2 (Fin.ext h)
            dsimp [uniformLift]; rw [ite_eq_right (not_or.mpr ⟨hk0, hkr⟩)]
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
          have hcard : Sᶜ.card = r - 1 := by rw [card_compl, card_pair h0r, Fintype.card_fin]; omega
          rw [hcard, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
        rw [hS, hSc]; have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]; ring
      have hul_mean : ∑ k : Fin (r + 1), uniformLift r k * ((k.val : ℝ) / r) = 1 / 2 := by
        have hrev : (∑ k : Fin (r + 1), uniformLift r k * ((k.val : ℝ) / r)) =
            ∑ k : Fin (r + 1), uniformLift r k * (1 - (k.val : ℝ) / r) := by
          let revE : Fin (r + 1) ≃ Fin (r + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
          refine Fintype.sum_equiv revE _ _ (fun k => ?_)
          have hval : (revE k).val = r - k.val := by simp only [revE, Equiv.coe_fn_mk, Fin.val_rev]; omega
          have hul_rev : uniformLift r (revE k) = uniformLift r k := by
            dsimp [uniformLift]; rw [hval]
            have hiff : (r - k.val = 0 ∨ r - k.val = r) ↔ (k.val = 0 ∨ k.val = r) := by
              have := k.isLt; omega
            simp only [hiff]
          rw [hul_rev, hval, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          congr 1; field_simp [hr0]; ring
        have hsum : (∑ k : Fin (r + 1), uniformLift r k * ((k.val : ℝ) / r)) +
            (∑ k : Fin (r + 1), uniformLift r k * (1 - (k.val : ℝ) / r)) = 1 := by
          rw [← sum_add_distrib]
          calc
            _ = ∑ k : Fin (r + 1), uniformLift r k := sum_congr rfl fun k _ => by ring
            _ = 1 := hul1
        linarith
      have hZ_pos : 0 < shannonZ (m + 1) r := by
        unfold shannonZ; have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have hdist0 : ∀ k, 0 ≤ shannonDistinguished (m + 1) r k := fun k => by
        dsimp [shannonDistinguished]; split_ifs
        · exact div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hZ_pos.le)
        · exact div_nonneg (Real.exp_pos _).le hZ_pos.le
      have hdist1 : ∑ k : Fin (r + 1), shannonDistinguished (m + 1) r k = 1 := by
        have hsh : ∀ k : Fin (r + 1), shannonDistinguished (m + 1) r k = (shannonInput m r).coeff k.val := by
          intro k; rw [shannonInput_coeff m r k.val (Nat.le_of_lt_succ k.isLt)]; simp [shannonDistinguished]
        simp_rw [hsh]; rw [Fin.sum_univ_eq_sum_range (fun k => (shannonInput m r).coeff k)]
        exact (shannonInput_isLaw m r).sum_coeff
      have hW1_ul_dist : wasserstein1 r (uniformLift r) (shannonDistinguished (m + 1) r) ≤
          50000 * N ^ (-(1 : ℝ) / 80) := by
        have h1 := (wasserstein1_le_tv hr' hul0 hul1 hdist0 hdist1).trans
          (tv_uniformLift_shannonDistinguished_le hN_ge_1000 hr)
        have h2 : 50000 / N ≤ 50000 * N ^ (-(1 : ℝ) / 80) := by
          have := mul_le_mul_of_nonneg_left hinvN_le_80 (by norm_num : (0 : ℝ) ≤ 50000)
          linarith only [this, show 50000 * (1 / N) = 50000 / N by ring]
        exact h1.trans h2
      have hW1_p_ul : wasserstein1 r (p iStar) (uniformLift r) ≤ (2 * 10 ^ 11 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
        obtain ⟨g, hg0, hg1, hglip, hdual⟩ := wasserstein1_le_circle_dual hr' (hp_mem iStar).1 (hp_mem iStar).2 hul0 hul1
        -- Mean difference: `|E_{p iStar}[U] - 1/2| ≤ √B ≤ 5 * 10^4 N^{-1/80}`
        have hmean_diff : |∑ a : Fin (r + 1), (p iStar a - uniformLift r a) * ((a.val : ℝ) / r)| ≤
            (5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
          have h1 : (∑ a : Fin (r + 1), (p iStar a - uniformLift r a) * ((a.val : ℝ) / r)) =
              scaledMean r (P_i iStar) - 1 / 2 := by
            simp_rw [sub_mul, sum_sub_distrib, hul_mean]
            congr 1; unfold scaledMean
            rw [polynomialScore_range _ (hP_i iStar).degree_le,
              ← Fin.sum_univ_eq_sum_range (fun k => (P_i iStar).coeff k * ((k : ℝ) / r))]
            refine sum_congr rfl fun a _ => by rw [massPoly_coeff]
          rw [h1]
          have hsq : (scaledMean r (P_i iStar) - 1 / 2) ^ 2 ≤ B :=
            single_le_sum (f := fun i => (scaledMean r (P_i i) - 1 / 2) ^ 2) (fun i _ => sq_nonneg _) (mem_univ iStar)
          have hsq' : (scaledMean r (P_i iStar) - 1 / 2) ^ 2 ≤ ((5 * 10 ^ 4 : ℝ) * N ^ (-(1 : ℝ) / 80)) ^ 2 := by
            rw [mul_pow, h80_sq]; linarith only [hsq, hB_le, hpow40_pos]
          exact abs_le_of_sq_le_sq hsq' (by positivity)
        -- Circle test difference: compare `p iStar` → `P` → `u`
        have hg_p : (∑ a : Fin (r + 1), p iStar a * g (a.val : ZMod r)) =
            polynomialScore (fun s => g (s : ZMod r)) (P_i iStar) := by
          rw [polynomialScore_range _ (hP_i iStar).degree_le,
            ← Fin.sum_univ_eq_sum_range (fun k => (P_i iStar).coeff k * g (k : ZMod r))]
          refine sum_congr rfl fun a _ => by rw [massPoly_coeff]
        have hg_ul : (∑ a : Fin (r + 1), uniformLift r a * g (a.val : ZMod r)) =
            ∑ j : Fin r, uniformMass r j * g (j.val : ZMod r) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : uniformLift r (Fin.last r) * g ((Fin.last r).val : ZMod r) = 0 := by
            simp [Fin.val_last, hg0]
          rw [hlast, add_zero]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj0 : j.val = 0
          · simp [hj0, hg0]
          · have hjr : j.val ≠ r := j.isLt.ne
            simp only [Fin.val_castSucc, uniformLift, uniformMass, ite_eq_right (not_or.mpr ⟨hj0, hjr⟩)]
        have hcirc_diff : |∑ a : Fin (r + 1), (p iStar a - uniformLift r a) * g (a.val : ZMod r)| ≤
            (170 * 10 ^ 9 : ℝ) * N ^ (-(1 : ℝ) / 80) := by
          have h1 := circle_test_prod_diff_le P_i hP_i iStar g hglip
          have hP_g : polynomialScore (fun s => g (s : ZMod r)) P =
              ∑ j : Fin r, rowMass (gridRows (m + 1) r P) j * g (j.val : ZMod r) := by
            rw [polynomialScore_range _ hP.degree_le]
            have hpad : (∑ s ∈ range ((m + 1) * r + 1), P.coeff s * g (s : ZMod r)) =
                ∑ s ∈ range ((m + 2) * r), P.coeff s * g (s : ZMod r) := by
              refine sum_subset (range_mono (by nlinarith only [hr'])) fun s hs hnot => ?_
              rw [mem_range] at hs hnot
              rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt (by omega)), zero_mul]
            rw [hpad, ← Fin.sum_univ_eq_sum_range (fun s => P.coeff s * g (s : ZMod r))]
            have hgrid : ∀ j : Fin r, rowMass (gridRows (m + 1) r P) j =
                ∑ k : Fin (m + 2), P.coeff (k.val * r + j.val) := fun _ => rfl
            simp_rw [hgrid, sum_mul]; rw [sum_comm, ← Fintype.sum_prod_type']
            refine (Fintype.sum_equiv finProdFinEquiv _ _ fun kj => ?_).symm
            have hev : (finProdFinEquiv kj).val = kj.1.val * r + kj.2.val := by simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring
            rw [hev]; congr 2; push_cast; simp
          have hPu_diff : |polynomialScore (fun s => g (s : ZMod r)) P -
              ∑ j : Fin r, uniformMass r j * g (j.val : ZMod r)| ≤ 2 * δ := by
            rw [hP_g, ← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc
              _ ≤ ∑ j : Fin r, |rowMass (gridRows (m + 1) r P) j - uniformMass r j| * 1 := by
                refine sum_le_sum fun j _ => ?_
                rw [← sub_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)
              _ = 2 * δ := by unfold δ totalVariation; simp only [mul_one]; ring
          have h2δ_le : 2 * δ ≤ 406 * N ^ (-(1 : ℝ) / 80) := by
            have h1' : 2 * δ ≤ 2 * (203 / Real.sqrt N) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
            have h2' := mul_le_mul_of_nonneg_left hinvSqrtN_le_80 (by norm_num : (0 : ℝ) ≤ 406)
            linarith only [h1', h2', show 2 * (203 / Real.sqrt N) = 406 * (1 / Real.sqrt N) by ring]
          have hmin_eq : (∑ j ∈ univ.erase iStar,
              polynomialScore (fun s => min ((s : ℝ) / r) (1 - (s : ℝ) / r)) (P_i j)) =
              ∑ j ∈ univ.erase iStar, ∑ k : Fin (r + 1),
                p j k * min ((k.val : ℝ) / r) (1 - (k.val : ℝ) / r) := by
            refine sum_congr rfl fun j _ => ?_
            rw [polynomialScore_range _ (hP_i j).degree_le,
              ← Fin.sum_univ_eq_sum_range (fun k => (P_i j).coeff k * min ((k : ℝ) / r) (1 - (k : ℝ) / r))]
            refine sum_congr rfl fun k _ => by rw [massPoly_coeff]
          have hsub_eq : (∑ a : Fin (r + 1), (p iStar a - uniformLift r a) * g (a.val : ZMod r)) =
              (polynomialScore (fun s => g (s : ZMod r)) (P_i iStar) - polynomialScore (fun s => g (s : ZMod r)) P) +
              (polynomialScore (fun s => g (s : ZMod r)) P - ∑ j : Fin r, uniformMass r j * g (j.val : ZMod r)) := by
            simp_rw [sub_mul, sum_sub_distrib, hg_p, hg_ul]; ring
          rw [hsub_eq]
          have htri := abs_add_le
            (polynomialScore (fun s => g (s : ZMod r)) (P_i iStar) - polynomialScore (fun s => g (s : ZMod r)) P)
            (polynomialScore (fun s => g (s : ZMod r)) P - ∑ j : Fin r, uniformMass r j * g (j.val : ZMod r))
          rw [hmin_eq] at h1
          linarith only [htri, h1, hbound1, hPu_diff, h2δ_le, hpow80_pos]
        linarith only [hdual, hcirc_diff, hmean_diff, hpow80_pos]
      have hbound2 : wasserstein1 r (p iStar) (shannonDistinguished (m + 1) r) ≤
          (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 80) := by
        have htri := wasserstein1_triangle (hp_mem iStar).1 (hp_mem iStar).2 hul0 hul1 hdist0 hdist1
        have hbig : (2 * 10 ^ 11 + 50000 : ℝ) ≤ (10 : ℝ) ^ 1400 := (by norm_num : (2 * 10 ^ 11 + 50000 : ℝ) ≤ (10 : ℝ) ^ 12).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        calc
          wasserstein1 r (p iStar) (shannonDistinguished (m + 1) r)
            ≤ wasserstein1 r (p iStar) (uniformLift r) + wasserstein1 r (uniformLift r) (shannonDistinguished (m + 1) r) := htri
          _ ≤ (2 * 10 ^ 11 + 50000 : ℝ) * N ^ (-(1 : ℝ) / 80) := by linarith only [hW1_p_ul, hW1_ul_dist]
          _ ≤ (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 80) := mul_le_mul_of_nonneg_right hbig hpow80_pos.le
      -- Bound 3 in eq. (4): `∑_{j ≠ iStar} W₁(p_j, e)² ≤ 8 (∑_{j ≠ iStar} E[g(U_j)])² + 2 B`
      have hbound3 : (∑ j ∈ univ.erase iStar, wasserstein1 r (p j) (fairEndpointLaw r) ^ 2) ≤
          (10 : ℝ) ^ 1400 * N ^ (-(1 : ℝ) / 40) := by
        have hfe0 : ∀ k, 0 ≤ fairEndpointLaw r k := fun k => by dsimp [fairEndpointLaw]; split_ifs <;> norm_num
        have hfe1 : ∑ k : Fin (r + 1), fairEndpointLaw r k = 1 := by
          have h0r : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [← sum_subset (s₁ := {⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩}) (subset_univ _)]
          · rw [sum_pair h0r]; dsimp [fairEndpointLaw]; norm_num
          · intro b _ hb
            simp only [mem_insert, mem_singleton, not_or] at hb
            have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
            have hbr : b.val ≠ r := fun h => hb.2 (Fin.ext h)
            simp [fairEndpointLaw, hb0, hbr]
        have hterm (j : Fin (m + 1)) : wasserstein1 r (p j) (fairEndpointLaw r) ^ 2 ≤
            8 * residueMoment r (P_i j) ^ 2 + 2 * (scaledMean r (P_i j) - 1 / 2) ^ 2 := by
          have h1 := wasserstein1_to_fairEndpoint_le hr' (hp_mem j).1 (hp_mem j).2
          have h0 := wasserstein1_nonneg (hp_mem j).1 (hp_mem j).2 hfe0 hfe1
          have hrm_eq : (∑ a : Fin (r + 1), p j a * ((a.val : ℝ) / r * (1 - (a.val : ℝ) / r))) =
              residueMoment r (P_i j) := by
            rw [residueMoment_singleton hr' (hP_i j), polynomialScore_range _ (hP_i j).degree_le,
              ← Fin.sum_univ_eq_sum_range (fun k => (P_i j).coeff k * interiorMoment ((k : ℝ) / r))]
            refine sum_congr rfl fun a _ => by rw [massPoly_coeff]; rfl
          have hmean_eq : (∑ a : Fin (r + 1), p j a * ((a.val : ℝ) / r)) = scaledMean r (P_i j) := by
            unfold scaledMean
            rw [polynomialScore_range _ (hP_i j).degree_le,
              ← Fin.sum_univ_eq_sum_range (fun k => (P_i j).coeff k * ((k : ℝ) / r))]
            refine sum_congr rfl fun a _ => by rw [massPoly_coeff]
          rw [hrm_eq, hmean_eq] at h1
          have hsq : (2 * residueMoment r (P_i j) + |scaledMean r (P_i j) - 1 / 2|) ^ 2 ≤
              8 * residueMoment r (P_i j) ^ 2 + 2 * (scaledMean r (P_i j) - 1 / 2) ^ 2 := by
            nlinarith only [sq_nonneg (2 * residueMoment r (P_i j) - |scaledMean r (P_i j) - 1 / 2|),
              sq_abs (scaledMean r (P_i j) - 1 / 2)]
          exact (pow_le_pow_left₀ h0 h1 2).trans hsq
        have hsum_sq : (∑ j ∈ univ.erase iStar, residueMoment r (P_i j) ^ 2) ≤
            (∑ j ∈ univ.erase iStar, residueMoment r (P_i j)) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg fun j _ => residueMoment_nonneg hr' (hP_i j)
        have hrm_sq : (∑ j ∈ univ.erase iStar, residueMoment r (P_i j)) ^ 2 ≤
            (42 * 10 ^ 9 : ℝ) ^ 2 * N ^ (-(1 : ℝ) / 40) := by
          have h1 := pow_le_pow_left₀ (sum_nonneg fun j _ => residueMoment_nonneg hr' (hP_i j)) hrm_sum_le 2
          rwa [mul_pow, h80_sq] at h1
        have hB_sub : (∑ j ∈ univ.erase iStar, (scaledMean r (P_i j) - 1 / 2) ^ 2) ≤ B :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
        have htot : (∑ j ∈ univ.erase iStar, wasserstein1 r (p j) (fairEndpointLaw r) ^ 2) ≤
            (8 * (42 * 10 ^ 9 : ℝ) ^ 2 + 2 * (2 * 10 ^ 9 : ℝ)) * N ^ (-(1 : ℝ) / 40) := by
          calc
            _ ≤ ∑ j ∈ univ.erase iStar, (8 * residueMoment r (P_i j) ^ 2 + 2 * (scaledMean r (P_i j) - 1 / 2) ^ 2) :=
              sum_le_sum fun j _ => hterm j
            _ = 8 * (∑ j ∈ univ.erase iStar, residueMoment r (P_i j) ^ 2) +
                2 * (∑ j ∈ univ.erase iStar, (scaledMean r (P_i j) - 1 / 2) ^ 2) := by
              rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            _ ≤ _ := by linarith only [hsum_sq, hrm_sq, hB_sub, hB_le]
        have hbig : 8 * (42 * 10 ^ 9 : ℝ) ^ 2 + 2 * (2 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 1400 := (by norm_num : 8 * (42 * 10 ^ 9 : ℝ) ^ 2 + 2 * (2 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 23).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        exact htot.trans (mul_le_mul_of_nonneg_right hbig hpow40_pos.le)
      refine ⟨iStar, ?_, hbound2, hbound3⟩
      have hbig : (84 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 1400 := (by norm_num : (84 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 11).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact hbound1.trans (mul_le_mul_of_nonneg_right hbig hpow80_pos.le)
  -- Assemble all parts of Theorem 1.2
  obtain ⟨pMax, hpMax, hMax_eq, _⟩ := maximumEntropy_attained (m + 1) r
  have hM_ge : Real.log (shannonZ (m + 1) r) ≤ maximumEntropy (m + 1) r :=
    shannon_candidate_lower_bound (m + 1) r (by omega) (by omega)
  have hM_sub_le : maximumEntropy (m + 1) r - Real.log (shannonZ (m + 1) r) ≤
      (3 * 10 ^ 9 : ℝ) * N ^ (-(41 : ℝ) / 40) := by
    rw [← hMax_eq]
    exact (hcand pMax hpMax (hMax_eq ▸ hM_ge)).1
  have hM_lead : |maximumEntropy (m + 1) r - shannonLeading (m + 1) r| ≤
      (10 : ℝ) ^ 1400 * N ^ (-(41 : ℝ) / 40) := by
    have hZ := shannon_normalizer_asymptotic (m + 1) r (by omega) hr
    have h1 : |maximumEntropy (m + 1) r - shannonLeading (m + 1) r| ≤
        |maximumEntropy (m + 1) r - Real.log (shannonZ (m + 1) r)| +
        |Real.log (shannonZ (m + 1) r) - shannonLeading (m + 1) r| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (maximumEntropy (m + 1) r - Real.log (shannonZ (m + 1) r))
        (Real.log (shannonZ (m + 1) r) - shannonLeading (m + 1) r)
    rw [abs_of_nonneg (sub_nonneg.mpr hM_ge)] at h1
    have h2 : 40967 / N ^ 2 ≤ 40967 * N ^ (-(41 : ℝ) / 40) := by
      have := mul_le_mul_of_nonneg_left hinvN2_le_41 (by norm_num : (0 : ℝ) ≤ 40967)
      linarith only [this, show 40967 * (1 / N ^ 2) = 40967 / N ^ 2 by ring]
    have hbig : (3 * 10 ^ 9 + 40967 : ℝ) ≤ (10 : ℝ) ^ 1400 := (by norm_num : (3 * 10 ^ 9 + 40967 : ℝ) ≤ (10 : ℝ) ^ 10).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsum_le : |maximumEntropy (m + 1) r - shannonLeading (m + 1) r| ≤
        (3 * 10 ^ 9 + 40967 : ℝ) * N ^ (-(41 : ℝ) / 40) := by
      linarith only [h1, hM_sub_le, hZ, h2]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hbig hpow41_pos.le)
  refine ⟨⟨sub_nonneg.mpr hM_ge, ?_, hM_lead⟩, fun p hp hH => (hcand p hp hH).2⟩
  have hbig : (3 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 1400 := (by norm_num : (3 * 10 ^ 9 : ℝ) ≤ (10 : ℝ) ^ 10).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact hM_sub_le.trans (mul_le_mul_of_nonneg_right hbig hpow41_pos.le)

end BoundedSumEntropy
