import BoundedSumEntropy.PerturbedBinomialScore

/-!
# Section 5 & Theorem 1.1: Eventual exactness of the Shannon entropy maximum

This file proves **Theorem 1.1** of the manuscript:
There exists an absolute constant `C > 0` such that for all `r ≥ 2` and `n ≥ C * r^8`:
1. `maximumEntropy n r = Real.log (shannonZ n r)`, and
2. A tuple `p ∈ inputSimplex n r` attains `independentEntropy p = Real.log (shannonZ n r)`
   if and only if there is a distinguished index `i : Fin n` such that `p i` is the
   distinguished law `f_{n,r}` of equation (2) and `p j` is the fair endpoint law for all `j ≠ i`.
-/

noncomputable section

open Finset Polynomial
open scoped Polynomial BigOperators

namespace BoundedSumEntropy

private theorem sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have hpt (i j : ι) : (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, sq]
    ring
  linarith only [hnn, hid]

/-! ### 1. Combinatorial tail bounds for independent Bernoulli indicators -/

/-- Exact mixture weight of a subset `S ⊆ Fin m` of interior ordinary inputs. -/
private def subsetWeight {m : ℕ} (t : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∏ i ∈ S, t i) * (∏ i ∈ univ \ S, (1 - t i))

private theorem subsetWeight_nonneg {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (S : Finset (Fin m)) :
    0 ≤ subsetWeight t S :=
  mul_nonneg (prod_nonneg fun i _ => (ht i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (ht i).2)

/-- Binomial tail bound: for independent events with probabilities `t_i ∈ [0, 1]` and sum `τ`,
the probability that at least `k` events occur is at most `τ^k / k!`. -/
private theorem subsetWeight_tail_le :
    ∀ (m k : ℕ) (t : Fin m → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
      (∑ S : Finset (Fin m), if k ≤ S.card then subsetWeight t S else 0) ≤
        (∑ i, t i) ^ k / (k.factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro k t _
    rcases k with _ | k
    · simp [subsetWeight, Finset.eq_empty_of_isEmpty]
    · simp [Finset.eq_empty_of_isEmpty]
  | succ m ih =>
    intro k t ht
    let t' : Fin m → ℝ := fun i => t i.succ
    let a : ℝ := t 0
    have ha : 0 ≤ a ∧ a ≤ 1 := ht 0
    have ht' : ∀ i, 0 ≤ t' i ∧ t' i ≤ 1 := fun i => ht i.succ
    -- Partition subsets `S ⊆ Fin (m+1)` according to whether `0 ∈ S`
    let f0 (S : Finset (Fin m)) : Finset (Fin (m + 1)) := S.map (Fin.succEmb m)
    let f1 (S : Finset (Fin m)) : Finset (Fin (m + 1)) := insert 0 (S.map (Fin.succEmb m))
    have hsplit (g : Finset (Fin (m + 1)) → ℝ) :
        (∑ S : Finset (Fin (m + 1)), g S) =
        (∑ S : Finset (Fin m), g (f0 S)) + (∑ S : Finset (Fin m), g (f1 S)) := by
      have hpart : (univ : Finset (Finset (Fin (m + 1)))) =
          (univ.image f0) ∪ (univ.image f1) := by
        ext S; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · right
          refine ⟨S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), ?_⟩
          ext x
          cases x using Fin.cases with
          | zero => simp [f1, h0]
          | succ j => simp only [f1, mem_insert, mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]; exact Finset.mem_preimage
        · left
          refine ⟨S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), ?_⟩
          ext x
          cases x using Fin.cases with
          | zero => simp [f0, h0]
          | succ j => simp only [f0, mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]; exact Finset.mem_preimage
      have hdisj : Disjoint (univ.image f0) (univ.image f1) := by
        rw [disjoint_left]
        rintro S hS0 hS1
        rw [mem_image] at hS0 hS1
        obtain ⟨A, _, rfl⟩ := hS0
        obtain ⟨B, _, hAB⟩ := hS1
        have h0in : (0 : Fin (m + 1)) ∈ f1 B := mem_insert_self _ _
        rw [hAB] at h0in
        simp [f0, Fin.succEmb] at h0in
      have hinj0 : Function.Injective f0 := by
        intro A B hAB; ext x
        have := Finset.ext_iff.mp hAB x.succ
        simpa [f0, Fin.succEmb] using this
      have hinj1 : Function.Injective f1 := by
        intro A B hAB; ext x
        have := Finset.ext_iff.mp hAB x.succ
        simpa [f1, Fin.succEmb] using this
      rw [hpart, sum_union hdisj, sum_image (fun _ _ _ _ h => hinj0 h),
        sum_image (fun _ _ _ _ h => hinj1 h)]
    have hw0 (S : Finset (Fin m)) : subsetWeight t (f0 S) = (1 - a) * subsetWeight t' S := by
      unfold subsetWeight
      have hp1 : ∏ i ∈ f0 S, t i = ∏ i ∈ S, t' i := by
        rw [prod_map]; rfl
      have hcompl : univ \ f0 S = insert 0 ((univ \ S).map (Fin.succEmb m)) := by
        ext x; cases x using Fin.cases with
        | zero => simp [f0, Fin.succEmb]
        | succ j => simp [f0, Fin.succEmb]
      have h0not : (0 : Fin (m + 1)) ∉ (univ \ S).map (Fin.succEmb m) := by simp [Fin.succEmb]
      rw [hp1, hcompl, prod_insert h0not, prod_map]
      change (∏ i ∈ S, t' i) * ((1 - a) * ∏ i ∈ univ \ S, (1 - t' i)) = _
      ring
    have hw1 (S : Finset (Fin m)) : subsetWeight t (f1 S) = a * subsetWeight t' S := by
      unfold subsetWeight
      have h0not : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by simp [Fin.succEmb]
      have hp1 : ∏ i ∈ f1 S, t i = a * ∏ i ∈ S, t' i := by
        dsimp [f1]; rw [prod_insert h0not, prod_map]; rfl
      have hcompl : univ \ f1 S = (univ \ S).map (Fin.succEmb m) := by
        ext x; cases x using Fin.cases with
        | zero => simp [f1]
        | succ j => simp [f1, Fin.succEmb]
      rw [hp1, hcompl, prod_map]
      change a * (∏ i ∈ S, t' i) * (∏ i ∈ univ \ S, (1 - t' i)) = _
      ring
    have hc0 (S : Finset (Fin m)) : (f0 S).card = S.card := card_map _
    have hc1 (S : Finset (Fin m)) : (f1 S).card = S.card + 1 := by
      dsimp [f1]; rw [card_insert_of_notMem (by simp [Fin.succEmb]), card_map]
    rw [hsplit]
    simp_rw [hw0, hw1, hc0, hc1]
    rcases k with _ | k
    · -- `k = 0`: total sum is `1`
      simp only [zero_le, ite_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hsum_eq : (∑ S : Finset (Fin m), (1 - a) * subsetWeight t' S) +
          (∑ S : Finset (Fin m), a * subsetWeight t' S) =
          ∑ S : Finset (Fin m), subsetWeight t' S := by
        rw [← mul_sum, ← mul_sum]; ring
      rw [hsum_eq]
      simpa using ih 0 t' ht'
    · -- `k + 1`: `(1 - a) * tail(k+1) + a * tail(k) ≤ tail(k+1) + a * tail(k) ≤ (s + a)^(k+1) / (k+1)!`
      have h1 : (∑ S : Finset (Fin m), if k + 1 ≤ S.card then (1 - a) * subsetWeight t' S else 0) ≤
          ∑ S : Finset (Fin m), if k + 1 ≤ S.card then subsetWeight t' S else 0 := by
        apply sum_le_sum; intro S _
        split_ifs
        · exact (mul_le_mul_of_nonneg_right (by linarith [ha.1]) (subsetWeight_nonneg ht' S)).trans_eq (one_mul _)
        · exact le_rfl
      have h2 : (∑ S : Finset (Fin m), if k + 1 ≤ S.card + 1 then a * subsetWeight t' S else 0) =
          a * (∑ S : Finset (Fin m), if k ≤ S.card then subsetWeight t' S else 0) := by
        rw [mul_sum]; apply sum_congr rfl; intro S _
        have : k + 1 ≤ S.card + 1 ↔ k ≤ S.card := by omega
        by_cases h : k ≤ S.card <;> simp [this, h]
      let s := ∑ i : Fin m, t' i
      have hs0 : 0 ≤ s := sum_nonneg fun i _ => (ht' i).1
      have hsum_t : (∑ i : Fin (m + 1), t i) = s + a := by
        rw [Fin.sum_univ_succ]; exact add_comm a s
      have hbinom : s ^ (k + 1) / ((k + 1).factorial : ℝ) + a * (s ^ k / (k.factorial : ℝ)) ≤
          (s + a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
        have hlhs : s ^ (k + 1) / ((k + 1).factorial : ℝ) + a * (s ^ k / (k.factorial : ℝ)) =
            (s ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a * s ^ k) / ((k + 1).factorial : ℝ) := by
          rw [hfac]; field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), (by positivity : (k.factorial : ℝ) ≠ 0)]
        rw [hlhs]
        apply div_le_div_of_nonneg_right _ hfac_pos.le
        -- `(s + a)^(k+1) ≥ s^(k+1) + (k+1) * a * s^k` by induction on `k`
        have hpow : ∀ n : ℕ, s ^ n + (n : ℝ) * a * s ^ (n - 1) ≤ (s + a) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rcases n with _ | n
            · simp
            · rw [pow_succ, show (n + 1 + 1 : ℕ) - 1 = n + 1 by omega]
              have hstep : (s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * s ^ n) * (s + a) ≤
                  (s + a) ^ (n + 1) * (s + a) :=
                mul_le_mul_of_nonneg_right (by simpa using ihn) (by linarith [hs0, ha.1])
              have hrem : 0 ≤ ((n + 1 : ℕ) : ℝ) * a ^ 2 * s ^ n := by positivity
              have halg : (s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * s ^ n) * (s + a) =
                  s ^ (n + 1 + 1) + ((n + 1 + 1 : ℕ) : ℝ) * a * s ^ (n + 1) +
                    ((n + 1 : ℕ) : ℝ) * a ^ 2 * s ^ n := by
                push_cast; ring
              rw [pow_succ s (n + 1)] at halg
              rw [pow_succ (s + a) (n + 1)]
              linarith only [hstep, hrem, halg]
        simpa using hpow (k + 1)
      have ih1 := ih (k + 1) t' ht'
      have ih0 := ih k t' ht'
      rw [h2, hsum_t]
      calc _ ≤ (∑ S : Finset (Fin m), if k + 1 ≤ S.card then subsetWeight t' S else 0) +
              a * (∑ S : Finset (Fin m), if k ≤ S.card then subsetWeight t' S else 0) :=
            add_le_add h1 le_rfl
        _ ≤ s ^ (k + 1) / ((k + 1).factorial : ℝ) + a * (s ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 ha.1)
        _ ≤ (s + a) ^ (k + 1) / ((k + 1).factorial : ℝ) := hbinom

/-! ### 2. Residue shift KL bound -/

/-- For any positive distribution `ρ : Fin r → ℝ` with `min ρ ≥ 1/(2r)` and `TV(ρ, u) = ε`,
shifting `ρ` by any `y : ℕ` incurs relative entropy at most `32 * r * ε^2`. -/
private theorem residue_shift_kl_le {r : ℕ} (hr : 0 < r) (ρ : Fin r → ℝ)
    (hρ_lo : ∀ j : Fin r, 1 / (2 * (r : ℝ)) ≤ ρ j) (hρ_sum : ∑ j, ρ j = 1) (y : ℕ) :
    let ε := totalVariation ρ (uniformMass r)
    (∑ l : Fin r, ρ l * (-Real.log (ρ ⟨(l.val + y) % r, Nat.mod_lt _ hr⟩) - (-Real.log (ρ l)))) ≤
      32 * (r : ℝ) * ε ^ 2 := by
  dsimp only
  let ε := totalVariation ρ (uniformMass r)
  let σ (l : Fin r) : Fin r := ⟨(l.val + y) % r, Nat.mod_lt _ hr⟩
  have hσ_bij : Function.Bijective σ := by
    refine (Fintype.bijective_iff_injective_and_card σ).mpr ⟨?_, rfl⟩
    intro a b hab
    have h1 : (a.val + y) % r = (b.val + y) % r := congrArg Fin.val hab
    have h2 : a.val % r = b.val % r := by
      have ha : ((a.val + y) % r + (r - y % r)) % r = a.val % r := by
        rw [Nat.mod_add_mod, show a.val + y + (r - y % r) = a.val + (y + (r - y % r)) by omega]
        have hy : (y + (r - y % r)) % r = 0 := by
          rw [Nat.add_mod]; have := Nat.mod_lt y hr
          by_cases h0 : y % r = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : r - y % r < r), show y % r + (r - y % r) = r by omega, Nat.mod_self]
        rw [Nat.add_mod, hy, add_zero, Nat.mod_mod]
      have hb : ((b.val + y) % r + (r - y % r)) % r = b.val % r := by
        rw [Nat.mod_add_mod, show b.val + y + (r - y % r) = b.val + (y + (r - y % r)) by omega]
        have hy : (y + (r - y % r)) % r = 0 := by
          rw [Nat.add_mod]; have := Nat.mod_lt y hr
          by_cases h0 : y % r = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : r - y % r < r), show y % r + (r - y % r) = r by omega, Nat.mod_self]
        rw [Nat.add_mod, hy, add_zero, Nat.mod_mod]
      rw [← ha, ← hb, h1]
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
    exact Fin.ext h2
  have hρ_pos (j : Fin r) : 0 < ρ j := lt_of_lt_of_le (by positivity) (hρ_lo j)
  -- `ρ l * log (ρ l / ρ (σ l)) ≤ ρ l * (ρ l / ρ (σ l) - 1) = (ρ l - ρ (σ l))^2 / ρ (σ l) + (ρ l - ρ (σ l))`
  have hpt (l : Fin r) :
      ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) ≤
        (ρ l - ρ (σ l)) ^ 2 / ρ (σ l) + (ρ l - ρ (σ l)) := by
    have hlog : -Real.log (ρ (σ l)) - (-Real.log (ρ l)) = Real.log (ρ l / ρ (σ l)) := by
      rw [Real.log_div (hρ_pos l).ne' (hρ_pos (σ l)).ne']; ring
    rw [hlog]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hρ_pos l) (hρ_pos (σ l)))
    have h2 := mul_le_mul_of_nonneg_left h1 (hρ_pos l).le
    have h3 : ρ l * (ρ l / ρ (σ l) - 1) = (ρ l - ρ (σ l)) ^ 2 / ρ (σ l) + (ρ l - ρ (σ l)) := by
      field_simp [(hρ_pos (σ l)).ne']; ring
    linarith only [h2, h3]
  have hsum_σ : ∑ l : Fin r, ρ (σ l) = 1 := by
    rw [Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl), hρ_sum]
  have hsum_diff : ∑ l : Fin r, (ρ l - ρ (σ l)) = 0 := by
    rw [sum_sub_distrib, hρ_sum, hsum_σ, sub_self]
  have hchi : (∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2 / ρ (σ l)) ≤ 2 * (r : ℝ) * ∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum; intro l _
    rw [div_le_iff₀ (hρ_pos (σ l))]
    have h1 : 1 ≤ 2 * (r : ℝ) * ρ (σ l) := by
      have := hρ_lo (σ l)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))] at this
      linarith
    calc (ρ l - ρ (σ l)) ^ 2 = (ρ l - ρ (σ l)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (ρ l - ρ (σ l)) ^ 2 * (2 * (r : ℝ) * ρ (σ l)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * (r : ℝ) * (ρ l - ρ (σ l)) ^ 2 * ρ (σ l) := by ring
  have hl1 : ∑ l : Fin r, |ρ l - ρ (σ l)| ≤ 4 * ε := by
    have hpt1 (l : Fin r) : |ρ l - ρ (σ l)| ≤ |ρ l - uniformMass r l| + |ρ (σ l) - uniformMass r (σ l)| := by
      have hu : uniformMass r l = uniformMass r (σ l) := rfl
      have hrew : ρ l - ρ (σ l) = (ρ l - uniformMass r l) - (ρ (σ l) - uniformMass r (σ l)) := by
        rw [hu]; ring
      rw [hrew]; exact abs_sub _ _
    calc ∑ l : Fin r, |ρ l - ρ (σ l)|
        ≤ ∑ l : Fin r, (|ρ l - uniformMass r l| + |ρ (σ l) - uniformMass r (σ l)|) :=
          sum_le_sum fun l _ => hpt1 l
      _ = (∑ l : Fin r, |ρ l - uniformMass r l|) + (∑ l : Fin r, |ρ (σ l) - uniformMass r (σ l)|) :=
          sum_add_distrib
      _ = 2 * ε + 2 * ε := by
          have hbij : ∑ l : Fin r, |ρ (σ l) - uniformMass r (σ l)| = ∑ l : Fin r, |ρ l - uniformMass r l| :=
            Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)
          rw [hbij]
          unfold ε totalVariation; ring
      _ = 4 * ε := by ring
  have hl2 : ∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2 ≤ (4 * ε) ^ 2 := by
    have hsq : ∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2 ≤ (∑ l : Fin r, |ρ l - ρ (σ l)|) ^ 2 := by
      have hle (l : Fin r) : |ρ l - ρ (σ l)| ≤ ∑ j : Fin r, |ρ j - ρ (σ j)| :=
        single_le_sum (f := fun j : Fin r => |ρ j - ρ (σ j)|) (fun _ _ => abs_nonneg _) (mem_univ l)
      calc ∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2
          = ∑ l : Fin r, |ρ l - ρ (σ l)| * |ρ l - ρ (σ l)| :=
            sum_congr rfl fun l _ => by rw [← sq, sq_abs]
        _ ≤ ∑ l : Fin r, |ρ l - ρ (σ l)| * (∑ j : Fin r, |ρ j - ρ (σ j)|) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (abs_nonneg _)
        _ = (∑ l : Fin r, |ρ l - ρ (σ l)|) ^ 2 := by rw [← sum_mul, sq]
    exact hsq.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hl1 2)
  calc
    _ ≤ ∑ l : Fin r, ((ρ l - ρ (σ l)) ^ 2 / ρ (σ l) + (ρ l - ρ (σ l))) := sum_le_sum fun l _ => hpt l
    _ = (∑ l : Fin r, (ρ l - ρ (σ l)) ^ 2 / ρ (σ l)) + 0 := by rw [sum_add_distrib, hsum_diff]
    _ ≤ 2 * (r : ℝ) * (4 * ε) ^ 2 := by
        rw [add_zero]; exact hchi.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
    _ = 32 * (r : ℝ) * ε ^ 2 := by ring

/-! ### 3. Score of a polynomial against `Q` and exact mixture decomposition -/

/-- Reference score `E_P[-log Q]` for a polynomial `P` of degree `≤ (m + 1) * r`. -/
private def refScore {m r : ℕ} [NeZero r] (ρ β : Fin r → ℝ) (P : ℝ[X]) : ℝ :=
  ∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1),
    P.coeff (k * r + j.val) * (-Real.log (comparisonRefQ (m := m) ρ β j k))

private theorem gridEntropy_le_refScore {m r : ℕ} [NeZero r] (hr : 0 < r)
    {P : ℝ[X]} (hP : IsLaw ((m + 1) * r) P)
    (ρ β : Fin r → ℝ) (hρ_pos : ∀ j, 0 < ρ j) (hρ_sum : ∑ j, ρ j = 1)
    (hβ : ∀ j, 0 < β j ∧ β j < 1) :
    gridEntropy (m + 1) r P ≤ refScore (m := m) ρ β P := by
  -- Use `tangent_le` on every cell `(j, k)` with `k ≤ rowDegree m j`
  have hQ_pos (j : Fin r) (k : ℕ) (hk : k ≤ rowDegree m j) : 0 < comparisonRefQ (m := m) ρ β j k :=
    mul_pos (hρ_pos j) (biasedBinMass_pos hk (hβ j).1 (hβ j).2)
  have hQ_sum : (∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), comparisonRefQ (m := m) ρ β j k) = 1 := by
    simp_rw [comparisonRefQ, ← mul_sum, biasedBinMass_sum, mul_one, hρ_sum]
  have hP_sum : (∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), P.coeff (k * r + j.val)) = 1 := by
    have hgrid_sum := gridRows_sum hr hP
    rw [← hgrid_sum]
    apply sum_congr rfl; intro j _
    unfold rowMass gridRows
    by_cases hj : j = 0
    · subst hj; simp only [rowDegree]
      exact (Fin.sum_univ_eq_sum_range (fun k => P.coeff (k * r + (0 : Fin r).val)) (m + 2)).symm
    · simp only [rowDegree, hj, ite_false]
      symm
      rw [Fin.sum_univ_eq_sum_range (fun k => P.coeff (k * r + j.val)) (m + 2), sum_range_succ]
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hgt : (m + 1) * r < (m + 1) * r + j.val := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hgt), add_zero]
  have hH_eq : gridEntropy (m + 1) r P =
      ∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), Real.negMulLog (P.coeff (k * r + j.val)) := by
    unfold gridEntropy entropy
    apply sum_congr rfl; intro j _
    change ∑ k : Fin (m + 2), Real.negMulLog (P.coeff (k.val * r + j.val)) = _
    by_cases hj : j = 0
    · subst hj; simp only [rowDegree]
      exact Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog (P.coeff (k * r + (0 : Fin r).val))) (m + 2)
    · simp only [rowDegree, hj, ite_false]
      rw [Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog (P.coeff (k * r + j.val))) (m + 2), sum_range_succ]
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hgt : (m + 1) * r < (m + 1) * r + j.val := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt hgt), Real.negMulLog_zero, add_zero]
  have htang : (∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1),
      (Real.negMulLog (P.coeff (k * r + j.val)) +
        P.coeff (k * r + j.val) * Real.log (comparisonRefQ (m := m) ρ β j k))) ≤
      ∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1),
        (comparisonRefQ (m := m) ρ β j k - P.coeff (k * r + j.val)) :=
    sum_le_sum fun j _ => sum_le_sum fun k hk =>
      tangent_le (hP.nonneg _) (hQ_pos j k (by simp only [mem_range] at hk; omega))
  simp_rw [sum_add_distrib, sum_sub_distrib] at htang
  rw [hQ_sum, hP_sum, sub_self] at htang
  rw [hH_eq]; unfold refScore
  simp_rw [mul_neg, sum_neg_distrib]
  linarith only [htang]

/-- Conditioning on the distinguished residue `l : Fin r`, the reference score of
`pStar * X ^ s * (∏ k ∈ T, q_end k)` (where `T ⊆ Fin m` is the set of unreplaced ordinary coins
and `s` is the sum of the deterministic interior replacements) splits explicitly by residue `l`. -/
private theorem refScore_of_fixed_replacements {m r : ℕ} [NeZero r] (hr : 0 < r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (a_ord : Fin m → ℝ) (ha_ord : ∀ k, 0 ≤ a_ord k ∧ a_ord k ≤ 1)
    (T : Finset (Fin m)) (s : ℕ) (hs : s + T.card * r ≤ m * r)
    (ρ β : Fin r → ℝ) (hρ_pos : ∀ j, 0 < ρ j) (hβ : ∀ j, 0 < β j ∧ β j < 1) :
    let q_end (k : Fin m) : ℝ[X] := C (1 - a_ord k) + C (a_ord k) * X ^ r
    let a := endpointBias r pStar
    let P_T : ℝ[X] := ∏ k ∈ T, coinPoly (a_ord k)
    refScore (m := m) ρ β (pStar * (X ^ s * ∏ k ∈ T, q_end k)) =
      ∑ l : Fin r, singleResidueMass r pStar l *
        (let j : Fin r := ⟨(l.val + s) % r, Nat.mod_lt _ hr⟩
         let c_l : ℕ := (l.val + s) / r
         let Q_l : ℝ[X] := X ^ c_l * (if l = 0 then coinPoly a * P_T else P_T)
         (-Real.log (ρ j)) +
           ∑ k ∈ range (rowDegree m j + 1),
             Q_l.coeff k * (-Real.log (biasedBinMass (rowDegree m j) (β j) k))) := by
  dsimp only
  let q_end (k : Fin m) : ℝ[X] := C (1 - a_ord k) + C (a_ord k) * X ^ r
  let a := endpointBias r pStar
  let P_T : ℝ[X] := ∏ k ∈ T, coinPoly (a_ord k)
  have hPT_law : IsLaw T.card P_T := by
    simpa [P_T] using IsLaw.prod (s := T) (fun k _ => coinPoly_isLaw (ha_ord k).1 (ha_ord k).2)
  have hQ_comp : (∏ k ∈ T, q_end k) = P_T.comp (X ^ r) := by
    dsimp [P_T]; rw [Polynomial.prod_comp]
    apply prod_congr rfl; intro k _
    rw [coinPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hcomp_coeff (u : ℕ) : (P_T.comp (X ^ r)).coeff u = if u % r = 0 then P_T.coeff (u / r) else 0 := by
    have heq : P_T.comp (X ^ r) = ∑ t ∈ range (T.card + 1), C (P_T.coeff t) * X ^ (t * r) := by
      conv_lhs => rw [as_sum_range' P_T (T.card + 1) (Nat.lt_succ_of_le hPT_law.degree_le)]
      have hsum_comp : ∀ (S : Finset ℕ) (g : ℕ → ℝ[X]),
          (∑ t ∈ S, g t).comp (X ^ r) = ∑ t ∈ S, (g t).comp (X ^ r) := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | insert x S hx ih => rw [sum_insert hx, Polynomial.add_comp, ih, sum_insert hx]
      rw [hsum_comp]
      apply sum_congr rfl; intro t _
      rw [Polynomial.monomial_comp, ← pow_mul, mul_comm r t]
    rw [heq, finsetSum_coeff]
    by_cases hmod : u % r = 0
    · rw [ite_eq_left hmod]
      by_cases hdiv : u / r ≤ T.card
      · rw [sum_eq_single (u / r)]
        · have heq_sr : u = u / r * r := by
            have hdm := Nat.div_add_mod u r; rw [hmod, add_zero, mul_comm] at hdm; exact hdm.symm
          rw [coeff_C_mul_X_pow, ite_eq_left heq_sr]
        · intro t _ ht
          rw [coeff_C_mul_X_pow, ite_eq_right]
          intro he; apply ht; exact (by rw [he, Nat.mul_div_cancel _ hr] : u / r = t).symm
        · intro hm'; exact (hm' (mem_range.mpr (Nat.lt_succ_of_le hdiv))).elim
      · rw [sum_eq_zero]
        · exact (coeff_eq_zero_of_natDegree_lt (hPT_law.degree_le.trans_lt (by omega))).symm
        · intro t ht
          have ht' : t ≤ T.card := by simp only [mem_range] at ht; omega
          rw [coeff_C_mul_X_pow, ite_eq_right]
          intro he; have : u / r = t := by rw [he, Nat.mul_div_cancel _ hr]
          omega
    · rw [ite_eq_right hmod]
      apply sum_eq_zero; intro t _
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro he; exact hmod (by rw [he, Nat.mul_mod_left])
  -- Bijection `σ(l) = (l + s) % r` on `Fin r`
  let σ (l : Fin r) : Fin r := ⟨(l.val + s) % r, Nat.mod_lt _ hr⟩
  have hσ_bij : Function.Bijective σ := by
    refine (Fintype.bijective_iff_injective_and_card σ).mpr ⟨?_, rfl⟩
    intro x y hxy
    have h1 : (x.val + s) % r = (y.val + s) % r := congrArg Fin.val hxy
    have hs_inv : (s + (r - s % r)) % r = 0 := by
      rw [Nat.add_mod]; have := Nat.mod_lt s hr
      by_cases h0 : s % r = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : r - s % r < r), show s % r + (r - s % r) = r by omega, Nat.mod_self]
    have hx : ((x.val + s) % r + (r - s % r)) % r = x.val % r := by
      rw [Nat.mod_add_mod, show x.val + s + (r - s % r) = x.val + (s + (r - s % r)) by omega,
        Nat.add_mod, hs_inv, add_zero, Nat.mod_mod]
    have hy : ((y.val + s) % r + (r - s % r)) % r = y.val % r := by
      rw [Nat.mod_add_mod, show y.val + s + (r - s % r) = y.val + (s + (r - s % r)) by omega,
        Nat.add_mod, hs_inv, add_zero, Nat.mod_mod]
    have h2 : x.val % r = y.val % r := by rw [← hx, ← hy, h1]
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h2
    exact Fin.ext h2
  -- Compute the coefficient of `pStar * (X ^ s * P_T.comp (X ^ r))` at `k * r + (σ l).val`
  have hcoeff_cell (l : Fin r) (k : ℕ) :
      (pStar * (X ^ s * ∏ i ∈ T, q_end i)).coeff (k * r + (σ l).val) =
        singleResidueMass r pStar l *
          (X ^ ((l.val + s) / r) * (if l = 0 then coinPoly a * P_T else P_T)).coeff k := by
    have hant := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => pStar.coeff u * (X ^ s * P_T.comp (X ^ r)).coeff v) (k * r + (σ l).val)
    rw [hQ_comp, coeff_mul]; rw [hant]
    let c_l := (l.val + s) / r
    have hls_eq : l.val + s = c_l * r + (σ l).val := by
      have := Nat.div_add_mod (l.val + s) r
      dsimp [c_l, σ]; linarith
    have hterm (u : ℕ) (hu : u ∈ range (k * r + (σ l).val + 1)) :
        pStar.coeff u * (X ^ s * P_T.comp (X ^ r)).coeff (k * r + (σ l).val - u) =
        if u = l.val then
          pStar.coeff l.val * (if c_l ≤ k then P_T.coeff (k - c_l) else 0)
        else if l = 0 ∧ u = r then
          pStar.coeff r * (if c_l + 1 ≤ k then P_T.coeff (k - (c_l + 1)) else 0)
        else 0 := by
      have hu' : u ≤ k * r + (σ l).val := by simp only [mem_range] at hu; omega
      rw [coeff_X_pow_mul']
      by_cases hul : u = l.val
      · rw [ite_eq_left hul, hul]
        by_cases hle : s ≤ k * r + (σ l).val - l.val
        · have hck : c_l ≤ k := Nat.le_of_mul_le_mul_right (by omega : c_l * r ≤ k * r) hr
          have hsub : k * r + (σ l).val - l.val - s = (k - c_l) * r := by
            rw [Nat.sub_mul]; omega
          rw [ite_eq_left hle, hcomp_coeff, hsub, Nat.mul_mod_left, ite_eq_left rfl,
            Nat.mul_div_cancel _ hr, ite_eq_left hck]
        · have hck : ¬c_l ≤ k := by intro h; have : c_l * r ≤ k * r := Nat.mul_le_mul_right r h; omega
          rw [ite_eq_right hle, ite_eq_right hck]
      · rw [ite_eq_right hul]
        by_cases hlr : l = 0 ∧ u = r
        · rw [ite_eq_left hlr, hlr.2]
          have hl0 : l.val = 0 := congrArg Fin.val hlr.1
          by_cases hle : s ≤ k * r + (σ l).val - r
          · have hck : c_l + 1 ≤ k := Nat.le_of_mul_le_mul_right (by rw [add_mul, one_mul]; omega : (c_l + 1) * r ≤ k * r) hr
            have hsub : k * r + (σ l).val - r - s = (k - (c_l + 1)) * r := by
              rw [Nat.sub_mul, add_mul, one_mul]; omega
            rw [ite_eq_left hle, hcomp_coeff, hsub, Nat.mul_mod_left, ite_eq_left rfl,
              Nat.mul_div_cancel _ hr, ite_eq_left hck]
          · have hck : ¬c_l + 1 ≤ k := by intro h; have : (c_l + 1) * r ≤ k * r := Nat.mul_le_mul_right r h; rw [add_mul, one_mul] at this; omega
            rw [ite_eq_right hle, ite_eq_right hck]
        · rw [ite_eq_right hlr]
          by_cases hgt : r < u
          · rw [coeff_eq_zero_of_natDegree_lt (hpStar.degree_le.trans_lt hgt), zero_mul]
          · by_cases hle : s ≤ k * r + (σ l).val - u
            · rw [ite_eq_left hle, hcomp_coeff]
              have hmod_ne : (k * r + (σ l).val - u - s) % r ≠ 0 := by
                intro h0
                have htot : u + s + (k * r + (σ l).val - u - s) = k * r + (σ l).val := by omega
                have hmod : (u + s) % r = (σ l).val := by
                  calc (u + s) % r = (u + s + (k * r + (σ l).val - u - s)) % r := by
                        rw [Nat.add_mod (u + s), h0, add_zero, Nat.mod_mod]
                    _ = (k * r + (σ l).val) % r := by rw [htot]
                    _ = (σ l).val := by
                        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (σ l).isLt]
                have hmod2 : (u + s) % r = (l.val + s) % r := hmod
                have hu_mod : u % r = l.val := by
                  have hs_inv : (s + (r - s % r)) % r = 0 := by
                    rw [Nat.add_mod]; have := Nat.mod_lt s hr
                    by_cases h0 : s % r = 0
                    · simp [h0]
                    · rw [Nat.mod_eq_of_lt (by omega : r - s % r < r), show s % r + (r - s % r) = r by omega, Nat.mod_self]
                  have h1 : ((u + s) % r + (r - s % r)) % r = u % r := by
                    rw [Nat.mod_add_mod, show u + s + (r - s % r) = u + (s + (r - s % r)) by omega,
                      Nat.add_mod, hs_inv, add_zero, Nat.mod_mod]
                  have h2 : ((l.val + s) % r + (r - s % r)) % r = l.val % r := by
                    rw [Nat.mod_add_mod, show l.val + s + (r - s % r) = l.val + (s + (r - s % r)) by omega,
                      Nat.add_mod, hs_inv, add_zero, Nat.mod_mod]
                  rw [← h1, hmod2, h2, Nat.mod_eq_of_lt l.isLt]
                rcases eq_or_lt_of_le (show u ≤ r by omega) with rfl | hur
                · rw [Nat.mod_self] at hu_mod
                  exact hlr ⟨Fin.ext hu_mod.symm, rfl⟩
                · rw [Nat.mod_eq_of_lt hur] at hu_mod
                  exact hul hu_mod
              rw [ite_eq_right hmod_ne, mul_zero]
            · rw [ite_eq_right hle, mul_zero]
    rw [sum_congr rfl hterm]
    -- Split the sum into the `u = l.val` term and the `l = 0 ∧ u = r` term
    have hsplit_u (u : ℕ) :
        (if u = l.val then pStar.coeff l.val * (if c_l ≤ k then P_T.coeff (k - c_l) else 0)
         else if l = 0 ∧ u = r then pStar.coeff r * (if c_l + 1 ≤ k then P_T.coeff (k - (c_l + 1)) else 0)
         else 0) =
        (if u = l.val then pStar.coeff l.val * (if c_l ≤ k then P_T.coeff (k - c_l) else 0) else 0) +
        (if l = 0 ∧ u = r then pStar.coeff r * (if c_l + 1 ≤ k then P_T.coeff (k - (c_l + 1)) else 0) else 0) := by
      by_cases h1 : u = l.val
      · have h2 : ¬(l = 0 ∧ u = r) := by rintro ⟨hl0, rfl⟩; have := congrArg Fin.val hl0; omega
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
      · simp only [h1, ite_false, zero_add]
    simp_rw [hsplit_u, sum_add_distrib]
    have hsum1 : (∑ u ∈ range (k * r + (σ l).val + 1),
        if u = l.val then pStar.coeff l.val * (if c_l ≤ k then P_T.coeff (k - c_l) else 0) else 0) =
        pStar.coeff l.val * (if c_l ≤ k then P_T.coeff (k - c_l) else 0) := by
      by_cases hck : c_l ≤ k
      · rw [sum_eq_single l.val]
        · simp
        · intro u _ hu; rw [ite_eq_right hu]
        · intro hm'; exact (hm' (mem_range.mpr (by nlinarith))).elim
      · rw [ite_eq_right hck, mul_zero, sum_eq_zero]
        intro u _; split_ifs <;> simp
    have hsum2 : (∑ u ∈ range (k * r + (σ l).val + 1),
        if l = 0 ∧ u = r then pStar.coeff r * (if c_l + 1 ≤ k then P_T.coeff (k - (c_l + 1)) else 0) else 0) =
        if l = 0 then pStar.coeff r * (if c_l + 1 ≤ k then P_T.coeff (k - (c_l + 1)) else 0) else 0 := by
      by_cases hl0 : l = 0
      · subst hl0
        simp only [true_and, ite_true]
        by_cases hck : c_l + 1 ≤ k
        · rw [sum_eq_single r]
          · simp
          · intro u _ hu; rw [ite_eq_right hu]
          · intro hm'; have hls0 : s = c_l * r + (σ 0).val := by simpa using hls_eq
            exact (hm' (mem_range.mpr (by nlinarith))).elim
        · rw [ite_eq_right hck, mul_zero, sum_eq_zero]
          intro u _; split_ifs <;> simp
      · simp [hl0]
    rw [hsum1, hsum2, coeff_X_pow_mul']
    by_cases hl0 : l = 0
    · subst hl0
      simp only [ite_true, Fin.val_zero]
      have hρ0 : pStar.coeff 0 = singleResidueMass r pStar 0 * (1 - a) ∧
          pStar.coeff r = singleResidueMass r pStar 0 * a := by
        have hm := endpointBias_matches_endpoints hr hpStar
        have htot := hpStar.sum_coeff
        have hsplit : (∑ k ∈ range (r + 1), pStar.coeff k) =
            pStar.coeff 0 + pStar.coeff r + interiorMass r pStar := by
          unfold interiorMass
          rw [sum_range_succ]
          have hmid : (∑ k ∈ range (r + 1), if 0 < k ∧ k < r then pStar.coeff k else 0) =
              ∑ k ∈ range (r - 1), pStar.coeff (k + 1) := by
            rw [sum_range_succ]
            simp only [lt_self_iff_false, and_false, ite_false, add_zero]
            have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
            rw [hrange, sum_range_succ']
            simp only [lt_self_iff_false, false_and, ite_false, add_zero]
            apply sum_congr rfl; intro k hk
            have hk' : k < r - 1 := mem_range.mp hk
            simp [show 0 < k + 1 by omega, show k + 1 < r by omega]
          have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
          rw [hmid]; conv_lhs => rw [hrange, sum_range_succ']
          ring
        have hsum : 1 - interiorMass r pStar = singleResidueMass r pStar 0 := by
          unfold singleResidueMass; simp only [Fin.val_zero, ite_true]; linarith
        rw [hsum] at hm; exact hm
      have hcl0 : (0 + s) / r = c_l := rfl
      rw [hρ0.1, hρ0.2, hcl0, coinPoly, add_mul, coeff_add, mul_assoc (C a), coeff_C_mul, coeff_C_mul]
      by_cases hck : c_l ≤ k
      · rw [ite_eq_left hck, ite_eq_left hck]
        by_cases hck1 : c_l + 1 ≤ k
        · have hsub1 : k - c_l = (k - (c_l + 1)) + 1 := by omega
          rw [ite_eq_left hck1, hsub1, coeff_X_mul]; ring
        · have heq : k - c_l = 0 := by omega
          rw [ite_eq_right hck1, heq, coeff_X_mul_zero]; ring
      · have hck1 : ¬c_l + 1 ≤ k := by omega
        rw [ite_eq_right hck, ite_eq_right hck1, ite_eq_right hck]; ring
    · simp only [hl0, ite_false, add_zero]
      have hl_ne0 : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
      unfold singleResidueMass; rw [ite_eq_right hl_ne0]
  -- Now sum over `j = σ l` using the bijection `hσ_bij`
  unfold refScore
  rw [← Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]
  apply sum_congr rfl; intro l _
  rw [sum_congr rfl fun k _ => by rw [hcoeff_cell l k, mul_assoc], ← mul_sum]
  congr 1
  -- Split `-log (Q (σ l) k) = -log (ρ (σ l)) + (-log (biasedBinMass ...))`
  let j := σ l
  let c_l := (l.val + s) / r
  let Q_l : ℝ[X] := X ^ c_l * (if l = 0 then coinPoly a * P_T else P_T)
  have hQ_law : IsLaw (rowDegree m j) Q_l := by
    have hdeg_inner : (if l = 0 then coinPoly a * P_T else P_T).natDegree ≤ (if l = 0 then 1 else 0) + T.card := by
      split_ifs with hl0
      · exact natDegree_mul_le.trans (add_le_add (coinPoly_isLaw (endpointBias_in_unit hpStar).1 (endpointBias_in_unit hpStar).2).degree_le hPT_law.degree_le)
      · simpa using hPT_law.degree_le
    have hdeg_le : c_l + ((if l = 0 then 1 else 0) + T.card) ≤ rowDegree m j := by
      have hls_eq : l.val + s = c_l * r + j.val := by
        have := Nat.div_add_mod (l.val + s) r; dsimp [c_l, j, σ]; linarith
      unfold rowDegree
      by_cases hj0 : j = 0
      · rw [ite_eq_left hj0]
        have hjv : j.val = 0 := congrArg Fin.val hj0
        split_ifs with hl0
        · have hlv : l.val = 0 := congrArg Fin.val hl0
          have : (c_l + T.card) * r ≤ m * r := by rw [add_mul]; omega
          have : c_l + T.card ≤ m := Nat.le_of_mul_le_mul_right this hr
          omega
        · have : (c_l + T.card) * r ≤ m * r + l.val := by rw [add_mul]; omega
          have : c_l + T.card ≤ m + 1 := by
            have := l.isLt
            have : (c_l + T.card) * r < (m + 1) * r := by rw [add_mul, add_mul, one_mul]; omega
            have : c_l + T.card < m + 1 := Nat.lt_of_mul_lt_mul_right this
            omega
          omega
      · rw [ite_eq_right hj0]
        have hjv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        split_ifs with hl0
        · have hlv : l.val = 0 := congrArg Fin.val hl0
          have : (c_l + T.card) * r + j.val ≤ m * r := by rw [add_mul]; omega
          have : (c_l + T.card) * r < m * r := by omega
          have : c_l + T.card < m := Nat.lt_of_mul_lt_mul_right this
          omega
        · have : (c_l + T.card) * r + j.val ≤ m * r + l.val := by rw [add_mul]; omega
          have : (c_l + T.card) * r < (m + 1) * r := by rw [add_mul, add_mul, one_mul]; have := l.isLt; omega
          have : c_l + T.card < m + 1 := Nat.lt_of_mul_lt_mul_right this
          omega
    refine ⟨(natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le c_l) hdeg_inner)).trans hdeg_le, ?_, ?_⟩
    · intro k; dsimp [Q_l]; rw [coeff_X_pow_mul']
      split_ifs
      · exact ((coinPoly_isLaw (endpointBias_in_unit hpStar).1 (endpointBias_in_unit hpStar).2).mul hPT_law).nonneg _
      · exact hPT_law.nonneg _
      · exact le_rfl
    · simp only [Q_l, eval_mul, eval_pow, eval_X, one_pow, one_mul]
      split_ifs
      · rw [eval_mul, (coinPoly_isLaw (endpointBias_in_unit hpStar).1 (endpointBias_in_unit hpStar).2).eval_one,
          hPT_law.eval_one, one_mul]
      · exact hPT_law.eval_one
  have hlog_split (k : ℕ) (hk : k ∈ range (rowDegree m j + 1)) :
      Q_l.coeff k * (-Real.log (comparisonRefQ (m := m) ρ β j k)) =
        Q_l.coeff k * (-Real.log (ρ j)) +
          Q_l.coeff k * (-Real.log (biasedBinMass (rowDegree m j) (β j) k)) := by
    have hk' : k ≤ rowDegree m j := by simp only [mem_range] at hk; omega
    have hb_pos := biasedBinMass_pos hk' (hβ j).1 (hβ j).2
    unfold comparisonRefQ
    rw [Real.log_mul (hρ_pos j).ne' hb_pos.ne']
    ring
  rw [sum_congr rfl hlog_split, sum_add_distrib, ← sum_mul, hQ_law.sum_coeff, one_mul]

/-! ### 4. Regime bounds on `refScore` differences -/

/-- Convenience wrapper applying Lemma 5.2 to `X ^ c * ∏ k ∈ T, coinPoly (a k)` (with or without
the extra coin `coinPoly a`). -/
private theorem score_expansion_of_subset
    {m r : ℕ} [NeZero r] (hn : 16 ≤ m + 1) (hr : 2 ≤ r) (hrn : (1 + (r : ℝ)) ≤ ((m + 1 : ℕ) : ℝ))
    (a_ord : Fin m → ℝ) (ha_ord : ∀ k, 0 ≤ a_ord k ∧ a_ord k ≤ 1)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    {C_a : ℝ} (hCa : 0 ≤ C_a)
    (hbias : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) + (a - 1 / 2) ^ 2 ≤ C_a * (r : ℝ) / ((m + 1 : ℕ) : ℝ))
    (T : Finset (Fin m)) (hdrop : m - T.card ≤ 3) (c : ℕ) (hc : c ≤ 4)
    (withA : Bool) (j : Fin r) (hdeg : c + (if withA then 1 else 0) + T.card ≤ rowDegree m j)
    (β : Fin r → ℝ) (hβ_range : ∀ l, |β l - 1 / 2| ≤ 1 / 4)
    (hβ_bound : ∀ l, |β l - 1 / 2| ≤ (2 * Real.sqrt C_a + 1) * Real.sqrt r / ((m + 1 : ℕ) : ℝ)) :
    let P_T : ℝ[X] := ∏ k ∈ T, coinPoly (a_ord k)
    let Q_l : ℝ[X] := X ^ c * (if withA then coinPoly a * P_T else P_T)
    let μ := (c : ℝ) + (if withA then a else 0) + ∑ k ∈ T, a_ord k
    let V := (if withA then a * (1 - a) else 0) + ∑ k ∈ T, a_ord k * (1 - a_ord k)
    let K_μ : ℝ := Real.sqrt C_a + 6
    let K_V : ℝ := C_a + 6
    let K_β : ℝ := 2 * Real.sqrt C_a + 1
    |(∑ k ∈ range (rowDegree m j + 1), Q_l.coeff k * (-Real.log (biasedBinMass (rowDegree m j) (β j) k))) -
      (gaussianMain (m + 1) + (2 / ((m + 1 : ℕ) : ℝ)) *
        (V - ((m + 1 : ℕ) : ℝ) / 4 + (μ - (rowDegree m j : ℝ) * β j) ^ 2))| ≤
      (10000000000 * (1 + K_μ ^ 6 + K_V ^ 2 + K_β ^ 4)) * ((1 + (r : ℝ)) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  dsimp only
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hex_b : ∃ (M : ℕ) (b : Fin M → ℝ),
      M = (if withA then 1 else 0) + T.card ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
      (if withA then coinPoly a * ∏ k ∈ T, coinPoly (a_ord k) else ∏ k ∈ T, coinPoly (a_ord k)) = coinProd b ∧
      (∑ i : Fin M, b i) = (if withA then a else 0) + ∑ k ∈ T, a_ord k ∧
      (∑ i : Fin M, b i * (1 - b i)) = (if withA then a * (1 - a) else 0) + ∑ k ∈ T, a_ord k * (1 - a_ord k) := by
    have hTp : (∏ k ∈ T, coinPoly (a_ord k)) = ∏ i : Fin T.card, coinPoly (a_ord (eT i).val) := by
      rw [← prod_coe_sort T (fun k => coinPoly (a_ord k))]
      exact (Fintype.prod_equiv eT _ _ (fun _ => rfl)).symm
    have hTs : (∑ k ∈ T, a_ord k) = ∑ i : Fin T.card, a_ord (eT i).val := by
      rw [← sum_coe_sort T a_ord]; exact (Fintype.sum_equiv eT _ _ (fun _ => rfl)).symm
    have hTv : (∑ k ∈ T, a_ord k * (1 - a_ord k)) = ∑ i : Fin T.card, a_ord (eT i).val * (1 - a_ord (eT i).val) := by
      rw [← sum_coe_sort T (fun k => a_ord k * (1 - a_ord k))]
      exact (Fintype.sum_equiv eT _ _ (fun _ => rfl)).symm
    cases withA with
    | true =>
      refine ⟨T.card + 1, Fin.cons a (fun i => a_ord (eT i).val), by simp; omega,
        Fin.cases ha (fun i => ha_ord (eT i).val), ?_, ?_, ?_⟩
      · simp only [ite_true, hTp]; unfold coinProd; rw [Fin.prod_univ_succ]; rfl
      · simp only [ite_true, hTs]; rw [Fin.sum_univ_succ]; rfl
      · simp only [ite_true, hTv]; rw [Fin.sum_univ_succ]; rfl
    | false =>
      refine ⟨T.card, fun i => a_ord (eT i).val, by simp, fun i => ha_ord (eT i).val, ?_, ?_, ?_⟩
      · simp [hTp]; rfl
      · simp [hTs]
      · simp [hTv]
  obtain ⟨M, b, hM_eq, hb, hprod_eq, hsum_b, hvar_b⟩ := hex_b
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hT_le_m : T.card ≤ m := (card_le_univ T).trans_eq (Fintype.card_fin m)
  have hcs : |∑ k ∈ T, (a_ord k - 1 / 2)| ≤ Real.sqrt C_a * Real.sqrt r := by
    have hsum_sq : (∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) ≤ C_a * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have h1 : (∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) ≤ ∑ k : Fin m, (a_ord k - 1 / 2) ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      linarith only [h1, hbias, sq_nonneg (a - 1 / 2)]
    have hcs1 := sq_sum_le_card_mul_sum_sq' (s := T) (f := fun k => a_ord k - 1 / 2)
    have hcard_le : (T.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show T.card ≤ m + 1 by omega)
    have hsq : (∑ k ∈ T, (a_ord k - 1 / 2)) ^ 2 ≤ C_a * (r : ℝ) := by
      calc (∑ k ∈ T, (a_ord k - 1 / 2)) ^ 2
          ≤ (T.card : ℝ) * (∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) := hcs1
        _ ≤ ((m + 1 : ℕ) : ℝ) * (C_a * (r : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul hcard_le hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) hn_pos.le
        _ = C_a * (r : ℝ) := by field_simp [hn_pos.ne']
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hCa] at hsqrt
    exact hsqrt
  have hμ_bound : |(c : ℝ) + (∑ i : Fin M, b i) - (rowDegree m j : ℝ) / 2| ≤
      (Real.sqrt C_a + 6) * (1 + Real.sqrt r) := by
    rw [hsum_b]
    have hdiff : (c : ℝ) + ((if withA then a else 0) + ∑ k ∈ T, a_ord k) - (rowDegree m j : ℝ) / 2 =
        (∑ k ∈ T, (a_ord k - 1 / 2)) +
          ((c : ℝ) + (if withA then a else 0) + (T.card : ℝ) / 2 - (rowDegree m j : ℝ) / 2) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    rw [hdiff]
    have hconst : |(c : ℝ) + (if withA then a else 0) + (T.card : ℝ) / 2 - (rowDegree m j : ℝ) / 2| ≤ 6 := by
      have hc4 : (c : ℝ) ≤ 4 := by exact_mod_cast hc
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have ha0 : (0 : ℝ) ≤ if withA then a else 0 := by split_ifs; exact ha.1; exact le_rfl
      have ha1 : (if withA then a else 0) ≤ 1 := by split_ifs; exact ha.2; norm_num
      have hd_lo : (m : ℝ) ≤ (rowDegree m j : ℝ) := by unfold rowDegree; split_ifs <;> push_cast <;> linarith
      have hd_hi : (rowDegree m j : ℝ) ≤ (m : ℝ) + 1 := by unfold rowDegree; split_ifs <;> push_cast <;> linarith
      have hT_lo : (m : ℝ) - 3 ≤ (T.card : ℝ) := by
        have : (m : ℝ) ≤ (T.card : ℝ) + 3 := by exact_mod_cast (show m ≤ T.card + 3 by omega)
        linarith
      have hT_hi : (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hT_le_m
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |∑ k ∈ T, (a_ord k - 1 / 2)| +
            |(c : ℝ) + (if withA then a else 0) + (T.card : ℝ) / 2 - (rowDegree m j : ℝ) / 2| := abs_add_le _ _
      _ ≤ Real.sqrt C_a * Real.sqrt r + 6 := add_le_add hcs hconst
      _ ≤ (Real.sqrt C_a + 6) * (1 + Real.sqrt r) := by
          have h1 : 0 ≤ Real.sqrt C_a := Real.sqrt_nonneg _
          have h2 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
          nlinarith only [h1, h2]
  have hV_bound : |(∑ i : Fin M, b i * (1 - b i)) - (rowDegree m j : ℝ) / 4| ≤ C_a + 6 := by
    rw [hvar_b]
    have hvar_id (x : ℝ) : x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 := by ring
    simp_rw [hvar_id, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hsum_sq_le : (∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) ≤ C_a := by
      have h1 : (∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) ≤ C_a * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        have := sum_le_univ_sum_of_nonneg (s := T) (f := fun k => (a_ord k - 1 / 2) ^ 2) (fun _ => sq_nonneg _)
        linarith only [this, hbias, sq_nonneg (a - 1 / 2)]
      have hr_le : (r : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      calc _ ≤ C_a * ((r : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            linarith only [h1, show C_a * (r : ℝ) / ((m + 1 : ℕ) : ℝ) = C_a * ((r : ℝ) / ((m + 1 : ℕ) : ℝ)) by ring]
        _ ≤ C_a * 1 := mul_le_mul_of_nonneg_left hr_le hCa
        _ = C_a := mul_one _
    have hsum_sq_nn : 0 ≤ ∑ k ∈ T, (a_ord k - 1 / 2) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hconst : |(if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0) + (T.card : ℝ) * (1 / 4) - (rowDegree m j : ℝ) / 4| ≤ 6 := by
      have ha0 : (0 : ℝ) ≤ if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0 := by
        split_ifs
        · rw [← hvar_id]; exact mul_nonneg ha.1 (by linarith [ha.2])
        · exact le_rfl
      have ha1 : (if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0) ≤ 1 / 4 := by
        split_ifs
        · linarith [sq_nonneg (a - 1 / 2)]
        · norm_num
      have hd_lo : (m : ℝ) ≤ (rowDegree m j : ℝ) := by unfold rowDegree; split_ifs <;> push_cast <;> linarith
      have hd_hi : (rowDegree m j : ℝ) ≤ (m : ℝ) + 1 := by unfold rowDegree; split_ifs <;> push_cast <;> linarith
      have hT_lo : (m : ℝ) - 3 ≤ (T.card : ℝ) := by
        have : (m : ℝ) ≤ (T.card : ℝ) + 3 := by exact_mod_cast (show m ≤ T.card + 3 by omega)
        linarith
      have hT_hi : (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hT_le_m
      rw [abs_le]; constructor <;> linarith
    have hrew : (if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0) +
        ((T.card : ℝ) * (1 / 4) - ∑ k ∈ T, (a_ord k - 1 / 2) ^ 2) - (rowDegree m j : ℝ) / 4 =
        ((if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0) + (T.card : ℝ) * (1 / 4) - (rowDegree m j : ℝ) / 4) -
        ∑ k ∈ T, (a_ord k - 1 / 2) ^ 2 := by ring
    rw [hrew]
    calc _ ≤ |(if withA then 1 / 4 - (a - 1 / 2) ^ 2 else 0) + (T.card : ℝ) * (1 / 4) - (rowDegree m j : ℝ) / 4| +
            |∑ k ∈ T, (a_ord k - 1 / 2) ^ 2| := abs_sub _ _
      _ ≤ 6 + C_a := add_le_add hconst (by rw [abs_of_nonneg hsum_sq_nn]; exact hsum_sq_le)
      _ = C_a + 6 := by ring
  have hd_case : rowDegree m j = m + 1 ∨ rowDegree m j = (m + 1) - 1 := by
    unfold rowDegree; split_ifs <;> simp
  have hcM : c + M ≤ rowDegree m j := by omega
  have hmain := perturbed_binomial_score_expansion hn hd_case hcM (by omega : 1 ≤ r) hrn b hb
    (by positivity : 0 ≤ Real.sqrt C_a + 6) (by positivity : 0 ≤ C_a + 6) (by positivity : 0 ≤ 2 * Real.sqrt C_a + 1)
    (hβ_range j) (hβ_bound j) hμ_bound hV_bound
  simpa only [hprod_eq, hsum_b, hvar_b, add_assoc] using hmain

private theorem lemma52_K_bound {C_imp : ℝ} (hCimp : 1 ≤ C_imp) :
    1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4 ≤
      4000000 * (1 + C_imp ^ 3) := by
  have h1 : Real.sqrt C_imp ^ 2 = C_imp := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt C_imp ^ 4 = C_imp ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h1]
  have h3 : Real.sqrt C_imp ^ 6 = C_imp ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, h1]
  have hle2 : C_imp ^ 2 ≤ 1 + C_imp ^ 3 := by nlinarith only [hCimp]
  have hle3 : (Real.sqrt C_imp + 6) ^ 6 ≤ 64 * (Real.sqrt C_imp ^ 6 + 6 ^ 6) := by
    have ha : Real.sqrt C_imp + 6 ≤ 2 * max (Real.sqrt C_imp) 6 := by
      linarith [le_max_left (Real.sqrt C_imp) 6, le_max_right (Real.sqrt C_imp) 6]
    have hp := pow_le_pow_left₀ (by positivity) ha 6
    rw [mul_pow] at hp
    have hm : (max (Real.sqrt C_imp) 6) ^ 6 ≤ Real.sqrt C_imp ^ 6 + 6 ^ 6 := by
      rcases le_total (Real.sqrt C_imp) 6 with h | h
      · rw [max_eq_right h]; linarith [show 0 ≤ Real.sqrt C_imp ^ 6 by positivity]
      · rw [max_eq_left h]; linarith [show (0 : ℝ) ≤ 6 ^ 6 by norm_num]
    norm_num at hp; linarith only [hp, hm]
  have hle4 : (2 * Real.sqrt C_imp + 1) ^ 4 ≤ 16 * ((2 * Real.sqrt C_imp) ^ 4 + 1) := by
    have ha : 2 * Real.sqrt C_imp + 1 ≤ 2 * max (2 * Real.sqrt C_imp) 1 := by
      linarith [le_max_left (2 * Real.sqrt C_imp) 1, le_max_right (2 * Real.sqrt C_imp) 1]
    have hp := pow_le_pow_left₀ (by positivity) ha 4
    rw [mul_pow] at hp
    have hm : (max (2 * Real.sqrt C_imp) 1) ^ 4 ≤ (2 * Real.sqrt C_imp) ^ 4 + 1 := by
      rcases le_total (2 * Real.sqrt C_imp) 1 with h | h
      · rw [max_eq_right h]; linarith [show 0 ≤ (2 * Real.sqrt C_imp) ^ 4 by positivity]
      · rw [max_eq_left h]; linarith
    norm_num at hp; linarith only [hp, hm]
  rw [h3] at hle3
  rw [mul_pow, h2] at hle4
  have hle5 : (C_imp + 6) ^ 2 ≤ 2 * C_imp ^ 2 + 72 := by nlinarith only [sq_nonneg (C_imp - 6)]
  norm_num at hle3 hle4
  linarith only [hle2, hle3, hle4, hle5, show 0 ≤ C_imp ^ 3 by positivity]

/-- Common parameter bounds derived from Lemma 4.2 under `n ≥ 10^18 (1 + C_imp^3) r^4`. -/
private theorem ref_params_bounds {m r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (pStar : ℝ[X]) (_hpStar : IsLaw r pStar)
    (a_ord : Fin m → ℝ)
    {C_imp : ℝ} (hCimp : 1 ≤ C_imp)
    (hε : totalVariation (singleResidueMass r pStar) (uniformMass r) ≤ C_imp / ((m + 1 : ℕ) : ℝ))
    (hbias : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) + (endpointBias r pStar - 1 / 2) ^ 2 ≤
        C_imp * (r : ℝ) / ((m + 1 : ℕ) : ℝ))
    (hn_big : ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4 ≤ ((m + 1 : ℕ) : ℝ)) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let ρ := singleResidueMass r pStar
    let a := endpointBias r pStar
    let m0 := ∑ k, a_ord k
    let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / n else m0 / (m : ℝ)
    16 ≤ m + 1 ∧ (1 + (r : ℝ)) ≤ n ∧
    (∀ j, 1 / (2 * (r : ℝ)) ≤ ρ j) ∧
    (∀ l, |β l - 1 / 2| ≤ (2 * Real.sqrt C_imp + 1) * Real.sqrt r / n) ∧
    (∀ l, |β l - 1 / 2| ≤ 1 / 4) := by
  dsimp only
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let ρ := singleResidueMass r pStar
  let a := endpointBias r pStar
  let m0 := ∑ k, a_ord k
  let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / n else m0 / (m : ℝ)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := by positivity
  have hC3 : (1 : ℝ) ≤ 1 + C_imp ^ 3 := by linarith [show 0 ≤ C_imp ^ 3 by positivity]
  have hC_sqrt_le : Real.sqrt C_imp ≤ C_imp := by
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ C_imp), hCimp, Real.sqrt_nonneg C_imp]
  have hC_le3 : C_imp ≤ 1 + C_imp ^ 3 := by
    have : C_imp ≤ C_imp ^ 3 := by
      calc C_imp = C_imp * 1 := (mul_one _).symm
        _ ≤ C_imp * C_imp ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hCimp]) (by linarith)
        _ = C_imp ^ 3 := by ring
    linarith only [this]
  have hr_le_r4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hr_pos.le
      _ = (r : ℝ) ^ 4 := by ring
  have hn16 : 16 ≤ m + 1 := by
    have hr4 : (16 : ℝ) ≤ (r : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr_ge2 4; norm_num at this; exact this
    have h16 : (16 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by nlinarith only [hn_big, hC3, hr4]
    exact_mod_cast h16
  have hrn : 1 + (r : ℝ) ≤ n := by
    have h1 : 1 + (r : ℝ) ≤ 2 * (r : ℝ) ^ 4 := by linarith only [hr_ge2, hr_le_r4]
    nlinarith only [hn_big, hC3, h1]
  have hρ_lo (j : Fin r) : 1 / (2 * (r : ℝ)) ≤ ρ j := by
    have h1 : |ρ j - 1 / (r : ℝ)| ≤ 2 * totalVariation ρ (uniformMass r) := by
      have hs := single_le_sum (f := fun l : Fin r => |ρ l - uniformMass r l|) (fun _ _ => abs_nonneg _) (mem_univ j)
      unfold uniformMass at hs; unfold totalVariation uniformMass; linarith
    have h2 : 2 * C_imp / n ≤ 1 / (2 * (r : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hprod : 2 * C_imp * (2 * (r : ℝ)) ≤ 4 * (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by
        have h1' := mul_le_mul hC_le3 hr_le_r4 hr_pos.le (by positivity)
        linarith only [h1']
      have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
      linarith only [hprod, hn_big, hnn]
    have hhalf : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by field_simp [hr_pos.ne']; ring
    have h2eq : 2 * (C_imp / n) = 2 * C_imp / n := by ring
    linarith only [(abs_le.mp h1).1, hε, h2, hhalf, h2eq]
  have hβ_bound (l : Fin r) : |β l - 1 / 2| ≤ (2 * Real.sqrt C_imp + 1) * Real.sqrt r / n := by
    have hcs_all : |∑ k : Fin m, (a_ord k - 1 / 2)| ≤ Real.sqrt C_imp * Real.sqrt r := by
      have h1 := sq_sum_le_card_mul_sum_sq' (s := (univ : Finset (Fin m))) (f := fun k => a_ord k - 1 / 2)
      rw [card_univ, Fintype.card_fin] at h1
      have hsq : (∑ k : Fin m, (a_ord k - 1 / 2)) ^ 2 ≤ C_imp * (r : ℝ) := by
        have hle : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) ≤ C_imp * (r : ℝ) / n := by
          linarith only [hbias, sq_nonneg (a - 1 / 2)]
        calc _ ≤ (m : ℝ) * (C_imp * (r : ℝ) / n) := h1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m))
          _ ≤ n * (C_imp * (r : ℝ) / n) := mul_le_mul_of_nonneg_right (by dsimp [n]; push_cast; linarith) (by positivity)
          _ = C_imp * (r : ℝ) := by field_simp [hn_pos.ne']
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by linarith)] at hs; exact hs
    have ha_diff : |a - 1 / 2| ≤ Real.sqrt C_imp * Real.sqrt r := by
      have hsq : (a - 1 / 2) ^ 2 ≤ C_imp * (r : ℝ) := by
        have h1 : (a - 1 / 2) ^ 2 ≤ C_imp * (r : ℝ) / n := by
          linarith only [hbias, sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (a_ord k - 1 / 2)]
        exact h1.trans (div_le_self (by positivity) (by dsimp [n]; exact_mod_cast (show 1 ≤ m + 1 by omega)))
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by linarith)] at hs; exact hs
    dsimp [β]
    split_ifs with hl0
    · have hrew : (m0 + a) / n - 1 / 2 = ((∑ k : Fin m, (a_ord k - 1 / 2)) + (a - 1 / 2)) / n := by
        dsimp [m0, n]; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hn_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hn_pos]
      apply div_le_div_of_nonneg_right _ hn_pos.le
      calc _ ≤ |∑ k : Fin m, (a_ord k - 1 / 2)| + |a - 1 / 2| := abs_add_le _ _
        _ ≤ 2 * Real.sqrt C_imp * Real.sqrt r := by linarith only [hcs_all, ha_diff]
        _ ≤ (2 * Real.sqrt C_imp + 1) * Real.sqrt r := by nlinarith only [Real.sqrt_nonneg (r : ℝ)]
    · have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hrew : m0 / (m : ℝ) - 1 / 2 = (∑ k : Fin m, (a_ord k - 1 / 2)) / (m : ℝ) := by
        dsimp [m0]; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      rw [hrew, abs_div, abs_of_pos hm_pos]
      have hm_ge : n / 2 ≤ (m : ℝ) := by
        have hm16 : (16 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn16
        dsimp [n]; push_cast at hm16 ⊢; linarith
      calc |∑ k : Fin m, (a_ord k - 1 / 2)| / (m : ℝ)
          ≤ (Real.sqrt C_imp * Real.sqrt r) / (n / 2) := div_le_div₀ (by positivity) hcs_all (by positivity) hm_ge
        _ = (2 * Real.sqrt C_imp * Real.sqrt r) / n := by ring
        _ ≤ (2 * Real.sqrt C_imp + 1) * Real.sqrt r / n :=
          div_le_div_of_nonneg_right (by nlinarith only [Real.sqrt_nonneg (r : ℝ)]) hn_pos.le
  have hβ_range (l : Fin r) : |β l - 1 / 2| ≤ 1 / 4 := by
    refine (hβ_bound l).trans ?_
    rw [div_le_iff₀ hn_pos]
    have hsr : Real.sqrt r ≤ (r : ℝ) ^ 4 := by
      have h1 : Real.sqrt r ≤ (r : ℝ) := by nlinarith only [Real.sq_sqrt hr_pos.le, hr_ge2, Real.sqrt_nonneg (r : ℝ)]
      linarith only [h1, hr_le_r4]
    have hcoeff : 2 * Real.sqrt C_imp + 1 ≤ 3 * (1 + C_imp ^ 3) := by linarith only [hC_sqrt_le, hC_le3, show 0 ≤ C_imp ^ 3 by positivity]
    have hprod : (2 * Real.sqrt C_imp + 1) * Real.sqrt r ≤ 3 * (1 + C_imp ^ 3) * (r : ℝ) ^ 4 :=
      mul_le_mul hcoeff hsr (Real.sqrt_nonneg _) (by positivity)
    linarith only [hprod, hn_big]
  exact ⟨hn16, hrn, hρ_lo, hβ_bound, hβ_range⟩

set_option maxHeartbeats 400000 in
/-- **Regime 1 (equation (20))**: Fixing a single ordinary input `i` to an interior symbol
`y ∈ {1, …, r - 1}` decreases the expected score against `Q` by at least `1 / (2 r n)`. -/
private theorem single_replacement_score_diff_le
    {m r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (a_ord : Fin m → ℝ) (ha_ord : ∀ k, 0 ≤ a_ord k ∧ a_ord k ≤ 1)
    {C_imp : ℝ} (hCimp : 1 ≤ C_imp)
    (hε : totalVariation (singleResidueMass r pStar) (uniformMass r) ≤ C_imp / ((m + 1 : ℕ) : ℝ))
    (hbias : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) + (endpointBias r pStar - 1 / 2) ^ 2 ≤
        C_imp * (r : ℝ) / ((m + 1 : ℕ) : ℝ))
    (hn_big : ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4 ≤ ((m + 1 : ℕ) : ℝ))
    (i : Fin m) (y : ℕ) (hy1 : 1 ≤ y) (hyr : y < r) :
    let ρ := singleResidueMass r pStar
    let a := endpointBias r pStar
    let m0 := ∑ k, a_ord k
    let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / ((m + 1 : ℕ) : ℝ) else m0 / (m : ℝ)
    let q_end (k : Fin m) : ℝ[X] := C (1 - a_ord k) + C (a_ord k) * X ^ r
    refScore (m := m) ρ β (pStar * (X ^ y * ∏ k ∈ univ.erase i, q_end k)) -
      refScore (m := m) ρ β (pStar * (X ^ 0 * ∏ k : Fin m, q_end k)) ≤
      -1 / (2 * (r : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  dsimp only
  have hr' : 0 < r := by omega
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let ρ := singleResidueMass r pStar
  let a := endpointBias r pStar
  let m0 := ∑ k, a_ord k
  let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / n else m0 / (m : ℝ)
  have ha := endpointBias_in_unit hpStar
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := by positivity
  obtain ⟨hn16, hrn, hρ_lo, hβ_bound, hβ_range⟩ :=
    ref_params_bounds hr pStar hpStar a_ord hCimp hε hbias hn_big
  have hm1 : 1 ≤ m := by omega
  have hρ_pos (j : Fin r) : 0 < ρ j := lt_of_lt_of_le (by positivity) (hρ_lo j)
  have hβ_open (l : Fin r) : 0 < β l ∧ β l < 1 :=
    ⟨by linarith [(abs_le.mp (hβ_range l)).1], by linarith [(abs_le.mp (hβ_range l)).2]⟩
  have hS1 := refScore_of_fixed_replacements (m := m) hr' pStar hpStar a_ord ha_ord (univ.erase i) y
    (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.sub_mul, one_mul]; have : r ≤ m * r := Nat.le_mul_of_pos_left r hm1; omega) ρ β hρ_pos hβ_open
  have hS0 := refScore_of_fixed_replacements (m := m) hr' pStar hpStar a_ord ha_ord univ 0
    (by simp) ρ β hρ_pos hβ_open
  rw [hS1, hS0, ← sum_sub_distrib]
  let σ (l : Fin r) : Fin r := ⟨(l.val + y) % r, Nat.mod_lt _ hr'⟩
  let E_err : ℝ := (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
      ((1 + (r : ℝ)) ^ 2 / n ^ 2)
  have hrow_diff (l : Fin r) :
      let j := σ l
      let c_l := (l.val + y) / r
      let Q1 : ℝ[X] := X ^ c_l * (if l = 0 then coinPoly a * ∏ k ∈ univ.erase i, coinPoly (a_ord k)
          else ∏ k ∈ univ.erase i, coinPoly (a_ord k))
      let Q0 : ℝ[X] := X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
          else ∏ k : Fin m, coinPoly (a_ord k))
      let Δ_l : ℝ := (c_l : ℝ) - a_ord i + a * ((if l = 0 then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))
      (∑ k ∈ range (rowDegree m j + 1), Q1.coeff k * (-Real.log (biasedBinMass (rowDegree m j) (β j) k))) -
        (∑ k ∈ range (rowDegree m l + 1), Q0.coeff k * (-Real.log (biasedBinMass (rowDegree m l) (β l) k))) ≤
      (2 / n) * (-(a_ord i * (1 - a_ord i)) + Δ_l ^ 2) + 2 * E_err := by
    dsimp only
    let j := σ l
    let c_l := (l.val + y) / r
    have hc_le1 : c_l ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr').mpr (by have := l.isLt; omega))
    have hc0 : (l.val + 0) / r = 0 := Nat.div_eq_of_lt (by simp [l.isLt])
    have hcard_er : (univ.erase i).card = m - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hdeg1 : c_l + (if decide (l = 0) then 1 else 0) + (univ.erase i).card ≤ rowDegree m j := by
      unfold rowDegree; by_cases hj0 : j = 0 <;> by_cases hl0 : l = 0 <;> simp [hj0, hl0, hcard_er]
      · omega
      · omega
      · have hlv : l.val = 0 := congrArg Fin.val hl0
        have : c_l = 0 := by dsimp [c_l]; rw [hlv, zero_add]; exact Nat.div_eq_of_lt hyr
        omega
      · omega
    have hdeg0 : 0 + (if decide (l = 0) then 1 else 0) + (univ : Finset (Fin m)).card ≤ rowDegree m l := by
      unfold rowDegree; by_cases hl0 : l = 0
      · simp [hl0]; omega
      · simp [hl0]
    have hexp1 := score_expansion_of_subset hn16 hr hrn a_ord ha_ord a ha (by linarith) hbias
      (univ.erase i) (by rw [hcard_er]; omega) c_l (by omega) (decide (l = 0)) j hdeg1 β hβ_range hβ_bound
    have hexp0 := score_expansion_of_subset hn16 hr hrn a_ord ha_ord a ha (by linarith) hbias
      univ (by simp) 0 (by omega) (decide (l = 0)) l hdeg0 β hβ_range hβ_bound
    simp only [decide_eq_true_eq] at hexp1 hexp0
    have hsum_er : (∑ k ∈ univ.erase i, a_ord k) = m0 - a_ord i := by
      dsimp [m0]; linarith [add_sum_erase univ a_ord (mem_univ i)]
    have hvar_er : (∑ k ∈ univ.erase i, a_ord k * (1 - a_ord k)) =
        (∑ k : Fin m, a_ord k * (1 - a_ord k)) - a_ord i * (1 - a_ord i) := by
      linarith [add_sum_erase univ (fun k => a_ord k * (1 - a_ord k)) (mem_univ i)]
    have hdβ (u : Fin r) : (rowDegree m u : ℝ) * β u = m0 + (if u = 0 then a else 0) := by
      unfold rowDegree; dsimp [β]
      by_cases hu : u = 0
      · simp only [hu, ite_true]; change ((m + 1 : ℕ) : ℝ) * ((m0 + a) / ((m + 1 : ℕ) : ℝ)) = m0 + a; field_simp [hn_pos.ne']
      · simp only [hu, ite_false, add_zero]; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    have hμ0_zero : (0 : ℝ) + (if l = 0 then a else 0) + m0 - (rowDegree m l : ℝ) * β l = 0 := by
      rw [hdβ l]; ring
    have hμ1_eq : (c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ univ.erase i, a_ord k) - (rowDegree m j : ℝ) * β j =
        (c_l : ℝ) - a_ord i + a * ((if l = 0 then (1 : ℝ) else 0) - (if j = 0 then 1 else 0)) := by
      rw [hsum_er, hdβ j]
      by_cases hl0 : l = 0 <;> by_cases hj0 : j = 0 <;> simp [hl0, hj0] <;> ring
    have h1_hi := (abs_le.mp hexp1).2
    have h0_lo := (abs_le.mp hexp0).1
    rw [hμ1_eq, hvar_er] at h1_hi
    simp only [Nat.cast_zero] at h0_lo
    rw [show (∑ k ∈ univ, a_ord k) = m0 from rfl, hμ0_zero] at h0_lo
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0_lo
    rw [hc0]
    have hdiff_main :
        (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
            ((∑ k : Fin m, a_ord k * (1 - a_ord k)) - a_ord i * (1 - a_ord i)) - n / 4 +
            ((c_l : ℝ) - a_ord i + a * ((if l = 0 then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))) ^ 2)) -
        (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
            (∑ k : Fin m, a_ord k * (1 - a_ord k)) - n / 4)) =
        (2 / n) * (-(a_ord i * (1 - a_ord i)) +
          ((c_l : ℝ) - a_ord i + a * ((if l = 0 then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))) ^ 2) := by ring
    dsimp [E_err, n] at h1_hi h0_lo hdiff_main ⊢
    linarith only [h1_hi, h0_lo, hdiff_main]
  have hsum_step :
      (∑ l : Fin r, (ρ l * (-Real.log (ρ (σ l)) +
          ∑ k ∈ range (rowDegree m (σ l) + 1),
            (X ^ ((l.val + y) / r) * (if l = 0 then coinPoly a * ∏ k ∈ univ.erase i, coinPoly (a_ord k)
              else ∏ k ∈ univ.erase i, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m (σ l)) (β (σ l)) k))) -
        ρ l * (-Real.log (ρ l) +
          ∑ k ∈ range (rowDegree m l + 1),
            (X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
              else ∏ k : Fin m, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m l) (β l) k))))) ≤
      32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2 + 2 * E_err +
      (2 / n) * (-(a_ord i * (1 - a_ord i)) +
        ∑ l : Fin r, ρ l * (((l.val + y) / r : ℕ) - a_ord i +
          a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) := by
    have hpt (l : Fin r) :
        ρ l * (-Real.log (ρ (σ l)) +
          ∑ k ∈ range (rowDegree m (σ l) + 1),
            (X ^ ((l.val + y) / r) * (if l = 0 then coinPoly a * ∏ k ∈ univ.erase i, coinPoly (a_ord k)
              else ∏ k ∈ univ.erase i, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m (σ l)) (β (σ l)) k))) -
        ρ l * (-Real.log (ρ l) +
          ∑ k ∈ range (rowDegree m l + 1),
            (X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
              else ∏ k : Fin m, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m l) (β l) k))) ≤
        ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) +
        ρ l * ((2 / n) * (-(a_ord i * (1 - a_ord i)) +
          (((l.val + y) / r : ℕ) - a_ord i +
            a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) + 2 * E_err) := by
      have h1 := mul_le_mul_of_nonneg_left (hrow_diff l) (hρ_pos l).le
      linarith only [h1]
    have hsum1 := sum_le_sum fun l (_ : l ∈ univ) => hpt l
    have hkl := residue_shift_kl_le hr' ρ hρ_lo (singleResidueMass_sum hr' hpStar) y
    have hρ_sum : ∑ l : Fin r, ρ l = 1 := singleResidueMass_sum hr' hpStar
    have hrhs_eq :
        (∑ l : Fin r, (ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) +
          ρ l * ((2 / n) * (-(a_ord i * (1 - a_ord i)) +
            (((l.val + y) / r : ℕ) - a_ord i +
              a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) + 2 * E_err))) =
        (∑ l : Fin r, ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l)))) + 2 * E_err +
        (2 / n) * (-(a_ord i * (1 - a_ord i)) +
          ∑ l : Fin r, ρ l * (((l.val + y) / r : ℕ) - a_ord i +
            a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) := by
      have h1 : ∀ l : Fin r, ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) +
          ρ l * ((2 / n) * (-(a_ord i * (1 - a_ord i)) +
            (((l.val + y) / r : ℕ) - a_ord i +
              a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) + 2 * E_err) =
          ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) + ρ l * (2 * E_err) +
          (2 / n) * (-(a_ord i * (1 - a_ord i))) * ρ l +
          (2 / n) * (ρ l * (((l.val + y) / r : ℕ) - a_ord i +
            a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) := fun l => by ring
      simp_rw [h1, sum_add_distrib, ← sum_mul, ← mul_sum, hρ_sum, one_mul, mul_one]
      ring
    rw [hrhs_eq] at hsum1
    linarith only [hsum1, hkl]
  -- Evaluate the main bracket: `-(a_i(1-a_i)) + ∑ ρ_l Δ_l^2 ≤ -1/(2r) + 16 √(C_imp r / n) + 20 C_imp / n`
  have hmain_bracket :
      -(a_ord i * (1 - a_ord i)) +
        ∑ l : Fin r, ρ l * (((l.val + y) / r : ℕ) - a_ord i +
          a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2 ≤
      -1 / (2 * (r : ℝ)) + 16 * Real.sqrt (C_imp * (r : ℝ) / n) + 20 * C_imp / n := by
    let Δ0 (l : Fin r) : ℝ := (((l.val + y) / r : ℕ) : ℝ) - 1 / 2 +
        (1 / 2) * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))
    let Δ_l (l : Fin r) : ℝ := (((l.val + y) / r : ℕ) : ℝ) - a_ord i +
        a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))
    let l_ry : Fin r := ⟨r - y, by omega⟩
    have hl_ry_ne : l_ry ≠ 0 := by intro h; have := congrArg Fin.val h; simp [l_ry] at this; omega
    have hΔ0_sq (l : Fin r) : Δ0 l ^ 2 = if l = 0 ∨ l = l_ry then 0 else 1 / 4 := by
      have hc_le1 : (l.val + y) / r ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr').mpr (by have := l.isLt; omega))
      by_cases hl0 : l = 0
      · subst hl0
        have hj0 : σ 0 ≠ 0 := by
          intro h; have hv := congrArg Fin.val h
          dsimp [σ] at hv; rw [zero_add, Nat.mod_eq_of_lt hyr] at hv; omega
        simp [Δ0, hj0, hyr]
      · by_cases hlry : l = l_ry
        · subst hlry
          have hj0 : σ l_ry = 0 := by ext; simp [σ, l_ry, show r - y + y = r by omega]
          have hc1 : (l_ry.val + y) / r = 1 := by simp [l_ry, show r - y + y = r by omega, Nat.div_self hr']
          simp [Δ0, hl0, hj0, hc1]; ring
        · have hj0 : σ l ≠ 0 := by
            intro h; have hmod : (l.val + y) % r = 0 := congrArg Fin.val h
            have hlt : l.val + y < 2 * r := by have := l.isLt; omega
            have heq : l.val + y = r := by
              have hdm := Nat.div_add_mod (l.val + y) r; rw [hmod, add_zero] at hdm
              have : (l.val + y) / r = 1 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le1 with h0 | h1
                · rw [h0, mul_zero] at hdm; omega
                · exact h1
              rw [this, mul_one] at hdm; exact hdm.symm
            exact hlry (Fin.ext (by simp [l_ry]; omega))
          simp only [Δ0, hl0, hlry, hj0, or_self, ite_false, sub_self, mul_zero, add_zero]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le1 with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
    have hsum_unif : (∑ l : Fin r, (1 / (r : ℝ)) * Δ0 l ^ 2) = (1 / 4 : ℝ) - 1 / (2 * (r : ℝ)) := by
      simp_rw [hΔ0_sq, ← mul_sum]
      have hcard_pair : (∑ l : Fin r, if l = 0 ∨ l = l_ry then (0 : ℝ) else 1 / 4) = ((r : ℝ) - 2) / 4 := by
        have hrew (l : Fin r) : (if l = 0 ∨ l = l_ry then (0 : ℝ) else (1 / 4 : ℝ)) =
            (1 / 4 : ℝ) - (if l = 0 then 1 / 4 else 0) - (if l = l_ry then 1 / 4 else 0) := by
          by_cases h1 : l = 0
          · subst h1; simp [hl_ry_ne.symm]
          · by_cases h2 : l = l_ry
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [hrew, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (∑ l : Fin r, if l = 0 then (1 / 4 : ℝ) else 0) = 1 / 4 := by rw [sum_eq_single 0] <;> simp
        have hs1 : (∑ l : Fin r, if l = l_ry then (1 / 4 : ℝ) else 0) = 1 / 4 := by rw [sum_eq_single l_ry] <;> simp
        rw [hs0, hs1]; ring
      rw [hcard_pair]; field_simp [hr_pos.ne']; ring
    have hda_i : |a_ord i - 1 / 2| ≤ Real.sqrt (C_imp * (r : ℝ) / n) := by
      have h1 : (a_ord i - 1 / 2) ^ 2 ≤ C_imp * (r : ℝ) / n := by
        have hs := single_le_sum (f := fun k : Fin m => (a_ord k - 1 / 2) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        linarith only [hs, hbias, sq_nonneg (a - 1 / 2)]
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
    have hda : |a - 1 / 2| ≤ Real.sqrt (C_imp * (r : ℝ) / n) := by
      have h1 : (a - 1 / 2) ^ 2 ≤ C_imp * (r : ℝ) / n := by
        linarith only [hbias, sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (a_ord k - 1 / 2)]
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
    have hΔ_diff (l : Fin r) : |Δ_l l ^ 2 - Δ0 l ^ 2| ≤ 12 * Real.sqrt (C_imp * (r : ℝ) / n) := by
      have hc_le1 : (l.val + y) / r ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr').mpr (by have := l.isLt; omega))
      have hsub : |Δ_l l - Δ0 l| ≤ 2 * Real.sqrt (C_imp * (r : ℝ) / n) := by
        have hrew : Δ_l l - Δ0 l = -(a_ord i - 1 / 2) + (a - 1 / 2) *
            ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0)) := by dsimp [Δ_l, Δ0]; ring
        rw [hrew]
        have hind : |(if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc _ ≤ |-(a_ord i - 1 / 2)| + |(a - 1 / 2) * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))| := abs_add_le _ _
          _ = |a_ord i - 1 / 2| + |a - 1 / 2| * |(if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0)| := by rw [abs_neg, abs_mul]
          _ ≤ Real.sqrt (C_imp * (r : ℝ) / n) + Real.sqrt (C_imp * (r : ℝ) / n) * 1 :=
              add_le_add hda_i (mul_le_mul hda hind (abs_nonneg _) (Real.sqrt_nonneg _))
          _ = 2 * Real.sqrt (C_imp * (r : ℝ) / n) := by ring
      have hsum_bd : |Δ_l l + Δ0 l| ≤ 6 := by
        have h1 : |Δ_l l| ≤ 3 := by
          dsimp [Δ_l]
          have hcR : (0 : ℝ) ≤ ((l.val + y) / r : ℕ) ∧ (((l.val + y) / r : ℕ) : ℝ) ≤ 1 :=
            ⟨Nat.cast_nonneg _, by exact_mod_cast hc_le1⟩
          have hind : |(if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
          rw [abs_le]; constructor <;>
            nlinarith only [hcR.1, hcR.2, (ha_ord i).1, (ha_ord i).2, ha.1, ha.2, (abs_le.mp hind).1, (abs_le.mp hind).2]
        have h2 : |Δ0 l| ≤ 3 := by
          have : Δ0 l ^ 2 ≤ 1 / 4 := by rw [hΔ0_sq l]; split_ifs <;> norm_num
          rw [abs_le]; constructor <;> nlinarith only [this]
        exact (abs_add_le _ _).trans (by linarith only [h1, h2])
      rw [show Δ_l l ^ 2 - Δ0 l ^ 2 = (Δ_l l - Δ0 l) * (Δ_l l + Δ0 l) by ring, abs_mul]
      exact (mul_le_mul hsub hsum_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hρ_sum : ∑ l : Fin r, ρ l = 1 := singleResidueMass_sum hr' hpStar
    have hpart_Δ : (∑ l : Fin r, ρ l * Δ_l l ^ 2) ≤
        (1 / 4 : ℝ) - 1 / (2 * (r : ℝ)) + 12 * Real.sqrt (C_imp * (r : ℝ) / n) + C_imp / n := by
      have h1 : (∑ l : Fin r, ρ l * Δ_l l ^ 2) - (∑ l : Fin r, ρ l * Δ0 l ^ 2) ≤
          12 * Real.sqrt (C_imp * (r : ℝ) / n) := by
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ l : Fin r, ρ l * (12 * Real.sqrt (C_imp * (r : ℝ) / n)) :=
              sum_le_sum fun l _ => by
                rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (abs_le.mp (hΔ_diff l)).2 (hρ_pos l).le
          _ = 12 * Real.sqrt (C_imp * (r : ℝ) / n) := by rw [← sum_mul, hρ_sum, one_mul]
      have h2 : (∑ l : Fin r, ρ l * Δ0 l ^ 2) - (∑ l : Fin r, (1 / (r : ℝ)) * Δ0 l ^ 2) ≤ C_imp / n := by
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ l : Fin r, |ρ l - 1 / (r : ℝ)| * (1 / 4 : ℝ) :=
              sum_le_sum fun l _ => by
                rw [← sub_mul]
                have h04 : 0 ≤ Δ0 l ^ 2 ∧ Δ0 l ^ 2 ≤ 1 / 4 := by rw [hΔ0_sq l]; split_ifs <;> norm_num
                calc (ρ l - 1 / (r : ℝ)) * Δ0 l ^ 2 ≤ |ρ l - 1 / (r : ℝ)| * Δ0 l ^ 2 :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) h04.1
                  _ ≤ |ρ l - 1 / (r : ℝ)| * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h04.2 (abs_nonneg _)
          _ = (1 / 2 : ℝ) * totalVariation ρ (uniformMass r) := by
              rw [← sum_mul]; unfold totalVariation uniformMass; ring
          _ ≤ C_imp / n := by linarith only [hε, show 0 ≤ C_imp / n by positivity]
      linarith only [h1, h2, hsum_unif]
    have hvar_i : -(a_ord i * (1 - a_ord i)) ≤ -(1 / 4 : ℝ) + C_imp * (r : ℝ) / n := by
      have hid : -(a_ord i * (1 - a_ord i)) = -(1 / 4 : ℝ) + (a_ord i - 1 / 2) ^ 2 := by ring
      have hs := single_le_sum (f := fun k : Fin m => (a_ord k - 1 / 2) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      linarith only [hid, hs, hbias, sq_nonneg (a - 1 / 2)]
    have hcr_le : C_imp * (r : ℝ) / n ≤ Real.sqrt (C_imp * (r : ℝ) / n) := by
      have hle1 : C_imp * (r : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]
        have hC_le3 : C_imp ≤ 1 + C_imp ^ 3 := by
          have : C_imp ≤ C_imp ^ 3 := by
            calc C_imp = C_imp * 1 := (mul_one _).symm
              _ ≤ C_imp * C_imp ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hCimp]) (by linarith)
              _ = C_imp ^ 3 := by ring
          linarith only [this]
        have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
          calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hr_pos.le
            _ = (r : ℝ) ^ 4 := by ring
        have hprod := mul_le_mul hC_le3 hr4 hr_pos.le (by positivity)
        have hnn4 : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
        linarith only [hprod, hn_big, hnn4]
      have hnn : 0 ≤ C_imp * (r : ℝ) / n := by positivity
      nlinarith only [hle1, hnn, Real.sq_sqrt hnn, Real.sqrt_nonneg (C_imp * (r : ℝ) / n)]
    dsimp only [Δ_l] at hpart_Δ
    have h20 : 20 * C_imp / n = 20 * (C_imp / n) := by ring
    have hneg2r : -(1 / (2 * (r : ℝ))) = -1 / (2 * (r : ℝ)) := by ring
    linarith only [hpart_Δ, hvar_i, hcr_le, h20, hneg2r, show 0 ≤ C_imp / n by positivity,
      Real.sqrt_nonneg (C_imp * (r : ℝ) / n)]
  -- Compare all error terms to `1 / (2 r n)` using `hn_big`
  have hC_le3 : C_imp ≤ 1 + C_imp ^ 3 := by
    have : C_imp ≤ C_imp ^ 3 := by
      calc C_imp = C_imp * 1 := (mul_one _).symm
        _ ≤ C_imp * C_imp ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hCimp]) (by linarith)
        _ = C_imp ^ 3 := by ring
    linarith only [this]
  have hC2_le3 : C_imp ^ 2 ≤ 1 + C_imp ^ 3 := by nlinarith only [hCimp]
  have hr24 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hr_ge2]) (sq_nonneg _)
      _ = (r : ℝ) ^ 4 := by ring
  have hr34 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) ^ 3 = (r : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) ^ 3 * (r : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (r : ℝ) ^ 4 := by ring
  have herr1 : 32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2 ≤ 1 / (8 * (r : ℝ) * n) := by
    have htv0 : 0 ≤ totalVariation ρ (uniformMass r) := by unfold totalVariation; positivity
    have hsq := pow_le_pow_left₀ htv0 hε 2
    rw [div_pow] at hsq
    calc 32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2
        ≤ 32 * (r : ℝ) * (C_imp ^ 2 / n ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (32 * C_imp ^ 2 * (r : ℝ) ^ 2 / n) * (1 / ((r : ℝ) * n)) := by field_simp [hr_pos.ne', hn_pos.ne']
      _ ≤ (1 / 8 : ℝ) * (1 / ((r : ℝ) * n)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hn_pos]
          nlinarith only [hn_big, hC2_le3, hr24, show 0 ≤ (r : ℝ) ^ 4 by positivity]
      _ = 1 / (8 * (r : ℝ) * n) := by ring
  have herr2 : 2 * E_err ≤ 1 / (8 * (r : ℝ) * n) := by
    dsimp [E_err]
    have hK_bd := lemma52_K_bound hCimp
    have h1r2 : (1 + (r : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith only [hr_ge2]
    have hnum : 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2 * (8 * (r : ℝ)) ≤ n := by
      have h1 : 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) ≤
          80000000000000000 * (1 + C_imp ^ 3) := by linarith only [hK_bd]
      have h2 : (1 + (r : ℝ)) ^ 2 * (8 * (r : ℝ)) ≤ 32 * (r : ℝ) ^ 4 := by
        calc (1 + (r : ℝ)) ^ 2 * (8 * (r : ℝ)) ≤ (4 * (r : ℝ) ^ 2) * (8 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right h1r2 (by positivity)
          _ = 32 * (r : ℝ) ^ 3 := by ring
          _ ≤ 32 * (r : ℝ) ^ 4 := by linarith only [hr34]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (80000000000000000 * (1 + C_imp ^ 3)) * (32 * (r : ℝ) ^ 4) ≤ ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4 := by
        have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
        nlinarith only [hnn]
      linarith only [h3, h4, hn_big]
    rw [show 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4) *
        ((1 + (r : ℝ)) ^ 2 / n ^ 2)) =
        (2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2) / n ^ 2 by ring,
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hnum hn_pos.le
    linarith only [hmul, show (2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2) * (8 * (r : ℝ) * n) =
        (2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2 * (8 * (r : ℝ))) * n by ring, show 1 * n ^ 2 = n * n by ring]
  have herr3 : 16 * Real.sqrt (C_imp * (r : ℝ) / n) + 20 * C_imp / n ≤ 1 / (8 * (r : ℝ)) := by
    have h1 : 16 * Real.sqrt (C_imp * (r : ℝ) / n) ≤ 1 / (16 * (r : ℝ)) := by
      have hsq : (16 * Real.sqrt (C_imp * (r : ℝ) / n)) ^ 2 ≤ (1 / (16 * (r : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
        rw [show (16 : ℝ) ^ 2 * (C_imp * (r : ℝ) / n) = 256 * C_imp * (r : ℝ) / n by ring,
          div_le_div_iff₀ hn_pos (by positivity)]
        have h1 : 256 * C_imp * (r : ℝ) * (16 * (r : ℝ)) ^ 2 = 65536 * C_imp * (r : ℝ) ^ 3 := by ring
        have h2 : 65536 * C_imp * (r : ℝ) ^ 3 ≤ 65536 * (1 + C_imp ^ 3) * (r : ℝ) ^ 4 :=
          mul_le_mul (by linarith only [hC_le3]) hr34 (by positivity) (by positivity)
        have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
        linarith only [h1, h2, hn_big, hnn]
      have hnn1 : 0 ≤ 16 * Real.sqrt (C_imp * (r : ℝ) / n) := by positivity
      have hnn2 : 0 ≤ 1 / (16 * (r : ℝ)) := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have h2 : 20 * C_imp / n ≤ 1 / (16 * (r : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have h1 : 20 * C_imp * (16 * (r : ℝ)) = 320 * C_imp * (r : ℝ) := by ring
      have hr14 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
          _ ≤ (r : ℝ) * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hr_pos.le
          _ = (r : ℝ) ^ 4 := by ring
      have h2' : 320 * C_imp * (r : ℝ) ≤ 320 * (1 + C_imp ^ 3) * (r : ℝ) ^ 4 :=
        mul_le_mul (by linarith only [hC_le3]) hr14 hr_pos.le (by positivity)
      have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
      linarith only [h1, h2', hn_big, hnn]
    have hadd : 1 / (16 * (r : ℝ)) + 1 / (16 * (r : ℝ)) = 1 / (8 * (r : ℝ)) := by field_simp [hr_pos.ne']; ring
    linarith only [h1, h2, hadd]
  have hmain_comb : (2 / n) * (-(a_ord i * (1 - a_ord i)) +
      ∑ l : Fin r, ρ l * (((l.val + y) / r : ℕ) - a_ord i +
        a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2) ≤
      -3 / (4 * (r : ℝ) * n) := by
    have hmb : -(a_ord i * (1 - a_ord i)) +
        ∑ l : Fin r, ρ l * (((l.val + y) / r : ℕ) - a_ord i +
          a * ((if l = 0 then (1 : ℝ) else 0) - (if σ l = 0 then 1 else 0))) ^ 2 ≤
        -1 / (2 * (r : ℝ)) + 1 / (8 * (r : ℝ)) := by linarith only [hmain_bracket, herr3]
    have h1 := mul_le_mul_of_nonneg_left hmb (by positivity : 0 ≤ 2 / n)
    have h2 : (2 / n) * (-1 / (2 * (r : ℝ)) + 1 / (8 * (r : ℝ))) = -3 / (4 * (r : ℝ) * n) := by
      field_simp [hr_pos.ne', hn_pos.ne']; ring
    linarith only [h1, h2]
  have hfinal_arith : 1 / (8 * (r : ℝ) * n) + 1 / (8 * (r : ℝ) * n) + -3 / (4 * (r : ℝ) * n) =
      -1 / (2 * (r : ℝ) * n) := by field_simp [hr_pos.ne', hn_pos.ne']; ring
  have hσ0 (l : Fin r) : (⟨(l.val + 0) % r, Nat.mod_lt _ hr'⟩ : Fin r) = l := by
    ext; simp [Nat.mod_eq_of_lt l.isLt]
  simp_rw [hσ0]
  dsimp only [σ, n, ρ, a] at hsum_step herr1 herr2 hmain_comb hfinal_arith ⊢
  linarith only [hsum_step, herr1, herr2, hmain_comb, hfinal_arith]

/-- **Regime 2**: Fixing 2 or 3 ordinary inputs to interior symbols increases the expected
score against `Q` by at most `100 / n`. -/
private theorem two_three_replacement_score_diff_le
    {m r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (pStar : ℝ[X]) (hpStar : IsLaw r pStar)
    (a_ord : Fin m → ℝ) (ha_ord : ∀ k, 0 ≤ a_ord k ∧ a_ord k ≤ 1)
    {C_imp : ℝ} (hCimp : 1 ≤ C_imp)
    (hε : totalVariation (singleResidueMass r pStar) (uniformMass r) ≤ C_imp / ((m + 1 : ℕ) : ℝ))
    (hbias : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) + (endpointBias r pStar - 1 / 2) ^ 2 ≤
        C_imp * (r : ℝ) / ((m + 1 : ℕ) : ℝ))
    (hn_big : ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4 ≤ ((m + 1 : ℕ) : ℝ))
    (T : Finset (Fin m)) (hdrop : m - T.card ≤ 3) (s : ℕ) (hs : s ≤ (m - T.card) * (r - 1)) :
    let ρ := singleResidueMass r pStar
    let a := endpointBias r pStar
    let m0 := ∑ k, a_ord k
    let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / ((m + 1 : ℕ) : ℝ) else m0 / (m : ℝ)
    let q_end (k : Fin m) : ℝ[X] := C (1 - a_ord k) + C (a_ord k) * X ^ r
    refScore (m := m) ρ β (pStar * (X ^ s * ∏ k ∈ T, q_end k)) -
      refScore (m := m) ρ β (pStar * (X ^ 0 * ∏ k : Fin m, q_end k)) ≤
      100 / ((m + 1 : ℕ) : ℝ) := by
  dsimp only
  have hr' : 0 < r := by omega
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let ρ := singleResidueMass r pStar
  let a := endpointBias r pStar
  let m0 := ∑ k, a_ord k
  let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / n else m0 / (m : ℝ)
  have ha := endpointBias_in_unit hpStar
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := by positivity
  obtain ⟨hn16, hrn, hρ_lo, hβ_bound, hβ_range⟩ :=
    ref_params_bounds hr pStar hpStar a_ord hCimp hε hbias hn_big
  have hm1 : 1 ≤ m := by omega
  have hT_le_m : T.card ≤ m := (card_le_univ T).trans_eq (Fintype.card_fin m)
  have hρ_pos (j : Fin r) : 0 < ρ j := lt_of_lt_of_le (by positivity) (hρ_lo j)
  have hβ_open (l : Fin r) : 0 < β l ∧ β l < 1 :=
    ⟨by linarith [(abs_le.mp (hβ_range l)).1], by linarith [(abs_le.mp (hβ_range l)).2]⟩
  have hs_le : s + T.card * r ≤ m * r := by
    calc s + T.card * r ≤ (m - T.card) * (r - 1) + T.card * r := Nat.add_le_add_right hs _
      _ ≤ (m - T.card) * r + T.card * r := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le r 1)) _
      _ = m * r := by rw [← add_mul, Nat.sub_add_cancel hT_le_m]
  have hS1 := refScore_of_fixed_replacements (m := m) hr' pStar hpStar a_ord ha_ord T s hs_le ρ β hρ_pos hβ_open
  have hS0 := refScore_of_fixed_replacements (m := m) hr' pStar hpStar a_ord ha_ord univ 0 (by simp) ρ β hρ_pos hβ_open
  rw [hS1, hS0, ← sum_sub_distrib]
  let σ (l : Fin r) : Fin r := ⟨(l.val + s) % r, Nat.mod_lt _ hr'⟩
  let E_err : ℝ := (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
      ((1 + (r : ℝ)) ^ 2 / n ^ 2)
  have hrow_diff (l : Fin r) :
      let j := σ l
      let c_l := (l.val + s) / r
      let Q1 : ℝ[X] := X ^ c_l * (if l = 0 then coinPoly a * ∏ k ∈ T, coinPoly (a_ord k)
          else ∏ k ∈ T, coinPoly (a_ord k))
      let Q0 : ℝ[X] := X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
          else ∏ k : Fin m, coinPoly (a_ord k))
      (∑ k ∈ range (rowDegree m j + 1), Q1.coeff k * (-Real.log (biasedBinMass (rowDegree m j) (β j) k))) -
        (∑ k ∈ range (rowDegree m l + 1), Q0.coeff k * (-Real.log (biasedBinMass (rowDegree m l) (β l) k))) ≤
      (2 / n) * 49 + 2 * E_err := by
    dsimp only
    let j := σ l
    let c_l := (l.val + s) / r
    have hc_le3 : c_l ≤ 3 := by
      have h1 : l.val + s < 4 * r := by
        have := l.isLt
        have : s ≤ 3 * (r - 1) := hs.trans (Nat.mul_le_mul_right _ hdrop)
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr').mpr (by omega))
    have hc0 : (l.val + 0) / r = 0 := Nat.div_eq_of_lt (by simp [l.isLt])
    have hdeg1 : c_l + (if decide (l = 0) then 1 else 0) + T.card ≤ rowDegree m j := by
      have hls : l.val + s = c_l * r + j.val := by have := Nat.div_add_mod (l.val + s) r; dsimp [c_l, j, σ]; linarith
      unfold rowDegree; by_cases hj0 : j = 0 <;> by_cases hl0 : l = 0 <;> simp [hj0, hl0]
      · have hjv : j.val = 0 := congrArg Fin.val hj0
        have hlv : l.val = 0 := congrArg Fin.val hl0
        have : (c_l + T.card) * r ≤ m * r := by rw [add_mul]; omega
        have : c_l + T.card ≤ m := Nat.le_of_mul_le_mul_right this hr'
        omega
      · have hjv : j.val = 0 := congrArg Fin.val hj0
        have : (c_l + T.card) * r < (m + 1) * r := by rw [add_mul, add_mul, one_mul]; have := l.isLt; omega
        have : c_l + T.card < m + 1 := Nat.lt_of_mul_lt_mul_right this
        omega
      · have hjv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have hlv : l.val = 0 := congrArg Fin.val hl0
        have : (c_l + T.card) * r < m * r := by rw [add_mul]; omega
        have : c_l + T.card < m := Nat.lt_of_mul_lt_mul_right this
        omega
      · have hjv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have : (c_l + T.card) * r < (m + 1) * r := by rw [add_mul, add_mul, one_mul]; have := l.isLt; omega
        have : c_l + T.card < m + 1 := Nat.lt_of_mul_lt_mul_right this
        omega
    have hdeg0 : 0 + (if decide (l = 0) then 1 else 0) + (univ : Finset (Fin m)).card ≤ rowDegree m l := by
      unfold rowDegree; by_cases hl0 : l = 0
      · simp [hl0]; omega
      · simp [hl0]
    have hexp1 := score_expansion_of_subset hn16 hr hrn a_ord ha_ord a ha (by linarith) hbias
      T hdrop c_l (by omega) (decide (l = 0)) j hdeg1 β hβ_range hβ_bound
    have hexp0 := score_expansion_of_subset hn16 hr hrn a_ord ha_ord a ha (by linarith) hbias
      univ (by simp) 0 (by omega) (decide (l = 0)) l hdeg0 β hβ_range hβ_bound
    simp only [decide_eq_true_eq] at hexp1 hexp0
    have hdβ (u : Fin r) : (rowDegree m u : ℝ) * β u = m0 + (if u = 0 then a else 0) := by
      unfold rowDegree; dsimp [β]
      by_cases hu : u = 0
      · simp only [hu, ite_true]; change ((m + 1 : ℕ) : ℝ) * ((m0 + a) / ((m + 1 : ℕ) : ℝ)) = m0 + a; field_simp [hn_pos.ne']
      · simp only [hu, ite_false, add_zero]; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    have hμ0_zero : (0 : ℝ) + (if l = 0 then a else 0) + m0 - (rowDegree m l : ℝ) * β l = 0 := by
      rw [hdβ l]; ring
    have hvar_le : (∑ k ∈ T, a_ord k * (1 - a_ord k)) ≤ ∑ k : Fin m, a_ord k * (1 - a_ord k) :=
      sum_le_univ_sum_of_nonneg fun k => mul_nonneg (ha_ord k).1 (by linarith [(ha_ord k).2])
    have hmean_bd : ((c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ T, a_ord k) - (rowDegree m j : ℝ) * β j) ^ 2 ≤ 49 := by
      rw [hdβ j]
      have hdrop_sum : m0 - ∑ k ∈ T, a_ord k = ∑ k ∈ univ \ T, a_ord k := by
        dsimp [m0]; rw [← sum_sdiff (subset_univ T)]; ring
      have hdrop_le : 0 ≤ ∑ k ∈ univ \ T, a_ord k ∧ ∑ k ∈ univ \ T, a_ord k ≤ 3 := by
        refine ⟨sum_nonneg fun k _ => (ha_ord k).1, ?_⟩
        calc ∑ k ∈ univ \ T, a_ord k ≤ ∑ _k ∈ univ \ T, (1 : ℝ) := sum_le_sum fun k _ => (ha_ord k).2
          _ = ((univ \ T).card : ℝ) := by simp
          _ ≤ 3 := by
            have hcard : (univ \ T).card = m - T.card := by
              rw [Finset.card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
            rw [hcard]; exact_mod_cast hdrop
      have hrew : (c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ T, a_ord k) - (m0 + if j = 0 then a else 0) =
          (c_l : ℝ) - (∑ k ∈ univ \ T, a_ord k) + (if l = 0 then a else 0) - (if j = 0 then a else 0) := by
        linarith only [hdrop_sum]
      rw [hrew]
      have habs : |(c_l : ℝ) - (∑ k ∈ univ \ T, a_ord k) + (if l = 0 then a else 0) - (if j = 0 then a else 0)| ≤ 7 := by
        have hc3 : (0 : ℝ) ≤ (c_l : ℝ) ∧ (c_l : ℝ) ≤ 3 := ⟨Nat.cast_nonneg _, by exact_mod_cast hc_le3⟩
        have ha1 : (0 : ℝ) ≤ (if l = 0 then a else 0) ∧ (if l = 0 then a else 0) ≤ 1 := by
          split_ifs; exact ha; exact ⟨le_rfl, by norm_num⟩
        have ha2 : (0 : ℝ) ≤ (if j = 0 then a else 0) ∧ (if j = 0 then a else 0) ≤ 1 := by
          split_ifs; exact ha; exact ⟨le_rfl, by norm_num⟩
        rw [abs_le]; constructor <;> linarith only [hc3.1, hc3.2, hdrop_le.1, hdrop_le.2, ha1.1, ha1.2, ha2.1, ha2.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq; linarith only [hsq]
    have h1_hi := (abs_le.mp hexp1).2
    have h0_lo := (abs_le.mp hexp0).1
    simp only [Nat.cast_zero] at h0_lo
    rw [show (∑ k ∈ univ, a_ord k) = m0 from rfl, hμ0_zero] at h0_lo
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0_lo
    rw [hc0]
    have hdiff_le :
        (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
            (∑ k ∈ T, a_ord k * (1 - a_ord k)) - n / 4 +
            ((c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ T, a_ord k) - (rowDegree m j : ℝ) * β j) ^ 2)) -
        (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
            (∑ k : Fin m, a_ord k * (1 - a_ord k)) - n / 4)) ≤
        (2 / n) * 49 := by
      have hrew :
          (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
              (∑ k ∈ T, a_ord k * (1 - a_ord k)) - n / 4 +
              ((c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ T, a_ord k) - (rowDegree m j : ℝ) * β j) ^ 2)) -
          (gaussianMain (m + 1) + 2 / n * ((if l = 0 then a * (1 - a) else 0) +
              (∑ k : Fin m, a_ord k * (1 - a_ord k)) - n / 4)) =
          (2 / n) * (((∑ k ∈ T, a_ord k * (1 - a_ord k)) - ∑ k : Fin m, a_ord k * (1 - a_ord k)) +
            ((c_l : ℝ) + (if l = 0 then a else 0) + (∑ k ∈ T, a_ord k) - (rowDegree m j : ℝ) * β j) ^ 2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (by linarith only [hvar_le, hmean_bd]) (by positivity)
    dsimp [E_err, n] at h1_hi h0_lo hdiff_le ⊢
    linarith only [h1_hi, h0_lo, hdiff_le]
  -- Sum over `l : Fin r` and bound KL + `2 * E_err` by `2 / n`
  have hρ_sum : ∑ l : Fin r, ρ l = 1 := singleResidueMass_sum hr' hpStar
  have hsum1 :
      (∑ l : Fin r, (ρ l * (-Real.log (ρ (σ l)) +
          ∑ k ∈ range (rowDegree m (σ l) + 1),
            (X ^ ((l.val + s) / r) * (if l = 0 then coinPoly a * ∏ k ∈ T, coinPoly (a_ord k)
              else ∏ k ∈ T, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m (σ l)) (β (σ l)) k))) -
        ρ l * (-Real.log (ρ l) +
          ∑ k ∈ range (rowDegree m l + 1),
            (X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
              else ∏ k : Fin m, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m l) (β l) k))))) ≤
      32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2 + 2 * E_err + 98 / n := by
    have hpt (l : Fin r) := mul_le_mul_of_nonneg_left (hrow_diff l) (hρ_pos l).le
    have hkl := residue_shift_kl_le hr' ρ hρ_lo hρ_sum s
    have hle := sum_le_sum fun l (_ : l ∈ univ) => show
        ρ l * (-Real.log (ρ (σ l)) +
          ∑ k ∈ range (rowDegree m (σ l) + 1),
            (X ^ ((l.val + s) / r) * (if l = 0 then coinPoly a * ∏ k ∈ T, coinPoly (a_ord k)
              else ∏ k ∈ T, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m (σ l)) (β (σ l)) k))) -
        ρ l * (-Real.log (ρ l) +
          ∑ k ∈ range (rowDegree m l + 1),
            (X ^ ((l.val + 0) / r) * (if l = 0 then coinPoly a * ∏ k : Fin m, coinPoly (a_ord k)
              else ∏ k : Fin m, coinPoly (a_ord k))).coeff k *
              (-Real.log (biasedBinMass (rowDegree m l) (β l) k))) ≤
        ρ l * (-Real.log (ρ (σ l)) - (-Real.log (ρ l))) + ρ l * (98 / n + 2 * E_err) by
      have h98 : (2 / n) * 49 = 98 / n := by ring
      have hl := hpt l
      rw [h98, mul_sub, mul_add] at hl
      linarith only [hl, show ρ l * (-Real.log (ρ (σ l)) - -Real.log (ρ l)) =
        ρ l * -Real.log (ρ (σ l)) - ρ l * -Real.log (ρ l) by ring,
        show ρ l * (98 / n + 2 * E_err) = ρ l * (98 / n) + ρ l * (2 * E_err) by ring]
    rw [sum_add_distrib, ← sum_mul, hρ_sum, one_mul] at hle
    linarith only [hle, hkl]
  have hC2_le3 : C_imp ^ 2 ≤ 1 + C_imp ^ 3 := by nlinarith only [hCimp]
  have hr14 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hr_pos.le
      _ = (r : ℝ) ^ 4 := by ring
  have herr1 : 32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2 ≤ 1 / n := by
    have htv0 : 0 ≤ totalVariation ρ (uniformMass r) := by unfold totalVariation; positivity
    have hsq := pow_le_pow_left₀ htv0 hε 2
    rw [div_pow] at hsq
    calc 32 * (r : ℝ) * (totalVariation ρ (uniformMass r)) ^ 2
        ≤ 32 * (r : ℝ) * (C_imp ^ 2 / n ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (32 * C_imp ^ 2 * (r : ℝ) / n) * (1 / n) := by field_simp [hn_pos.ne']
      _ ≤ 1 * (1 / n) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one hn_pos]
          have hprod := mul_le_mul hC2_le3 hr14 hr_pos.le (by positivity)
          have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
          linarith only [hprod, hn_big, hnn]
      _ = 1 / n := one_mul _
  have herr2 : 2 * E_err ≤ 1 / n := by
    dsimp [E_err]
    have hK_bd := lemma52_K_bound hCimp
    have h1r2 : (1 + (r : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith only [hr_ge2]
    have hr24 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
      calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hr_ge2]) (sq_nonneg _)
        _ = (r : ℝ) ^ 4 := by ring
    have hnum : 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2 ≤ n := by
      have h1 : 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) ≤
          80000000000000000 * (1 + C_imp ^ 3) := by linarith only [hK_bd]
      have h2 : (1 + (r : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 4 := by linarith only [h1r2, hr24]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hnn : 0 ≤ (1 + C_imp ^ 3) * (r : ℝ) ^ 4 := by positivity
      nlinarith only [h3, hn_big, hnn]
    rw [show 2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4) *
        ((1 + (r : ℝ)) ^ 2 / n ^ 2)) =
        (2 * (10000000000 * (1 + (Real.sqrt C_imp + 6) ^ 6 + (C_imp + 6) ^ 2 + (2 * Real.sqrt C_imp + 1) ^ 4)) *
        (1 + (r : ℝ)) ^ 2) / n ^ 2 by ring,
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hnum hn_pos.le
    linarith only [hmul, show 1 * n ^ 2 = n * n by ring]
  have hσ0 (l : Fin r) : (⟨(l.val + 0) % r, Nat.mod_lt _ hr'⟩ : Fin r) = l := by
    ext; simp [Nat.mod_eq_of_lt l.isLt]
  simp_rw [hσ0]
  have h100 : 1 / n + 1 / n + 98 / n = 100 / n := by ring
  dsimp only [σ, n, ρ, a] at hsum1 herr1 herr2 h100 ⊢
  linarith only [hsum1, herr1, herr2, h100]

/-- **Regime 3**: Crude `O(n)` upper bound on `refScore` for any `IsLaw ((m + 1) * r)` polynomial
when `min ρ ≥ 1/(2r)`, `r ≤ n`, and `β ∈ [1/4, 3/4]`. -/
private theorem crude_refScore_diff_le {m r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hrn : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    (ρ β : Fin r → ℝ)
    (hρ_lo : ∀ j, 1 / (2 * (r : ℝ)) ≤ ρ j) (hρ_sum : ∑ j, ρ j = 1)
    (hβ_range : ∀ j, |β j - 1 / 2| ≤ 1 / 4)
    {P P0 : ℝ[X]} (hP : IsLaw ((m + 1) * r) P) (hP0 : IsLaw ((m + 1) * r) P0) :
    refScore (m := m) ρ β P - refScore (m := m) ρ β P0 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
  have hr' : 0 < r := by omega
  have hρ_pos (j : Fin r) : 0 < ρ j := lt_of_lt_of_le (by positivity) (hρ_lo j)
  have hρ_le1 (j : Fin r) : ρ j ≤ 1 := by
    rw [← hρ_sum]; exact single_le_sum (fun l _ => (hρ_pos l).le) (mem_univ j)
  have hβ_in (j : Fin r) : 1 / 4 ≤ β j ∧ β j ≤ 3 / 4 := by
    have := abs_le.mp (hβ_range j); exact ⟨by linarith, by linarith⟩
  have hQ_le1 (j : Fin r) (k : ℕ) (hk : k ≤ rowDegree m j) :
      0 < comparisonRefQ (m := m) ρ β j k ∧ comparisonRefQ (m := m) ρ β j k ≤ 1 := by
    have hβ0 : 0 < β j := by linarith [(hβ_in j).1]
    have hβ1 : β j < 1 := by linarith [(hβ_in j).2]
    have hb_pos := biasedBinMass_pos hk hβ0 hβ1
    have hb_le1 : biasedBinMass (rowDegree m j) (β j) k ≤ 1 := by
      rw [← biasedBinMass_sum (rowDegree m j) (β j)]
      exact single_le_sum (f := fun k => biasedBinMass (rowDegree m j) (β j) k) (fun _ _ => biasedBinMass_nonneg hβ0.le hβ1.le)
        (mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨mul_pos (hρ_pos j) hb_pos, ?_⟩
    unfold comparisonRefQ
    exact (mul_le_mul (hρ_le1 j) hb_le1 hb_pos.le (by norm_num)).trans_eq (one_mul 1)
  have hS0_nn : 0 ≤ refScore (m := m) ρ β P0 := by
    unfold refScore
    apply sum_nonneg; intro j _; apply sum_nonneg; intro k hk
    have hk' : k ≤ rowDegree m j := by simp only [mem_range] at hk; omega
    exact mul_nonneg (hP0.nonneg _) (neg_nonneg.mpr (Real.log_nonpos (hQ_le1 j k hk').1.le (hQ_le1 j k hk').2))
  have hlog_bd (j : Fin r) (k : ℕ) (hk : k ≤ rowDegree m j) :
      -Real.log (comparisonRefQ (m := m) ρ β j k) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
    unfold comparisonRefQ
    have hb_pos := biasedBinMass_pos hk (β := β j) (by linarith [(hβ_in j).1]) (by linarith [(hβ_in j).2])
    rw [Real.log_mul (hρ_pos j).ne' hb_pos.ne']
    have h1 : -Real.log (ρ j) ≤ 2 * (r : ℝ) := by
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (2 * (r : ℝ))) (hρ_lo j)
      rw [one_div, Real.log_inv] at hlog
      have h2r := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (r : ℝ))
      linarith only [hlog, h2r]
    have h2 : -Real.log (biasedBinMass (rowDegree m j) (β j) k) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      have hb_lo : (1 / 4 : ℝ) ^ rowDegree m j ≤ biasedBinMass (rowDegree m j) (β j) k := by
        unfold biasedBinMass
        have hc : (1 : ℝ) ≤ ((rowDegree m j).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
        have hp1 : (1 / 4 : ℝ) ^ k ≤ β j ^ k := pow_le_pow_left₀ (by norm_num) (hβ_in j).1 k
        have hp2 : (1 / 4 : ℝ) ^ (rowDegree m j - k) ≤ (1 - β j) ^ (rowDegree m j - k) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [(hβ_in j).2]) _
        calc (1 / 4 : ℝ) ^ rowDegree m j
            = 1 * (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (rowDegree m j - k) := by
              rw [one_mul, ← pow_add, Nat.add_sub_of_le hk]
          _ ≤ ((rowDegree m j).choose k : ℝ) * β j ^ k * (1 - β j) ^ (rowDegree m j - k) :=
              mul_le_mul (mul_le_mul hc hp1 (by positivity) (by positivity)) hp2 (by positivity)
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [(hβ_in j).1]) k))
      have hlog := Real.log_le_log (by positivity) hb_lo
      rw [Real.log_pow, one_div, Real.log_inv] at hlog
      have h4 : Real.log 4 ≤ 2 := by
        have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h4eq : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        linarith only [h2', h4eq]
      have hd_le : (rowDegree m j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        unfold rowDegree; split_ifs <;> push_cast <;> linarith
      nlinarith only [hlog, h4, hd_le, show (0 : ℝ) ≤ (rowDegree m j : ℝ) by positivity]
    linarith only [h1, h2, hrn]
  have hSP_le : refScore (m := m) ρ β P ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
    have hP_sum : (∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), P.coeff (k * r + j.val)) = 1 := by
      have hgrid_sum := gridRows_sum hr' hP
      rw [← hgrid_sum]
      apply sum_congr rfl; intro j _
      unfold rowMass gridRows
      by_cases hj : j = 0
      · subst hj; simp only [rowDegree]
        exact (Fin.sum_univ_eq_sum_range (fun k => P.coeff (k * r + (0 : Fin r).val)) (m + 2)).symm
      · simp only [rowDegree, hj, ite_false]
        symm
        rw [Fin.sum_univ_eq_sum_range (fun k => P.coeff (k * r + j.val)) (m + 2), sum_range_succ]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        rw [coeff_eq_zero_of_natDegree_lt (hP.degree_le.trans_lt (by omega : (m + 1) * r < (m + 1) * r + j.val)), add_zero]
    unfold refScore
    calc _ ≤ ∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1), P.coeff (k * r + j.val) * (4 * ((m + 1 : ℕ) : ℝ)) :=
          sum_le_sum fun j _ => sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hlog_bd j k (by simp only [mem_range] at hk; omega)) (hP.nonneg _)
      _ = 4 * ((m + 1 : ℕ) : ℝ) := by
          simp_rw [← sum_mul]; rw [hP_sum, one_mul]
  linarith only [hSP_le, hS0_nn]

/-! ### 5. Exact mixture expansion and Theorem 1.1 -/

private theorem refScore_add {m r : ℕ} [NeZero r] (ρ β : Fin r → ℝ) (P Q : ℝ[X]) :
    refScore (m := m) ρ β (P + Q) = refScore (m := m) ρ β P + refScore (m := m) ρ β Q := by
  unfold refScore
  simp_rw [coeff_add, add_mul, sum_add_distrib]

private theorem refScore_C_mul {m r : ℕ} [NeZero r] (ρ β : Fin r → ℝ) (c : ℝ) (P : ℝ[X]) :
    refScore (m := m) ρ β (C c * P) = c * refScore (m := m) ρ β P := by
  unfold refScore
  simp_rw [coeff_C_mul, mul_assoc, ← mul_sum]

private theorem refScore_sum {ι : Type*} {m r : ℕ} [NeZero r] (ρ β : Fin r → ℝ)
    (s : Finset ι) (f : ι → ℝ[X]) :
    refScore (m := m) ρ β (∑ i ∈ s, f i) = ∑ i ∈ s, refScore (m := m) ρ β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [refScore]
  | insert a s ha ih => rw [sum_insert ha, refScore_add, ih, sum_insert ha]

/-- **Polynomial form of Theorem 1.1**: for all `r ≥ 2` and `n = m + 1 ≥ C * r^8`,
every tuple of `n` input laws satisfies `gridEntropy n r (∏ i, p i) ≤ log (shannonZ n r)`,
with equality iff `n - 1` inputs are `endpointPoly r` and the remaining input is `shannonInput m r`. -/
theorem exact_shannon_polynomial :
    ∃ C : ℝ, 0 < C ∧ ∀ {m r : ℕ} [NeZero r], 1 ≤ m → 2 ≤ r →
      C * (r : ℝ) ^ 8 ≤ ((m + 1 : ℕ) : ℝ) →
      ∀ (p : Fin (m + 1) → ℝ[X]), (∀ i, IsLaw r (p i)) →
        gridEntropy (m + 1) r (∏ i, p i) ≤ Real.log (shannonZ (m + 1) r) ∧
        (gridEntropy (m + 1) r (∏ i, p i) = Real.log (shannonZ (m + 1) r) ↔
          ∃ iStar, p iStar = shannonInput m r ∧ ∀ j ≠ iStar, p j = endpointPoly r) := by
  obtain ⟨C0_imp, C_imp', hC0_imp, hC_imp', himp⟩ := improved_localization_estimates
  let C_imp : ℝ := max C_imp' 1
  have hCimp : 1 ≤ C_imp := le_max_right _ _
  let C_thr : ℝ := max C0_imp (max ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) (max (4 * C_imp) (max (1000 * C_imp) (100 * C_imp ^ 3))))
  have hC_pos : 0 < C_thr := lt_of_lt_of_le hC0_imp (le_max_left _ _)
  refine ⟨C_thr, hC_pos, ?_⟩
  intro m r _ hm hr hn p hp
  have hr' : 0 < r := by omega
  have hP : IsLaw ((m + 1) * r) (∏ i, p i) := by
    simpa using IsLaw.prod (s := univ) (fun i _ => hp i)
  -- First prove that `Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i)` forces
  -- equality AND exact recovery of `(shannonInput m r, endpointPoly r, ...)`.
  have hopt : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i) →
      gridEntropy (m + 1) r (∏ i, p i) = Real.log (shannonZ (m + 1) r) ∧
      ∃ iStar, p iStar = shannonInput m r ∧ ∀ j ≠ iStar, p j = endpointPoly r := by
    intro hH
    have hn_imp : C0_imp * (r : ℝ) ^ 8 ≤ ((m + 1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hn
    obtain ⟨iStar, hδε, hτ_bd, hbias_bd⟩ := himp hm hr hn_imp p hp hH
    let q (k : Fin m) : ℝ[X] := p (iStar.succAbove k)
    have hq (k : Fin m) : IsLaw r (q k) := hp (iStar.succAbove k)
    have hP_eq : ∏ i, p i = p iStar * ∏ k, q k := Fin.prod_univ_succAbove p iStar
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    let ρ := singleResidueMass r (p iStar)
    let a := endpointBias r (p iStar)
    let a_ord (k : Fin m) : ℝ := endpointBias r (q k)
    let t (k : Fin m) : ℝ := interiorMass r (q k)
    let τ : ℝ := ∑ k, t k
    have ha_ord (k : Fin m) := endpointBias_in_unit (hq k)
    have ht_in (k : Fin m) : 0 ≤ t k ∧ t k ≤ 1 := ⟨interiorMass_nonneg (hq k), interiorMass_le_one hr' (hq k)⟩
    have hτ_nn : 0 ≤ τ := sum_nonneg fun k _ => (ht_in k).1
    have hε : totalVariation ρ (uniformMass r) ≤ C_imp / n := by
      have htv0 : 0 ≤ totalVariation (rowMass (gridRows (m + 1) r (∏ i, p i))) (uniformMass r) := by
        unfold totalVariation; positivity
      have hC_le : C_imp' ≤ C_imp := le_max_left _ _
      exact (le_add_of_nonneg_left htv0).trans (hδε.trans (div_le_div_of_nonneg_right hC_le hn_pos.le))
    have hτ_le : τ ≤ C_imp * (r : ℝ) / n := by
      have hsum_eq : ∑ i ∈ univ.erase iStar, interiorMass r (p i) = τ := by
        dsimp [τ, t, q]
        linarith [add_sum_erase univ (fun i => interiorMass r (p i)) (mem_univ iStar),
          Fin.sum_univ_succAbove (fun i => interiorMass r (p i)) iStar]
      rw [hsum_eq] at hτ_bd
      exact hτ_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le) hn_pos.le)
    have hbias : (∑ k : Fin m, (a_ord k - 1 / 2) ^ 2) + (a - 1 / 2) ^ 2 ≤ C_imp * (r : ℝ) / n := by
      have hsum_eq : ∑ i ∈ univ.erase iStar, (endpointBias r (p i) - 1 / 2) ^ 2 = ∑ k, (a_ord k - 1 / 2) ^ 2 := by
        dsimp [a_ord, q]
        linarith [add_sum_erase univ (fun i => (endpointBias r (p i) - 1 / 2) ^ 2) (mem_univ iStar),
          Fin.sum_univ_succAbove (fun i => (endpointBias r (p i) - 1 / 2) ^ 2) iStar]
      rw [hsum_eq] at hbias_bd
      exact hbias_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le) hn_pos.le)
    have hr4_le_r8 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 8 := by
      calc (r : ℝ) ^ 4 = (r : ℝ) ^ 4 * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) ^ 4 * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = (r : ℝ) ^ 8 := by ring
    have hn_big : ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4 ≤ n := by
      have hC_ge : (10 : ℝ) ^ 20 * (1 + C_imp ^ 3) ≤ C_thr := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 4
          ≤ ((10 : ℝ) ^ 20 * (1 + C_imp ^ 3)) * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hr4_le_r8 (by positivity)
        _ ≤ C_thr * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ ≤ n := hn
    obtain ⟨hn16, hrn, hρ_lo, hβ_bound, hβ_range⟩ :=
      ref_params_bounds hr (p iStar) (hp iStar) a_ord hCimp hε hbias hn_big
    let m0 := ∑ k, a_ord k
    let β : Fin r → ℝ := fun j => if j = 0 then (m0 + a) / n else m0 / (m : ℝ)
    let q_end (k : Fin m) : ℝ[X] := C (1 - a_ord k) + C (a_ord k) * X ^ r
    let q_int (k : Fin m) : ℝ[X] := ∑ y ∈ range (r - 1), C ((q k).coeff (y + 1)) * X ^ (y + 1)
    have hρ_pos (j : Fin r) : 0 < ρ j := lt_of_lt_of_le (by positivity) (hρ_lo j)
    have hβ_open (l : Fin r) : 0 < β l ∧ β l < 1 :=
      ⟨by linarith [(abs_le.mp (hβ_range l)).1], by linarith [(abs_le.mp (hβ_range l)).2]⟩
    -- Decompose each ordinary input `q k = C (1 - t k) * q_end k + q_int k`
    have hq_decomp (k : Fin m) : q k = C (1 - t k) * q_end k + q_int k := by
      have hdeg_rhs : (C (1 - t k) * q_end k + q_int k).natDegree ≤ r := by
        apply (natDegree_add_le _ _).trans (max_le _ _)
        · exact natDegree_C_mul_le _ _ |>.trans ((natDegree_add_le _ _).trans
            (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
        · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy => ?_)
          have hy' : y < r - 1 := mem_range.mp hy
          exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
      ext s
      by_cases hs : s ≤ r
      · rw [coeff_add, coeff_C_mul, finsetSum_coeff]
        rcases eq_or_ne s 0 with rfl | hs0
        · have hm0 := (endpointBias_matches_endpoints hr' (hq k)).1
          have hz : ∑ y ∈ range (r - 1), (C ((q k).coeff (y + 1)) * X ^ (y + 1)).coeff 0 = 0 :=
            sum_eq_zero fun y _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
          rw [hz, add_zero, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
          simp [hr'.ne, hm0, t, a_ord]
        · by_cases hsr_eq : s = r
          · rw [hsr_eq]
            have hmr := (endpointBias_matches_endpoints hr' (hq k)).2
            have hz : ∑ y ∈ range (r - 1), (C ((q k).coeff (y + 1)) * X ^ (y + 1)).coeff r = 0 :=
              sum_eq_zero fun y hy => by
                have hy' : y < r - 1 := mem_range.mp hy
                rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
            rw [hz, add_zero, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
            simp [hr'.ne', hmr, t, a_ord]
          · have hsr : s < r := lt_of_le_of_ne hs hsr_eq
            have hz1 : (q_end k).coeff s = 0 := by
              rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; simp [hs0, hsr.ne]
            rw [hz1, mul_zero, zero_add, sum_eq_single (s - 1)]
            · rw [coeff_C_mul_X_pow, ite_eq_left (by omega)]
              congr 1; omega
            · intro y _ hy
              rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
            · intro hm'; exact (hm' (mem_range.mpr (by omega))).elim
      · rw [coeff_eq_zero_of_natDegree_lt ((hq k).degree_le.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt (by omega))]
    -- Expand `∏ k, q k` over subsets `S : Finset (Fin m)`
    have hprod_expand : (∏ k : Fin m, q k) =
        ∑ S : Finset (Fin m), C (∏ k ∈ univ \ S, (1 - t k)) * ((∏ k ∈ S, q_int k) * (∏ k ∈ univ \ S, q_end k)) := by
      have hgen : ∀ U : Finset (Fin m),
          (∏ k ∈ U, (q_int k + C (1 - t k) * q_end k)) =
          ∑ S ∈ U.powerset, C (∏ k ∈ U \ S, (1 - t k)) * ((∏ k ∈ S, q_int k) * (∏ k ∈ U \ S, q_end k)) := by
        intro U; rw [Finset.prod_add]
        apply sum_congr rfl; intro S _
        rw [prod_mul_distrib, ← map_prod C]; ring
      have hcomm : (∏ k : Fin m, q k) = ∏ k : Fin m, (q_int k + C (1 - t k) * q_end k) :=
        prod_congr rfl fun k _ => by rw [hq_decomp k, add_comm]
      rw [hcomm]; simpa only [powerset_univ] using hgen univ
    -- Express `refScore (∏ i, p i) - refScore (P_0)` as a weighted sum over `S ≠ ∅`
    let P0 : ℝ[X] := p iStar * (X ^ 0 * ∏ k : Fin m, q_end k)
    have hq_end_law (k : Fin m) : IsLaw r (q_end k) := by
      refine ⟨(natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))), ?_, by simp [q_end]⟩
      intro s; rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
      split_ifs <;> linarith [(ha_ord k).1, (ha_ord k).2]
    have hP0_law : IsLaw ((m + 1) * r) P0 := by
      have h1 : IsLaw (m * r) (∏ k : Fin m, q_end k) := by
        simpa using IsLaw.prod (s := univ) (fun k _ => hq_end_law k)
      have h2 := (hp iStar).mul h1
      simpa [P0, add_mul, one_mul, add_comm] using h2
    -- Comparison model score ≤ log Z_{n,r} by Lemma 5.1
    have hS0_le : refScore (m := m) ρ β P0 ≤ Real.log (shannonZ (m + 1) r) := by
      have hcmp := comparison_model_score_le hm hr (p iStar) (hp iStar) a_ord ha_ord hρ_pos
        (by simpa [β, n, m0, a] using hβ_open 0) (by
          let j1 : Fin r := ⟨1, by omega⟩
          have hj1 : j1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j1] at this
          simpa [β, hj1] using hβ_open j1)
      -- Show `refScore ρ β P0` equals the LHS of `comparison_model_score_le`
      have heq_score : refScore (m := m) ρ β P0 =
          ∑ j : Fin r, ∑ k ∈ range (rowDegree m j + 1),
            ρ j * (if j = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) *
              (-Real.log (comparisonRefQ (m := m) ρ β j k)) := by
        rw [refScore_of_fixed_replacements (m := m) hr' (p iStar) (hp iStar) a_ord ha_ord univ 0 (by simp) ρ β hρ_pos hβ_open]
        apply sum_congr rfl; intro l _
        have hσ0 : (⟨(l.val + 0) % r, Nat.mod_lt _ hr'⟩ : Fin r) = l := by
          ext; simp [Nat.mod_eq_of_lt l.isLt]
        have hc0 : (l.val + 0) / r = 0 := Nat.div_eq_of_lt (by simp [l.isLt])
        dsimp only; rw [hσ0, hc0, pow_zero, one_mul]
        have hcons : coinPoly a * ∏ k : Fin m, coinPoly (a_ord k) = coinProd (Fin.cons a a_ord) := by
          unfold coinProd; rw [Fin.prod_univ_succ]; rfl
        have hord : (∏ k : Fin m, coinPoly (a_ord k)) = coinProd a_ord := rfl
        have hlaw_l : IsLaw (rowDegree m l) (if l = 0 then coinProd (Fin.cons a a_ord) else coinProd a_ord) := by
          unfold rowDegree; split_ifs
          · exact coinProd_isLaw (Fin.cases (endpointBias_in_unit (hp iStar)) ha_ord)
          · exact coinProd_isLaw ha_ord
        have hsplit (k : ℕ) (hk : k ∈ range (rowDegree m l + 1)) :
            ρ l * (if l = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) *
              (-Real.log (comparisonRefQ (m := m) ρ β l k)) =
            ρ l * ((if l = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) *
              (-Real.log (ρ l))) +
            ρ l * ((if l = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) *
              (-Real.log (biasedBinMass (rowDegree m l) (β l) k))) := by
          have hk' : k ≤ rowDegree m l := by simp only [mem_range] at hk; omega
          unfold comparisonRefQ
          rw [Real.log_mul (hρ_pos l).ne' (biasedBinMass_pos hk' (hβ_open l).1 (hβ_open l).2).ne']
          ring
        rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
        have hcoeff_sum : (∑ k ∈ range (rowDegree m l + 1),
            if l = 0 then (coinProd (Fin.cons a a_ord)).coeff k else (coinProd a_ord).coeff k) = 1 := by
          have := hlaw_l.sum_coeff; split_ifs at this ⊢ <;> exact this
        rw [hcoeff_sum, one_mul, hcons, hord, mul_add]
        congr 2; apply sum_congr rfl; intro k _; split_ifs <;> rfl
      rw [heq_score]; exact hcmp
    -- Now prove `refScore (∏ i, p i) - refScore P0 ≤ -τ (1 - τ) / (2 r n) + (100 / n) * (τ^2 / 2) + (4 n) * (τ^4 / 24)`
    have hq_int_props (S : Finset (Fin m)) :
        let Q_S := ∏ k ∈ S, q_int k
        Q_S.natDegree ≤ S.card * (r - 1) ∧
        (∀ s, 0 ≤ Q_S.coeff s) ∧
        (∑ s ∈ range (S.card * (r - 1) + 1), Q_S.coeff s) = ∏ k ∈ S, t k := by
      have h1 (k : Fin m) : (q_int k).natDegree ≤ r - 1 ∧ (∀ s, 0 ≤ (q_int k).coeff s) ∧
          eval 1 (q_int k) = t k := by
        refine ⟨?_, ?_, ?_⟩
        · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy => ?_)
          have hy' : y < r - 1 := mem_range.mp hy
          exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
        · intro s; dsimp [q_int]; rw [finsetSum_coeff]
          apply sum_nonneg; intro y _
          rw [coeff_C_mul_X_pow]; split_ifs; exact (hq k).nonneg _; exact le_rfl
        · dsimp [q_int, t, interiorMass]
          rw [eval_finsetSum]
          simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
          rw [sum_range_succ]
          simp only [lt_self_iff_false, and_false, ite_false, add_zero]
          have hrange : range r = range ((r - 1) + 1) := congrArg range (by omega)
          rw [hrange, sum_range_succ']
          simp only [lt_self_iff_false, false_and, ite_false, add_zero]
          apply sum_congr rfl; intro y hy
          have hy' : y < r - 1 := mem_range.mp hy
          simp [show 0 < y + 1 by omega, show y + 1 < r by omega]
      have hdeg : (∏ k ∈ S, q_int k).natDegree ≤ S.card * (r - 1) := by
        calc (∏ k ∈ S, q_int k).natDegree ≤ ∑ k ∈ S, (q_int k).natDegree := natDegree_prod_le _ _
          _ ≤ ∑ _k ∈ S, (r - 1) := sum_le_sum fun k _ => (h1 k).1
          _ = S.card * (r - 1) := by simp
      have hnn : ∀ s, 0 ≤ (∏ k ∈ S, q_int k).coeff s := by
        clear hdeg
        induction S using Finset.induction_on with
        | empty => intro s; simp [coeff_one]; split_ifs <;> norm_num
        | insert k S hk ih =>
          intro s; rw [prod_insert hk, coeff_mul]
          exact sum_nonneg fun x _ => mul_nonneg ((h1 k).2.1 x.1) (ih x.2)
      have hsum : (∑ s ∈ range (S.card * (r - 1) + 1), (∏ k ∈ S, q_int k).coeff s) = ∏ k ∈ S, t k := by
        have heval : eval 1 (∏ k ∈ S, q_int k) = ∏ k ∈ S, t k := by
          rw [eval_prod]; exact prod_congr rfl fun k _ => (h1 k).2.2
        rw [← heval, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
        simp
      exact ⟨hdeg, hnn, hsum⟩
    have hscore_sub :
        refScore (m := m) ρ β (∏ i, p i) - refScore (m := m) ρ β P0 =
        ∑ S : Finset (Fin m),
          (∏ k ∈ univ \ S, (1 - t k)) *
            ∑ s ∈ range (S.card * (r - 1) + 1),
              (∏ k ∈ S, q_int k).coeff s *
                (refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) -
                 refScore (m := m) ρ β P0) := by
      have hS_weight : ∑ S : Finset (Fin m), subsetWeight t S = 1 := by
        have h := Finset.prod_add (s := (univ : Finset (Fin m))) (f := t) (g := fun k => 1 - t k)
        have hlhs : (∏ k : Fin m, (t k + (1 - t k))) = 1 := by simp
        rw [hlhs, powerset_univ] at h
        rw [h]; apply sum_congr rfl; intro S _; unfold subsetWeight; ring
      have hP_score : refScore (m := m) ρ β (∏ i, p i) =
          ∑ S : Finset (Fin m),
            (∏ k ∈ univ \ S, (1 - t k)) *
              ∑ s ∈ range (S.card * (r - 1) + 1),
                (∏ k ∈ S, q_int k).coeff s *
                  refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) := by
        rw [hP_eq, hprod_expand, mul_sum, refScore_sum]
        apply sum_congr rfl; intro S _
        have hdeg := (hq_int_props S).1
        have hQ_as_sum : (∏ k ∈ S, q_int k) =
            ∑ s ∈ range (S.card * (r - 1) + 1), C ((∏ k ∈ S, q_int k).coeff s) * X ^ s := by
          conv_lhs => rw [as_sum_range' (∏ k ∈ S, q_int k) (S.card * (r - 1) + 1) (Nat.lt_succ_of_le hdeg)]
          apply sum_congr rfl; intro s _; rw [C_mul_X_pow_eq_monomial]
        rw [show p iStar * (C (∏ k ∈ univ \ S, (1 - t k)) * ((∏ k ∈ S, q_int k) * ∏ k ∈ univ \ S, q_end k)) =
            C (∏ k ∈ univ \ S, (1 - t k)) * (p iStar * ((∏ k ∈ S, q_int k) * ∏ k ∈ univ \ S, q_end k)) by ring,
          refScore_C_mul]
        congr 1
        conv_lhs => rw [hQ_as_sum]
        rw [sum_mul, mul_sum, refScore_sum]
        apply sum_congr rfl; intro s _
        rw [show p iStar * (C ((∏ k ∈ S, q_int k).coeff s) * X ^ s * ∏ k ∈ univ \ S, q_end k) =
            C ((∏ k ∈ S, q_int k).coeff s) * (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) by ring,
          refScore_C_mul]
      have hP0_score : refScore (m := m) ρ β P0 =
          ∑ S : Finset (Fin m),
            (∏ k ∈ univ \ S, (1 - t k)) *
              ∑ s ∈ range (S.card * (r - 1) + 1),
                (∏ k ∈ S, q_int k).coeff s * refScore (m := m) ρ β P0 := by
        have hpt (S : Finset (Fin m)) :
            (∏ k ∈ univ \ S, (1 - t k)) *
              ∑ s ∈ range (S.card * (r - 1) + 1),
                (∏ k ∈ S, q_int k).coeff s * refScore (m := m) ρ β P0 =
            subsetWeight t S * refScore (m := m) ρ β P0 := by
          rw [← sum_mul, (hq_int_props S).2.2]; unfold subsetWeight; ring
        simp_rw [hpt, ← sum_mul, hS_weight, one_mul]
      conv_lhs => rw [hP_score, hP0_score]
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro S _
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1; apply sum_congr rfl; intro s _; ring
    -- Bound each subset `S` according to `S.card`
    have hsubset_bd (S : Finset (Fin m)) :
        (∏ k ∈ univ \ S, (1 - t k)) *
          ∑ s ∈ range (S.card * (r - 1) + 1),
            (∏ k ∈ S, q_int k).coeff s *
              (refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) -
               refScore (m := m) ρ β P0) ≤
        if S.card = 0 then 0
        else if S.card = 1 then subsetWeight t S * (-1 / (2 * (r : ℝ) * n))
        else if S.card ≤ 3 then subsetWeight t S * (100 / n)
        else subsetWeight t S * (4 * n) := by
      have h1mt_nn : 0 ≤ ∏ k ∈ univ \ S, (1 - t k) := prod_nonneg fun k _ => sub_nonneg.mpr (ht_in k).2
      have hQ_nn := (hq_int_props S).2.1
      have hQ_sum := (hq_int_props S).2.2
      by_cases h0 : S.card = 0
      · rw [ite_eq_left h0]
        have hSe : S = ∅ := card_eq_zero.mp h0
        subst hSe; simp [P0]
      · rw [ite_eq_right h0]
        by_cases h1 : S.card = 1
        · rw [ite_eq_left h1]
          obtain ⟨i, rfl⟩ := card_eq_one.mp h1
          have h1s : (∏ k ∈ {i}, q_int k) = q_int i := prod_singleton _ _
          have hcompl : univ \ {i} = univ.erase i := by ext k; simp [and_comm]
          rw [h1s, hcompl]
          have hterm (s : ℕ) (hs : s ∈ range (({i} : Finset (Fin m)).card * (r - 1) + 1)) :
              (q_int i).coeff s * (refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ.erase i, q_end k)) -
                refScore (m := m) ρ β P0) ≤
              (q_int i).coeff s * (-1 / (2 * (r : ℝ) * n)) := by
            rcases eq_or_ne s 0 with rfl | hs0
            · have hz : (q_int i).coeff 0 = 0 := by
                dsimp [q_int]; rw [finsetSum_coeff]
                exact sum_eq_zero fun y _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
              rw [hz, zero_mul, zero_mul]
            · have hsr : s < r := by simp only [card_singleton, one_mul, mem_range] at hs; omega
              have hle := single_replacement_score_diff_le hr (p iStar) (hp iStar) a_ord ha_ord
                hCimp hε hbias hn_big i s (by omega) hsr
              exact mul_le_mul_of_nonneg_left hle (by simpa [h1s] using hQ_nn s)
          calc _ ≤ (∏ k ∈ univ.erase i, (1 - t k)) *
                  ∑ s ∈ range (({i} : Finset (Fin m)).card * (r - 1) + 1),
                    (q_int i).coeff s * (-1 / (2 * (r : ℝ) * n)) :=
                mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by simpa [hcompl] using h1mt_nn)
            _ = subsetWeight t {i} * (-1 / (2 * (r : ℝ) * n)) := by
                rw [← sum_mul, ← h1s, hQ_sum, ← hcompl]; unfold subsetWeight; ring
        · rw [ite_eq_right h1]
          by_cases h3 : S.card ≤ 3
          · rw [ite_eq_left h3]
            have hdrop : m - (univ \ S).card ≤ 3 := by
              rw [Finset.card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
              have : S.card ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
              omega
            have hterm (s : ℕ) (hs : s ∈ range (S.card * (r - 1) + 1)) :
                (∏ k ∈ S, q_int k).coeff s *
                  (refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) -
                   refScore (m := m) ρ β P0) ≤
                (∏ k ∈ S, q_int k).coeff s * (100 / n) := by
              have hs' : s ≤ (m - (univ \ S).card) * (r - 1) := by
                rw [Finset.card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
                have hSm : S.card ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
                have hs1 : s ≤ S.card * (r - 1) := by simp only [mem_range] at hs; omega
                simpa [Nat.sub_sub_self hSm] using hs1
              have hle := two_three_replacement_score_diff_le hr (p iStar) (hp iStar) a_ord ha_ord
                hCimp hε hbias hn_big (univ \ S) hdrop s hs'
              exact mul_le_mul_of_nonneg_left hle (hQ_nn s)
            calc _ ≤ (∏ k ∈ univ \ S, (1 - t k)) *
                    ∑ s ∈ range (S.card * (r - 1) + 1), (∏ k ∈ S, q_int k).coeff s * (100 / n) :=
                  mul_le_mul_of_nonneg_left (sum_le_sum hterm) h1mt_nn
              _ = subsetWeight t S * (100 / n) := by
                  rw [← sum_mul, hQ_sum]; unfold subsetWeight; ring
          · rw [ite_eq_right h3]
            have hterm (s : ℕ) (hs : s ∈ range (S.card * (r - 1) + 1)) :
                (∏ k ∈ S, q_int k).coeff s *
                  (refScore (m := m) ρ β (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) -
                   refScore (m := m) ρ β P0) ≤
                (∏ k ∈ S, q_int k).coeff s * (4 * n) := by
              have hPS_law : IsLaw ((m + 1) * r) (p iStar * (X ^ s * ∏ k ∈ univ \ S, q_end k)) := by
                have hQ_law : IsLaw ((univ \ S).card * r) (∏ k ∈ univ \ S, q_end k) := by
                  simpa using IsLaw.prod (s := univ \ S) (fun k _ => hq_end_law k)
                have hs_le : s + (univ \ S).card * r ≤ m * r := by
                  have hSm : S.card ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
                  have hcard : (univ \ S).card = m - S.card := by
                    rw [Finset.card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
                  rw [hcard]
                  have hs1 : s ≤ S.card * (r - 1) := by simp only [mem_range] at hs; omega
                  calc s + (m - S.card) * r ≤ S.card * (r - 1) + (m - S.card) * r := Nat.add_le_add_right hs1 _
                    _ ≤ S.card * r + (m - S.card) * r := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le r 1)) _
                    _ = m * r := by rw [← add_mul, Nat.add_sub_of_le hSm]
                have hX_law : IsLaw (m * r) (X ^ s * ∏ k ∈ univ \ S, q_end k) := by
                  refine ⟨(natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le s) hQ_law.degree_le)).trans hs_le, ?_, ?_⟩
                  · intro k; rw [coeff_X_pow_mul']; split_ifs; exact hQ_law.nonneg _; exact le_rfl
                  · simp [hQ_law.eval_one]
                simpa [add_mul, one_mul, add_comm] using (hp iStar).mul hX_law
              have hle := crude_refScore_diff_le hr (by linarith) ρ β hρ_lo
                (singleResidueMass_sum hr' (hp iStar)) hβ_range hPS_law hP0_law
              exact mul_le_mul_of_nonneg_left hle (hQ_nn s)
            calc _ ≤ (∏ k ∈ univ \ S, (1 - t k)) *
                    ∑ s ∈ range (S.card * (r - 1) + 1), (∏ k ∈ S, q_int k).coeff s * (4 * n) :=
                  mul_le_mul_of_nonneg_left (sum_le_sum hterm) h1mt_nn
              _ = subsetWeight t S * (4 * n) := by
                  rw [← sum_mul, hQ_sum]; unfold subsetWeight; ring
    -- Combine the three regimes using `subsetWeight_tail_le`
    have hdiff_le : refScore (m := m) ρ β (∏ i, p i) - refScore (m := m) ρ β P0 ≤
        -τ * (1 - τ) / (2 * (r : ℝ) * n) + (100 / n) * (τ ^ 2 / 2) + (4 * n) * (τ ^ 4 / 24) := by
      have h1 : refScore (m := m) ρ β (∏ i, p i) - refScore (m := m) ρ β P0 ≤
          (∑ S : Finset (Fin m), if S.card = 1 then subsetWeight t S else 0) * (-1 / (2 * (r : ℝ) * n)) +
          (∑ S : Finset (Fin m), if 2 ≤ S.card then subsetWeight t S else 0) * (100 / n) +
          (∑ S : Finset (Fin m), if 4 ≤ S.card then subsetWeight t S else 0) * (4 * n) := by
        rw [hscore_sub]
        have hsum_le := sum_le_sum fun S (_ : S ∈ univ) => hsubset_bd S
        refine hsum_le.trans ?_
        simp_rw [sum_mul, ← sum_add_distrib]
        apply sum_le_sum; intro S _
        have hw := subsetWeight_nonneg ht_in S
        by_cases h0 : S.card = 0
        · simp [h0]
        · by_cases h1' : S.card = 1
          · simp [h1']
          · by_cases h3 : S.card ≤ 3
            · have h2 : 2 ≤ S.card := by omega
              have h4 : ¬4 ≤ S.card := by omega
              simp [h0, h1', h3, h2, h4]
            · have h2 : 2 ≤ S.card := by omega
              have h4 : 4 ≤ S.card := by omega
              simp only [h0, h1', h3, h2, h4, ite_true, ite_false, zero_mul, zero_add]
              have : 0 ≤ subsetWeight t S * (100 / n) := mul_nonneg hw (by positivity)
              linarith
      -- Lower bound `∑_{|S| = 1} subsetWeight t S ≥ τ * (1 - τ)`
      have hcard1_ge : τ * (1 - τ) ≤ ∑ S : Finset (Fin m), if S.card = 1 then subsetWeight t S else 0 := by
        have heq_sing : (∑ S : Finset (Fin m), if S.card = 1 then subsetWeight t S else 0) =
            ∑ i : Fin m, subsetWeight t {i} := by
          have hfilter : (∑ S : Finset (Fin m), if S.card = 1 then subsetWeight t S else 0) =
              ∑ S ∈ univ.filter (fun S : Finset (Fin m) => S.card = 1), subsetWeight t S :=
            (sum_filter _ _).symm
          rw [hfilter]
          have himg : univ.filter (fun S : Finset (Fin m) => S.card = 1) = univ.image (fun i : Fin m => ({i} : Finset (Fin m))) := by
            ext S; simp only [mem_filter, mem_univ, true_and, mem_image, card_eq_one, eq_comm]
          rw [himg, sum_image (fun a _ b _ h => singleton_injective h)]
        rw [heq_sing]
        -- For each `i`, `∏ k ∈ univ \ {i}, (1 - t k) ≥ 1 - ∑ k ∈ univ \ {i}, t k ≥ 1 - τ`
        have hbern : ∀ (U : Finset (Fin m)), 1 - ∑ k ∈ U, t k ≤ ∏ k ∈ U, (1 - t k) := by
          intro U
          have h : 1 - ∑ k ∈ U, t k ≤ ∏ k ∈ U, (1 - t k) ∧ 0 ≤ ∏ k ∈ U, (1 - t k) ∧ ∏ k ∈ U, (1 - t k) ≤ 1 := by
            induction U using Finset.induction_on with
            | empty => simp
            | insert k U hk ih =>
              rw [sum_insert hk, prod_insert hk]
              have hs : 0 ≤ ∑ j ∈ U, t j := sum_nonneg fun j _ => (ht_in j).1
              refine ⟨by nlinarith only [ih.1, ih.2.1, ih.2.2, (ht_in k).1, (ht_in k).2, hs],
                by nlinarith only [ih.2.1, (ht_in k).2],
                by nlinarith only [ih.2.1, ih.2.2, (ht_in k).1, (ht_in k).2]⟩
          exact h.1
        calc τ * (1 - τ) = ∑ i : Fin m, t i * (1 - τ) := by dsimp [τ]; rw [sum_mul]
          _ ≤ ∑ i : Fin m, subsetWeight t {i} := by
            apply sum_le_sum; intro i _
            unfold subsetWeight; rw [prod_singleton]
            apply mul_le_mul_of_nonneg_left _ (ht_in i).1
            have hle : ∑ k ∈ univ \ {i}, t k ≤ τ := sum_le_univ_sum_of_nonneg fun k => (ht_in k).1
            linarith only [hbern (univ \ {i}), hle]
      have htail2 : (∑ S : Finset (Fin m), if 2 ≤ S.card then subsetWeight t S else 0) ≤ τ ^ 2 / 2 := by
        simpa [Nat.factorial] using subsetWeight_tail_le m 2 t ht_in
      have htail4 : (∑ S : Finset (Fin m), if 4 ≤ S.card then subsetWeight t S else 0) ≤ τ ^ 4 / 24 := by
        simpa [Nat.factorial] using subsetWeight_tail_le m 4 t ht_in
      have ht1 : (∑ S : Finset (Fin m), if S.card = 1 then subsetWeight t S else 0) * (-1 / (2 * (r : ℝ) * n)) ≤
          -τ * (1 - τ) / (2 * (r : ℝ) * n) := by
        have := mul_le_mul_of_nonpos_right hcard1_ge (show -1 / (2 * (r : ℝ) * n) ≤ 0 by
          rw [div_nonpos_iff]; right; exact ⟨by norm_num, by positivity⟩)
        linarith only [this, show τ * (1 - τ) * (-1 / (2 * (r : ℝ) * n)) = -τ * (1 - τ) / (2 * (r : ℝ) * n) by ring]
      have ht2 := mul_le_mul_of_nonneg_right htail2 (show 0 ≤ 100 / n by positivity)
      have ht4 := mul_le_mul_of_nonneg_right htail4 (show 0 ≤ 4 * n by positivity)
      linarith only [h1, ht1, ht2, ht4]
    -- Show `τ = 0`!
    have hτ_zero : τ = 0 := by
      have h0_le : 0 ≤ refScore (m := m) ρ β (∏ i, p i) - refScore (m := m) ρ β P0 := by
        have hgibbs := gridEntropy_le_refScore hr' hP ρ β hρ_pos (singleResidueMass_sum hr' (hp iStar)) hβ_open
        linarith only [hH, hgibbs, hS0_le]
      have h1_sub_τ : (1 / 2 : ℝ) ≤ 1 - τ := by
        have hC_ge : 4 * C_imp ≤ C_thr := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hr18 : (r : ℝ) ≤ (r : ℝ) ^ 8 := by
          calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) * (r : ℝ) ^ 7 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hr_pos.le
            _ = (r : ℝ) ^ 8 := by ring
        have hle : C_imp * (r : ℝ) / n ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]
          nlinarith only [hn, hC_ge, hr18, hr_pos, hCimp]
        linarith only [hτ_le, hle]
      have hterm1 : -τ * (1 - τ) / (2 * (r : ℝ) * n) ≤ -τ / (4 * (r : ℝ) * n) := by
        have h1 : τ * (1 / 2) ≤ τ * (1 - τ) := mul_le_mul_of_nonneg_left h1_sub_τ hτ_nn
        have h2 := div_le_div_of_nonneg_right (show -τ * (1 - τ) ≤ -τ * (1 / 2) by linarith only [h1])
          (show 0 ≤ 2 * (r : ℝ) * n by positivity)
        linarith only [h2, show -τ * (1 / 2) / (2 * (r : ℝ) * n) = -τ / (4 * (r : ℝ) * n) by ring]
      have hterm2 : (100 / n) * (τ ^ 2 / 2) ≤ τ / (16 * (r : ℝ) * n) := by
        have hC_ge : 1000 * C_imp ≤ C_thr :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        have hr28 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 8 := by
          calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
            _ = (r : ℝ) ^ 8 := by ring
        have hratio : 50 * τ ≤ 1 / (16 * (r : ℝ)) := by
          calc 50 * τ ≤ 50 * (C_imp * (r : ℝ) / n) := mul_le_mul_of_nonneg_left hτ_le (by norm_num)
            _ = 50 * C_imp * (r : ℝ) / n := by ring
            _ ≤ 1 / (16 * (r : ℝ)) := by
              rw [div_le_div_iff₀ hn_pos (by positivity)]
              have hprod : 50 * C_imp * (r : ℝ) * (16 * (r : ℝ)) ≤ C_thr * (r : ℝ) ^ 8 := by
                have h1 := mul_le_mul (show 800 * C_imp ≤ C_thr by linarith only [hC_ge, hCimp]) hr28 (by positivity) (by positivity)
                linarith only [h1, show 50 * C_imp * (r : ℝ) * (16 * (r : ℝ)) = (800 * C_imp) * (r : ℝ) ^ 2 by ring]
              dsimp only [n] at *; linarith only [hprod, hn]
        calc (100 / n) * (τ ^ 2 / 2) = τ * ((50 * τ) / n) := by ring
          _ ≤ τ * ((1 / (16 * (r : ℝ))) / n) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hratio hn_pos.le) hτ_nn
          _ = τ / (16 * (r : ℝ) * n) := by ring
      have hterm3 : (4 * n) * (τ ^ 4 / 24) ≤ τ / (16 * (r : ℝ) * n) := by
        have hC_ge : 100 * C_imp ^ 3 ≤ C_thr :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        have hτ3 : τ ^ 3 ≤ (C_imp * (r : ℝ) / n) ^ 3 := pow_le_pow_left₀ hτ_nn hτ_le 3
        have hr48 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 8 := hr4_le_r8
        have hratio : (n / 6) * τ ^ 3 ≤ 1 / (16 * (r : ℝ) * n) := by
          calc (n / 6) * τ ^ 3 ≤ (n / 6) * ((C_imp * (r : ℝ) / n) ^ 3) :=
                mul_le_mul_of_nonneg_left hτ3 (by positivity)
            _ = C_imp ^ 3 * (r : ℝ) ^ 3 / (6 * n ^ 2) := by rw [div_pow, mul_pow]; field_simp [hn_pos.ne']
            _ ≤ 1 / (16 * (r : ℝ) * n) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : C_imp ^ 3 * (r : ℝ) ^ 3 * (16 * (r : ℝ) * n) = (16 * C_imp ^ 3 * (r : ℝ) ^ 4) * n := by ring
              have h2 : 1 * (6 * n ^ 2) = (6 * n) * n := by ring
              rw [h1, h2]
              apply mul_le_mul_of_nonneg_right _ hn_pos.le
              have hprod : 16 * C_imp ^ 3 * (r : ℝ) ^ 4 ≤ C_thr * (r : ℝ) ^ 8 := by
                have h1 := mul_le_mul (show 16 * C_imp ^ 3 ≤ C_thr by linarith only [hC_ge, show 0 ≤ C_imp ^ 3 by positivity]) hr48 (by positivity) (by positivity)
                linarith only [h1]
              dsimp only [n] at *; linarith only [hprod, hn, hn_pos]
        calc (4 * n) * (τ ^ 4 / 24) = τ * ((n / 6) * τ ^ 3) := by ring
          _ ≤ τ * (1 / (16 * (r : ℝ) * n)) := mul_le_mul_of_nonneg_left hratio hτ_nn
          _ = τ / (16 * (r : ℝ) * n) := by ring
      have hneg : -τ / (4 * (r : ℝ) * n) + τ / (16 * (r : ℝ) * n) + τ / (16 * (r : ℝ) * n) =
          -τ / (8 * (r : ℝ) * n) := by ring
      have hle0 : 0 ≤ -τ / (8 * (r : ℝ) * n) := by linarith only [h0_le, hdiff_le, hterm1, hterm2, hterm3, hneg]
      have hτ_le0 : τ ≤ 0 := by
        have := (div_nonneg_iff.mp hle0).resolve_right (fun h => by linarith only [h.2, show 0 < 8 * (r : ℝ) * n by positivity])
        linarith only [this.1]
      linarith only [hτ_nn, hτ_le0]
    -- Since `τ = 0`, all ordinary inputs are endpoint coins! Apply `endpoint_ordinary_optimality`.
    have hzero (k : Fin m) : interiorMass r (q k) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun l _ => (ht_in l).1).mp hτ_zero k (mem_univ k)
    have hend := endpoint_ordinary_optimality hm hr (p iStar) (hp iStar) q hq hzero
    rw [← hP_eq] at hend
    have hHeq : gridEntropy (m + 1) r (∏ i, p i) = Real.log (shannonZ (m + 1) r) := le_antisymm hend.1 hH
    obtain ⟨hpStar_eq, hq_eq⟩ := hend.2.mp hHeq
    refine ⟨hHeq, iStar, hpStar_eq, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hq_eq k
  -- Assemble the two conjuncts of `exact_shannon_polynomial`
  refine ⟨?_, ?_⟩
  · by_cases hH : Real.log (shannonZ (m + 1) r) ≤ gridEntropy (m + 1) r (∏ i, p i)
    · exact (hopt hH).1.le
    · linarith
  · constructor
    · intro hHeq; exact (hopt hHeq.ge).2
    · rintro ⟨iStar, hi, hrest⟩
      rw [prod_distinguished iStar hi hrest]
      simpa only [shannonInput, shannonWeight, shannon_partition_formula] using
        (candidate_attains (r := r) m)

/-- **Theorem 1.1 (eventual exactness)**:
There exists an absolute constant `C > 0` such that for all `r ≥ 2` and `n ≥ C * r^8`:
1. `maximumEntropy n r = Real.log (shannonZ n r)`, and
2. For every `p ∈ inputSimplex n r`, `independentEntropy p ≤ Real.log (shannonZ n r)`,
   with equality if and only if there is a distinguished index `i : Fin n` such that `p i`
   is the distinguished law `f_{n,r}` of equation (2) and `p j` is the fair endpoint law
   for all `j ≠ i`. -/
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r : ℕ}, 2 ≤ n → 2 ≤ r → C * (r : ℝ) ^ 8 ≤ (n : ℝ) →
      maximumEntropy n r = Real.log (shannonZ n r) ∧
      ∀ p ∈ inputSimplex n r,
        independentEntropy p ≤ Real.log (shannonZ n r) ∧
        (independentEntropy p = Real.log (shannonZ n r) ↔
          ∃ i : Fin n,
            (∀ k : Fin (r + 1), p i k =
              if k.val = 0 ∨ k.val = r then Real.exp (binEntropy n) / (2 * shannonZ n r)
              else Real.exp (binEntropy (n - 1)) / shannonZ n r) ∧
            ∀ j ≠ i, ∀ k : Fin (r + 1), p j k = if k.val = 0 ∨ k.val = r then 1 / 2 else 0) := by
  obtain ⟨C, hC, hpoly⟩ := exact_shannon_polynomial
  refine ⟨C, hC, ?_⟩
  intro n r hn hr hnr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hr' : 0 < r := by omega
  let : NeZero r := ⟨hr'.ne'⟩
  have hbound : ∀ p ∈ inputSimplex (m + 1) r,
      independentEntropy p ≤ Real.log (shannonZ (m + 1) r) ∧
      (independentEntropy p = Real.log (shannonZ (m + 1) r) ↔
        ∃ i : Fin (m + 1),
          (∀ k : Fin (r + 1), p i k =
            if k.val = 0 ∨ k.val = r then Real.exp (binEntropy (m + 1)) / (2 * shannonZ (m + 1) r)
            else Real.exp (binEntropy m) / shannonZ (m + 1) r) ∧
          ∀ j ≠ i, ∀ k : Fin (r + 1), p j k = if k.val = 0 ∨ k.val = r then 1 / 2 else 0) := by
    intro p hp
    let P (i : Fin (m + 1)) : ℝ[X] := massPoly (p i)
    have hP (i : Fin (m + 1)) : IsLaw r (P i) := massPoly_isLaw (hp i).1 (hp i).2
    rw [independentEntropy_grid hr' p hp]
    obtain ⟨hle, heq⟩ := hpoly hm hr hnr P hP
    refine ⟨hle, heq.trans ?_⟩
    constructor
    · rintro ⟨i, hi, hrest⟩
      refine ⟨i, fun k => ?_, fun j hj k => ?_⟩
      · rw [← massPoly_coeff (p i) k]
        change (P i).coeff k.val = _
        rw [hi, shannonInput_coeff m r k.val (Nat.le_of_lt_succ k.isLt)]
      · rw [← massPoly_coeff (p j) k]
        change (P j).coeff k.val = _
        rw [hrest j hj, endpoint_coeff hr']
    · rintro ⟨i, hi, hrest⟩
      refine ⟨i, law_ext (hP i) (shannonInput_isLaw m r) fun k hk => ?_, fun j hj =>
          law_ext (hP j) (endpoint_isLaw hr') fun k hk => ?_⟩
      · let kf : Fin (r + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        rw [shannonInput_coeff m r k hk]
        exact (massPoly_coeff (p i) kf).trans (hi kf)
      · let kf : Fin (r + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        rw [endpoint_coeff hr']
        exact (massPoly_coeff (p j) kf).trans (hrest j hj kf)
  refine ⟨?_, by simpa only [Nat.add_sub_cancel] using hbound⟩
  obtain ⟨pMax, hpMax, hMax_eq, _⟩ := maximumEntropy_attained (m + 1) r
  exact le_antisymm (hMax_eq ▸ (hbound pMax hpMax).1)
    (shannon_candidate_lower_bound (m + 1) r (by omega) (by omega))

end BoundedSumEntropy
