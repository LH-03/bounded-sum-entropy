import BoundedSumEntropy.RowStatistics

/-! # Finite product variance inequalities -/

noncomputable section
open Finset
open scoped BigOperators
namespace BoundedSumEntropy

variable {α β : Type*} [Fintype α] [Fintype β]

theorem finite_massVariance_nonneg (p f : α → ℝ) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ massVariance p f := by
  unfold massVariance
  exact sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

theorem finite_weighted_square_mean_le (p f : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) :
    (massMean p f)^2 ≤ ∑ x, p x * (f x)^2 := by
  have h := massVariance_recentering p f ht 0
  have hv := finite_massVariance_nonneg p f hp
  simp only [sub_zero] at h
  linarith

theorem finite_massVariance_pairwise (p f : α → ℝ) (ht : ∑ x, p x = 1) :
    massVariance p f = (1/2:ℝ) * ∑ x, ∑ y, p x * p y * (f x-f y)^2 := by
  have h := massVariance_recentering p f ht 0
  simp only [sub_zero] at h
  have he : (∑ x, ∑ y, p x * p y * (f x-f y)^2) =
      2 * ((∑ x, p x * (f x)^2) - (massMean p f)^2) := by
    have hi (x y : α) : p x*p y*(f x-f y)^2 =
        (p x*(f x)^2)*p y + p x*(p y*(f y)^2) - 2*(p x*f x)*(p y*f y) := by ring
    simp only [hi, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ht, mul_one, one_mul]
    change (∑ x, p x * (f x)^2) + (∑ y, p y * (f y)^2) - 2*(massMean p f)*(massMean p f) = _
    ring
  rw [he]
  linarith

/-- Averaging an independent coordinate cannot increase variance. -/
theorem finite_variance_average_le (p : α → ℝ) (q : β → ℝ) (F : α → β → ℝ)
    (hp : ∀ x, 0 ≤ p x) (htp : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (htq : ∑ y, q y = 1) :
    massVariance p (fun x => massMean q (F x)) ≤ ∑ y, q y * massVariance p (fun x => F x y) := by
  rw [finite_massVariance_pairwise p _ htp]
  simp_rw [finite_massVariance_pairwise p _ htp]
  have hd (x x' : α) : massMean q (F x) - massMean q (F x') =
      massMean q (fun y => F x y - F x' y) := by simp [massMean, mul_sub, sum_sub_distrib]
  have h : (∑ x, ∑ x', p x*p x'*(massMean q (F x)-massMean q (F x'))^2) ≤
      ∑ x, ∑ x', p x*p x'*(∑ y, q y*(F x y-F x' y)^2) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro x' _
    rw [hd]
    exact mul_le_mul_of_nonneg_left (finite_weighted_square_mean_le q _ hq htq) (mul_nonneg (hp x) (hp x'))
  have hr : (∑ x, ∑ x', p x*p x'*(∑ y, q y*(F x y-F x' y)^2)) =
      ∑ y, q y*(∑ x, ∑ x', p x*p x'*(F x y-F x' y)^2) := by
    simp only [mul_sum]
    calc
      _ = ∑ x, ∑ y, ∑ x', p x*p x'*(q y*(F x y-F x' y)^2) := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ = ∑ y, ∑ x, ∑ x', q y*(p x*p x'*(F x y-F x' y)^2) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro x' _
        ring
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [hr] at hh
  calc
    _ ≤ (1/2:ℝ) * ∑ y, q y*(∑ x, ∑ x', p x*p x'*(F x y-F x' y)^2) := hh
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
theorem finite_massVariance_moment (p f : α → ℝ) (ht : ∑ x, p x = 1) :
    massVariance p f = (∑ x, p x * (f x)^2) - (massMean p f)^2 := by
  have h := massVariance_recentering p f ht 0
  simp only [sub_zero] at h
  linarith

/-- Total variance for the product of two finite probability laws. -/
theorem finite_product_total_variance (p : α → ℝ) (q : β → ℝ) (F : α → β → ℝ)
    (htp : ∑ x, p x = 1) (htq : ∑ y, q y = 1) :
    massVariance (fun z : α × β => p z.1*q z.2) (fun z => F z.1 z.2) =
      (∑ x, p x * massVariance q (F x)) + massVariance p (fun x => massMean q (F x)) := by
  have ht : (∑ z : α × β, p z.1*q z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, htq, htp]
  rw [finite_massVariance_moment _ _ ht, finite_massVariance_moment _ _ htp]
  simp_rw [finite_massVariance_moment q _ htq]
  have hm : massMean (fun z : α × β => p z.1*q z.2) (fun z => F z.1 z.2) =
      massMean p (fun x => massMean q (F x)) := by
    simp only [massMean, Fintype.sum_prod_type, mul_sum, mul_assoc]
  rw [hm, Fintype.sum_prod_type]
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
  ring

/-- A finite product, represented recursively from its first coordinate. -/
def finiteCube (α : Type*) : ℕ → Type _
  | 0 => PUnit
  | n+1 => α × finiteCube α n

instance finiteCubeFintype (α : Type*) [Fintype α] : (n : ℕ) → Fintype (finiteCube α n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd α (finiteCube α n) _ (finiteCubeFintype α n)

/-- Independent product masses from the marginal sequence. -/
def finiteCubeMass (w : ℕ → α → ℝ) : (n : ℕ) → finiteCube α n → ℝ
  | 0, _ => 1
  | n+1, z => w 0 z.1 * finiteCubeMass (fun i => w (i+1)) n z.2

omit [Fintype α] in
theorem finiteCubeMass_nonneg (w : ℕ → α → ℝ) (hw : ∀ i x, 0 ≤ w i x) :
    ∀ n (z : finiteCube α n), 0 ≤ finiteCubeMass w n z := by
  intro n
  induction n generalizing w with
  | zero => intro z; simp [finiteCubeMass]
  | succ n ih => intro z; exact mul_nonneg (hw 0 z.1) (ih _ (fun i x => hw (i+1) x) z.2)

theorem finiteCubeMass_sum (w : ℕ → α → ℝ) (hw : ∀ i, ∑ x, w i x = 1) :
    ∀ n, ∑ z : finiteCube α n, finiteCubeMass w n z = 1 := by
  intro n
  induction n generalizing w with
  | zero =>
    change (∑ _ : PUnit, (1:ℝ)) = 1
    simp
  | succ n ih =>
    change (∑ z : α × finiteCube α n, w 0 z.1 * finiteCubeMass (fun i => w (i+1)) n z.2) = 1
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, ih _ (fun i => hw (i+1)), hw 0]

/-- Sum of the expected conditional variances, one term per coordinate. -/
def finiteCubeEnergy (w : ℕ → α → ℝ) : (n : ℕ) → (finiteCube α n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, F =>
      (∑ z : finiteCube α n, finiteCubeMass (fun i => w (i+1)) n z *
        massVariance (w 0) (fun x => F (x,z))) +
      ∑ x, w 0 x * finiteCubeEnergy (fun i => w (i+1)) n (fun z => F (x,z))

/-- Efron–Stein tensorization for finite independent coordinates. -/
theorem finiteCube_efronStein (w : ℕ → α → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (ht : ∀ i, ∑ x, w i x = 1) : ∀ n (F : finiteCube α n → ℝ),
    massVariance (finiteCubeMass w n) F ≤ finiteCubeEnergy w n F := by
  intro n
  induction n generalizing w with
  | zero =>
    intro F
    change PUnit → ℝ at F
    change massVariance (fun _ : PUnit => (1:ℝ)) F ≤ 0
    simp [massVariance, massMean]
  | succ n ih =>
    intro F
    let q := finiteCubeMass (fun i => w (i+1)) n
    have hq : ∀ z, 0 ≤ q z := finiteCubeMass_nonneg _ (fun i x => hw (i+1) x) n
    have htq : ∑ z, q z = 1 := finiteCubeMass_sum _ (fun i => ht (i+1)) n
    change massVariance (fun z : α × finiteCube α n => w 0 z.1*q z.2) (fun z => F z) ≤ _
    rw [finite_product_total_variance (w 0) q (fun x z => F (x,z)) (ht 0) htq]
    have hmean := finite_variance_average_le (w 0) q (fun x z => F (x,z)) (hw 0) (ht 0) hq htq
    have htail : (∑ x, w 0 x * massVariance q (fun z => F (x,z))) ≤
        ∑ x, w 0 x * finiteCubeEnergy (fun i => w (i+1)) n (fun z => F (x,z)) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (ih _ (fun i x => hw (i+1) x) (fun i => ht (i+1)) _) (hw 0 x)
    change _ ≤ (∑ z, q z * massVariance (w 0) (fun x => F (x,z))) + _
    linarith

/-- The recursive cube is canonically the ordinary finite function space. -/
def finiteCubeEquiv (α : Type*) : (n : ℕ) → finiteCube α n ≃ (Fin n → α)
  | 0 => { toFun := fun _ i => Fin.elim0 i
           invFun := fun _ => PUnit.unit
           left_inv := by intro x; cases x; rfl
           right_inv := by intro f; funext i; exact Fin.elim0 i }
  | n+1 => ((Equiv.refl α).prodCongr (finiteCubeEquiv α n)).trans (Fin.consEquiv (fun _ => α))

omit [Fintype α] in
theorem finiteCubeMass_eq_prod (w : ℕ → α → ℝ) : ∀ n (z : finiteCube α n),
    finiteCubeMass w n z = ∏ i : Fin n, w i.val ((finiteCubeEquiv α n z) i) := by
  intro n
  induction n generalizing w with
  | zero => intro z; simp [finiteCubeMass]
  | succ n ih =>
    intro z
    rw [Fin.prod_univ_succ]
    change w 0 z.1 * finiteCubeMass (fun i => w (i+1)) n z.2 =
      w 0 z.1 * ∏ i : Fin n, w (i.val+1) ((finiteCubeEquiv α n z.2) i)
    rw [ih]

/-- The Efron–Stein inequality in the usual `Fin n → α` coordinates; the
right-hand side enumerates the coordinate conditional variances recursively. -/
theorem finite_function_efronStein (w : ℕ → α → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (ht : ∀ i, ∑ x, w i x = 1) (n : ℕ) (F : (Fin n → α) → ℝ) :
    massVariance (fun x => ∏ i : Fin n, w i.val (x i)) F ≤
      finiteCubeEnergy w n (fun z => F (finiteCubeEquiv α n z)) := by
  let e := finiteCubeEquiv α n
  have hm : massMean (fun x => ∏ i : Fin n, w i.val (x i)) F =
      massMean (finiteCubeMass w n) (fun z => F (e z)) := by
    unfold massMean
    rw [← Fintype.sum_equiv e]
    intro z
    rw [finiteCubeMass_eq_prod]
  have hv : massVariance (fun x => ∏ i : Fin n, w i.val (x i)) F =
      massVariance (finiteCubeMass w n) (fun z => F (e z)) := by
    unfold massVariance
    rw [hm, ← Fintype.sum_equiv e]
    intro z
    rw [finiteCubeMass_eq_prod]
  rw [hv]
  exact finiteCube_efronStein w hw ht n _

end BoundedSumEntropy











