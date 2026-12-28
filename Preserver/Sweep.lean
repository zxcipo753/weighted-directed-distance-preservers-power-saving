module
public import Preserver.Window

@[expose] public section
noncomputable section
open Finset
namespace DP
open scoped Classical
variable {I : Type*} [Fintype I] {μ : I → ℝ} {K : I → I → ℝ} {α : ℝ}

def flow (μ : I → ℝ) (K F : I → I → ℝ) := ∑ i, ∑ j, μ i * K i j * F i j
def Escapes (μ : I → ℝ) (K : I → I → ℝ) (α : ℝ) :=
  ∀ A : Finset I, 0 < ∑ i ∈ A, μ i → ∑ i ∈ A, μ i ≤ α →
    (∑ i ∈ A, μ i) / 8 ≤ ∑ i ∈ A, μ i * ∑ j ∈ univ \ A, K i j

theorem flow_left (k : Kernel μ K) (x : I → ℝ) :
    flow μ K (fun i _ => x i) = ∑ i, μ i * x i := by
  simp only [flow, ← sum_mul, ← mul_sum, k.row, mul_one]

theorem flow_right (k : Kernel μ K) (x : I → ℝ) :
    flow μ K (fun _ j => x j) = ∑ j, μ j * x j := by
  unfold flow
  rw [sum_comm]
  simp only [← sum_mul, k.stat]

theorem flow_mono (h : Law μ) (k : Kernel μ K) {F G : I → I → ℝ}
    (le : ∀ i j, F i j ≤ G i j) : flow μ K F ≤ flow μ K G :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le i j) (mul_nonneg (h.pos i).le (k.nn i j))

theorem layer (h : Law μ) (k : Kernel μ K) (esc : Escapes μ K α)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (small : ∑ i ∈ univ.filter (fun i => 0 < x i), μ i ≤ α) :
    ∑ i, μ i * x i ≤ 8 * flow μ K (fun i j => max (x i - x j) 0) := by
  classical
  let A := univ.filter (fun i => 0 < x i)
  by_cases ne : A.Nonempty
  · obtain ⟨a, ha, ham⟩ := exists_min_image A x ne
    have pos : 0 < x a := (mem_filter.mp ha).2
    let y := fun i => max (x i - x a) 0
    have sub : (univ.filter fun i => 0 < y i) ⊆ A := by
      intro i hi
      have hi' : 0 < max (x i - x a) 0 := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by
        by_contra! hn
        rw [max_eq_right (by linarith : x i - x a ≤ 0)] at hi'
        exact lt_irrefl _ hi'⟩
    have less : (univ.filter fun i => 0 < y i).card < A.card := by
      apply card_lt_card
      refine ⟨sub, fun hs => ?_⟩
      have ht := (mem_filter.mp (hs ha)).2
      simp [y] at ht
    have ih := layer h k esc y (fun _ => le_max_right _ _)
      ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h.pos i).le)).trans small)
    have split : ∀ i, x i = y i + if i ∈ A then x a else 0 := by
      intro i
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        unfold y
        rw [max_eq_left (sub_nonneg.mpr (ham i hi))]
        ring
      · have zi : x i = 0 := le_antisymm
          (le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ _, ht⟩)) (nn i)
        simp [y, hi, zi, pos.le]
    have ex : ∑ i, μ i * x i = ∑ i, μ i * y i + (∑ i ∈ A, μ i) * x a := by
      rw [sum_mul, show A = univ.filter (fun i => i ∈ A) by simp, sum_filter,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      conv => lhs; rw [split i]
      simp [mul_add, mul_ite]
    have cross : ∀ i j, max (x i - x j) 0 = max (y i - y j) 0 +
        if i ∈ A then (if j ∈ univ \ A then x a else 0) else 0 := by
      intro i j
      have non : ∀ b, b ∉ A → x b = 0 := fun b hb => le_antisymm
        (le_of_not_gt fun ht => hb (mem_filter.mpr ⟨mem_univ _, ht⟩)) (nn b)
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · simp only [hi, hj, mem_sdiff, not_true_eq_false, and_false, ite_true, ite_false,
          add_zero]
        rw [split i, split j, ite_eq_left hi, ite_eq_left hj, add_sub_add_right_eq_sub]
      · have yi : 0 ≤ y i := le_max_right _ _
        have yj : y j = 0 := by simp [y, non j hj, pos.le]
        simp [hi, hj, yj, non j hj, max_eq_left (nn i), max_eq_left yi]
        exact (split i).trans (by rw [ite_eq_left hi])
      · have yi : y i = 0 := by simp [y, non i hi, pos.le]
        simp [non i hi, yi, hi, nn j, show 0 ≤ y j from le_max_right _ _]
      · simp [non i hi, non j hj, hi, y]
    have ef : flow μ K (fun i j => max (x i - x j) 0) =
        flow μ K (fun i j => max (y i - y j) 0) +
        (∑ i ∈ A, μ i * ∑ j ∈ univ \ A, K i j) * x a := by
      unfold flow
      simp only [cross, mul_add, sum_add_distrib]
      congr 1
      rw [sum_mul]
      conv => rhs; rw [← univ_inter A, ← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · simp only [ite_eq_left hi]
        simp only [filter_mem_eq_inter, univ_inter]
        conv => rhs; rw [← univ_inter (univ \ A), ← filter_mem_eq_inter, sum_filter]
        simp [mul_sum, sum_mul, mul_ite, mul_assoc]
      · simp [hi]
    rw [ex, ef]
    linarith only [ih, mul_le_mul_of_nonneg_right
      (esc A (sum_pos (fun i _ => h.pos i) ne) small) pos.le]
  · have z : ∀ i, x i = 0 := fun i => le_antisymm (le_of_not_gt fun ht =>
      ne ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩⟩) (nn i)
    simp [flow, z]
termination_by (univ.filter fun i => 0 < x i).card
decreasing_by exact less

def variation (μ : I → ℝ) (K : I → I → ℝ) (x : I → ℝ) :=
  flow μ K (fun i j => (x i - x j)^2)

theorem sweep (h : Law μ) (k : Kernel μ K) (esc : Escapes μ K α)
    (g : I → ℝ) (small : ∑ i ∈ univ.filter (fun i => 0 < g i ^ 2), μ i ≤ α) :
    normSq μ g ≤ 64 * variation μ K g := by
  have hlo := layer h k esc (fun i => g i ^ 2) (fun _ => sq_nonneg _) small
  let x := fun i => g i ^ 2
  have est : ∀ i j, 32 * max (x i - x j) 0 ≤
      128 * (g i - g j)^2 + 17 * x i - 15 * x j := by
    intro i j
    unfold x
    rcases le_total 0 (g i ^ 2 - g j ^ 2) with ht|ht
    · rw [max_eq_left ht]
      linarith only [sq_nonneg (16*(g i-g j) - (g i+g j)),
        sq_nonneg (g i-g j)]
    · rw [max_eq_right ht]
      linarith only [sq_nonneg (16*(g i-g j) + (g i+g j)),
        sq_nonneg (g i-g j)]
  have fi := flow_mono h k est
  have fl := flow_left k x
  have fr := flow_right k x
  change ∑ i, μ i * x i ≤ 8 * flow μ K (fun i j => max (x i - x j) 0) at hlo
  change ∑ i, μ i * x i ≤ 64 * flow μ K (fun i j => (g i - g j)^2)
  simp only [flow, mul_add, mul_sub, mul_left_comm (_ * _) (32:ℝ),
    mul_left_comm (_ * _) (128:ℝ), mul_left_comm (_ * _) (17:ℝ), mul_left_comm (_ * _) (15:ℝ),
    sum_add_distrib, sum_sub_distrib, ← mul_sum] at fi fl fr hlo ⊢
  linarith only [fi, fl, fr, hlo]

end DP
