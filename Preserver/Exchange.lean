module
public import Preserver.Products

@[expose] public section
noncomputable section
open Finset
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]
  {μ : I → ℝ} {K L : I → I → ℝ}

theorem two_windows (h : Law μ) (k : Kernel μ K) (l : Kernel μ L)
    (hk : Lower μ K) (hl : Lower μ L) (x y z : I → I → ℝ)
    (tri : ∀ i j a, z i a ≤ x i j + y j a) :
    ∑ i, ∑ a, μ i * μ a * z i a ≤ flow μ K x + flow μ L y := by
  obtain ⟨C,c⟩ := coupling h k l hk hl
  calc
    _ = ∑ j, ∑ i, ∑ a, C i j a * z i a := by
      conv => rhs; rw [sum_comm]
      apply sum_congr rfl
      intro i _
      conv => rhs; rw [sum_comm]
      simp only [← sum_mul,c.outer]
    _ ≤ ∑ j, ∑ i, ∑ a, C i j a * (x i j + y j a) := by
      exact sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (tri i j a) (c.nn i j a)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        simp only [flow, ← sum_mul,c.left]
      · apply sum_congr rfl
        intro j _
        rw [sum_comm]
        simp only [← sum_mul,c.right]

def Dominates (X Y c : I → I → ℝ) := ∀ t i j, Y t j - X t i ≤ c i j
def diagonal (μ : I → ℝ) (X : I → I → ℝ) := ∑ i, μ i * X i i

theorem four_windows {K₁ K₂ K₃ K₄ : I → I → ℝ}
    (h : Law μ) (k1 : Kernel μ K₁) (k2 : Kernel μ K₂)
    (k3 : Kernel μ K₃) (k4 : Kernel μ K₄)
    (l1 : Lower μ K₁) (l2 : Lower μ K₂) (l3 : Lower μ K₃) (l4 : Lower μ K₄)
    {X A B C D Y : I → I → ℝ} {x y z w : I → I → ℝ}
    (dx : Dominates X A x) (dy : Dominates A B y)
    (dz : Dominates C D z) (dw : Dominates D Y w)
    (cx : flow μ K₁ x ≤ diagonal μ A - diagonal μ X)
    (cy : flow μ K₂ y ≤ diagonal μ B - diagonal μ A)
    (cz : flow μ K₃ z ≤ diagonal μ D - diagonal μ C)
    (cw : flow μ K₄ w ≤ diagonal μ Y - diagonal μ D)
    (gap : ∀ i a, C i a - B i a ≤ C a a - B a a) :
    ∀ i a, C i a - B i a = C a a - B a a := by
  have first := two_windows h k1 k2 l1 l2 x y (fun i a => B i a - X i i)
    (fun i j a => by linarith only [dx i i j,dy i j a])
  have last := two_windows h k3 k4 l3 l4 z w (fun a i => Y i i - C i a)
    (fun a j i => by linarith only [dz i a j,dw i j i])
  rw [sum_comm] at last
  have eq : ∑ i, ∑ a, (μ i * μ a * (B i a - X i i) + μ a * μ i * (Y i i - C i a)) ≤
      diagonal μ B - diagonal μ X + diagonal μ Y - diagonal μ C := by
    simp only [sum_add_distrib]
    linarith only [first,last,cx,cy,cz,cw]
  have id : diagonal μ B - diagonal μ X + diagonal μ Y - diagonal μ C =
      ∑ i, ∑ a, μ i * μ a * (B a a - X i i + Y i i - C a a) := by
    have left (F : I → I → ℝ) : ∑ i, ∑ a, μ i * μ a * F i i = diagonal μ F := by
      simp only [← sum_mul,← mul_sum,h.total,mul_one,diagonal]
    have right (F : I → I → ℝ) : ∑ i, ∑ a, μ i * μ a * F a a = diagonal μ F := by
      rw [sum_comm]
      simp only [← sum_mul,h.total,one_mul,diagonal]
    simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,left,right]
  rw [id] at eq
  intro i a
  apply le_antisymm (gap i a)
  by_contra! bad
  apply (not_lt_of_ge eq)
  apply sum_lt_sum
  · intro t _
    apply sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (gap t j) (mul_pos (h.pos t) (h.pos j)).le]
  · refine ⟨i,mem_univ _,?_⟩
    apply sum_lt_sum
    · intro j _
      linarith only [mul_le_mul_of_nonneg_left (gap i j) (mul_pos (h.pos i) (h.pos j)).le]
    · exact ⟨a, mem_univ _, by
        linarith only [mul_lt_mul_of_pos_left bad (mul_pos (h.pos i) (h.pos a))]⟩

theorem switch_cost (h : Law μ) {P : I → V → ℝ} (p : Contacts P)
    (x : I → I → ℝ) (pre post : I → V → ℝ)
    (bound : ∀ i j v, 0 < P i v → 0 < P j v → x i j ≤ pre i v + post j v) :
    flow μ (switch μ P) x ≤ ∑ i, μ i * ∑ v, P i v * (pre i v + post i v) := by
  let M := fun i j v => μ i * (P i v * (μ j * P j v / load μ P v))
  have left : ∀ i v, ∑ j, M i j v = μ i * P i v := by
    intro i v
    simp only [M,div_eq_mul_inv,← mul_sum,← sum_mul]
    change μ i * (P i v * (load μ P v * (load μ P v)⁻¹)) = _
    by_cases hz : load μ P v = 0
    · rw [off_load h p hz i,zero_mul]
    · rw [mul_inv_cancel₀ hz,mul_one]
  have right : ∀ j v, ∑ i, M i j v = μ j * P j v := by
    intro j v
    rw [← left j v]
    exact sum_congr rfl fun i _ => by unfold M; ring
  calc
    _ = ∑ i, ∑ j, ∑ v, M i j v * x i j := by simp only [flow, switch, M, mul_sum,sum_mul]
    _ ≤ ∑ i, ∑ j, ∑ v, M i j v * (pre i v + post j v) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun v _ => ?_
      rcases (p.nn i v).eq_or_lt with hi|hi
      · simp [M,← hi]
      rcases (p.nn j v).eq_or_lt with hj|hj
      · simp [M,← hj]
      exact mul_le_mul_of_nonneg_left (bound i j v hi hj)
        (mul_nonneg (h.pos i).le (mul_nonneg hi.le (div_nonneg
          (mul_pos (h.pos j) hj).le (load_nn h p v))))
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_sum, ← mul_assoc]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [← sum_mul,left]
      · rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
        simp only [← sum_mul,right]

end DP
