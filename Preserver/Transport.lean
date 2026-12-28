module
public import Preserver.Exchange

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]
  {μ : I → ℝ} {K L : I → I → ℝ} {X Y Z : I → I → ℝ}

def fare (X Y : I → I → ℝ) (i j : I) : ℝ :=
  if h : (univ : Finset I).Nonempty then univ.sup' h fun t => Y t j - X t i else 0

theorem fare_upper (X Y : I → I → ℝ) : Dominates X Y (fare X Y) := by
  intro t i j
  unfold fare
  rw [dite_eq_left (show (univ : Finset I).Nonempty from ⟨t,mem_univ _⟩)]
  exact le_sup' (fun a => Y a j - X a i) (mem_univ t)

theorem fare_le (i j : I) {r : ℝ} (h : ∀ t, Y t j - X t i ≤ r) : fare X Y i j ≤ r := by
  unfold fare
  rw [dite_eq_left (show (univ : Finset I).Nonempty from ⟨i,mem_univ _⟩)]
  exact sup'_le _ _ fun t _ => h t

def Tight (μ : I → ℝ) (K X Y : I → I → ℝ) :=
  flow μ K (fare X Y) ≤ diagonal μ Y - diagonal μ X

def product (K L : I → I → ℝ) (i j : I) := ∑ a, K i a * L a j

theorem product_kernel (k : Kernel μ K) (l : Kernel μ L) : Kernel μ (product K L) := by
  refine ⟨fun i j => sum_nonneg fun a _ => mul_nonneg (k.nn i a) (l.nn a j), ?_, ?_⟩
  · intro i
    unfold product
    rw [sum_comm]
    simp only [← mul_sum,l.row,mul_one,k.row]
  · intro j
    simp only [product,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,k.stat,l.stat]

theorem product_tight (h : Law μ) (k : Kernel μ K) (l : Kernel μ L)
    (u : Tight μ K X Y) (v : Tight μ L Y Z) : Tight μ (product K L) X Z := by
  have tri : ∀ i a j, fare X Z i j ≤ fare X Y i a + fare Y Z a j := by
    intro i a j
    apply fare_le
    intro t
    linarith only [fare_upper X Y t i a, fare_upper Y Z t a j]
  unfold Tight at *
  calc
    _ = ∑ i, ∑ j, ∑ a, μ i * K i a * L a j * fare X Z i j := by
      simp only [flow,product,mul_sum,sum_mul,mul_assoc]
    _ ≤ ∑ i, ∑ j, ∑ a, μ i * K i a * L a j * (fare X Y i a + fare Y Z a j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (tri i a j)
          (mul_nonneg (mul_nonneg (h.pos i).le (k.nn i a)) (l.nn a j))
    _ = flow μ K (fare X Y) + flow μ L (fare Y Z) := by
      simp only [mul_add,sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [← sum_mul,← mul_sum,l.row,mul_one]
      · rw [sum_comm]
        conv => rhs; unfold flow; rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
        simp only [← sum_mul,k.stat]
    _ ≤ _ := by linarith

theorem local_tight (h : Law μ) {P : I → V → ℝ} (p : Contacts P)
    (F : I → V → ℝ)
    (pre : ∀ t i v, 0 < P i v → F t v - X t i ≤ F i v - X i i)
    (post : ∀ t i v, 0 < P i v → Y t i - F t v ≤ Y i i - F i v) :
    Tight μ (switch μ P) X Y := by
  unfold Tight
  refine (switch_cost h p (fare X Y) (fun i v => F i v - X i i) (fun i v => Y i i - F i v)
    ?_).trans_eq ?_
  · intro i j v hi hj
    apply fare_le
    intro t
    linarith only [pre t i v hi,post t j v hj]
  · unfold diagonal
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [show ∀ v, F i v - X i i + (Y i i - F i v) = Y i i - X i i from
      fun v => by ring, ← sum_mul,p.row,one_mul]
    rw [mul_sub]

theorem no_exchange (h : Law μ) {K₁ K₂ K₃ K₄ : I → I → ℝ}
    (k1 : Kernel μ K₁ ∧ Lower μ K₁) (k2 : Kernel μ K₂ ∧ Lower μ K₂)
    (k3 : Kernel μ K₃ ∧ Lower μ K₃) (k4 : Kernel μ K₄ ∧ Lower μ K₄)
    {A B C D : I → I → ℝ}
    (u1 : Tight μ K₁ X A) (u2 : Tight μ K₂ A B) (u3 : Tight μ K₃ C D) (u4 : Tight μ K₄ D Y)
    (gap : ∀ i a, C i a - B i a ≤ C a a - B a a)
    (strict : ∃ i a, C i a - B i a < C a a - B a a) : False := by
  obtain ⟨i,a,lt⟩ := strict
  exact lt.ne (four_windows h k1.1 k2.1 k3.1 k4.1 k1.2 k2.2 k3.2 k4.2
    (fare_upper X A) (fare_upper A B) (fare_upper C D) (fare_upper D Y)
    u1 u2 u3 u4 gap i a)

end DP
