module
public import Preserver.Chronology

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → ℝ}
  {X Y X' Y' K : I → I → ℝ}

theorem pad (h : Law μ) (k : Kernel μ K) (u : Tight μ K X Y)
    (l : ∀ t i, X t i - X' t i ≤ X i i - X' i i)
    (r : ∀ t i, Y' t i - Y t i ≤ Y' i i - Y i i) :
    Tight μ K X' Y' := by
  have le : ∀ i j, fare X' Y' i j ≤ X i i - X' i i + fare X Y i j + (Y' j j - Y j j) := by
    intro i j
    apply fare_le
    intro t
    linarith only [l t i, r t j, fare_upper X Y t i j]
  have b := flow_mono h k le
  have a := flow_left k (fun i => X i i - X' i i)
  have c := flow_right k (fun j => Y' j j - Y j j)
  simp only [Tight,flow,diagonal,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib] at a b c u ⊢
  linarith only [a,b,c,u]

variable [LinearOrder I] (r : Records I V)

def central (d : Fin 4) := contacts r (centerStart d) (centerEnd d)

def actual (μ : I → ℝ) (J : ℕ) (d : Fin 4) :=
  windowMatrix μ J (rowData r d false) (rowData r d true) (central r d)

theorem whole_tight (h : Law μ) {J : ℕ} (atom : ∀ i, 1/μ i ≤ 2^J) (d : Fin 4)
    (n : ∀ i, 0 < r.n i) (s : ∀ b, SideConditions μ J (rowData r d b))
    (c : Contacts (central r d)) :
    Tight μ (actual r μ J d) (boundary r (start d)) (boundary r (start d + 1/8)) := by
  have leg (b : Bool) : Tight μ (forward μ (rowData r d b) J)
      (face r d b (span (J+1))) (face r d b 0) := by
    apply forward_tight h
    intro j hj t ht
    have p := (s b j hj t ht).1
    exact ⟨p,chronological r h d b j t ht p⟩
  have a := leg false
  have b := leg true
  simp only [face,ite_true,Bool.false_eq_true,ite_false,sub_zero,add_zero] at a b
  have mid : Tight μ (switch μ (central r d)) (boundary r (centerStart d))
      (boundary r (centerEnd d)) := by
    have hy : centerEnd d ≤ 1 := by unfold centerEnd; linarith [(limits d).2]
    exact local_tight h c r.F (fun t i v e => (between r hy i v e t).1)
      (fun t i v e => (between r hy i v e t).2)
  have ka := (side_kernels h atom (s false)).1
  have kb := (side_kernels h atom (s true)).2
  have km := switch_kernel h c
  have both := product_tight h ka (product_kernel km kb) a (product_tight h km kb mid (backward_tight b))
  have same : actual r μ J d = product (forward μ (rowData r d false) J)
      (product (switch μ (central r d)) (backward μ (rowData r d true) J)) := by
    funext i j
    simp only [actual,windowMatrix,compose,product,mul_sum,mul_assoc]
  rw [same]
  apply pad h (product_kernel ka (product_kernel km kb)) both
  · intro t i
    apply r.mono
    · apply mark_mono
      unfold centerStart
      linarith [(span_range (J+1)).2]
    · unfold mark
      have := n i
      omega
  · intro t i
    apply r.mono
    · apply mark_mono
      unfold centerEnd
      linarith [(span_range (J+1)).2]
    · unfold mark
      have := n i
      omega

theorem impossible (h : Law μ) {J : ℕ} (atom : ∀ i, 1/μ i ≤ 2^J)
    (n : ∀ i, 32 ≤ (r.n i:ℝ)) (two : ∃ i j : I, i < j)
    (s : ∀ d b, SideConditions μ J (rowData r d b))
    (c : ∀ d, Contacts (central r d))
    (mix : ∀ d, Kernel μ (actual r μ J d) ∧ Lower μ (actual r μ J d)) : False := by
  have pos (i : I) : 0 < r.n i := by exact_mod_cast (show (0:ℝ) < r.n i by linarith [n i])
  have u := fun d => whole_tight r h atom d pos (s d) (c d)
  have t1 := u 0
  have t2 := u 1
  have t3 := u 2
  have t4 := u 3
  norm_num [start] at t1 t2 t3 t4
  apply no_exchange h (mix 0) (mix 1) (mix 2) (mix 3) t1 t2 t3 t4
  · intro i j
    apply r.mono
    · exact mark_mono _ (by norm_num)
    · unfold mark
      have := pos j
      omega
  · obtain ⟨i,j,lt⟩ := two
    refine ⟨i,j, r.strict i j _ _ lt ?_ ?_⟩
    · exact gap_strict r (by norm_num) (by norm_num) _ (by linarith [n j])
    · unfold mark
      have := pos j
      omega

end DP
