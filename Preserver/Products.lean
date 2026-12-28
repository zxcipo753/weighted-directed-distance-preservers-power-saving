module
public import Preserver.Escape
public import Preserver.Pruning

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → ℝ}
  {A K L : I → I → ℝ} {J : ℕ} {P : ℕ → ℕ → I → V → ℝ}

def Weighted (μ : I → ℝ) (f : I → I → ℝ) :=
  ∀ x, ∑ i, μ i * f i x = 1

theorem step_weighted {f : I → I → ℝ} (w : Weighted μ f) (k : Kernel μ K) :
    Weighted μ (fun i => step K (f i)) := by
  intro x
  simp only [step, mul_sum, mul_left_comm (μ _) (K _ _)]
  rw [sum_comm]
  simp only [← mul_sum, w _, mul_one,k.row]

theorem group_weighted {f : I → I → ℝ} {Q : ℕ → I → V → ℝ} (h : Law μ)
    (w : Weighted μ f) (p : ∀ t < 512, Contacts (Q t)) (t : ℕ) (ht : t ≤ 512) :
    Weighted μ (fun i => group μ Q (f i) t) := by
  induction t with
  | zero => exact w
  | succ t ih => exact step_weighted (ih (Nat.le_of_succ_le ht)) (switch_kernel h (p t ht))

theorem side_weighted {f : I → I → ℝ} (h : Law μ)
    (w : Weighted μ f) (p : ∀ j ≤ J, ∀ t < 512, Contacts (P j t)) :
    Weighted μ (fun i => side μ P (f i) J) := by
  induction J generalizing f with
  | zero => exact group_weighted h w (p 0 le_rfl) 512 le_rfl
  | succ j ih =>
    exact ih (group_weighted h w (p (j+1) le_rfl) 512 le_rfl)
      (fun k hk => p k (Nat.le_succ_of_le hk))

def forward (μ : I → ℝ) (P : ℕ → ℕ → I → V → ℝ) (J : ℕ) (i a : I) :=
  μ a * side μ P (point μ i) J a
def backward (μ : I → ℝ) (P : ℕ → ℕ → I → V → ℝ) (J : ℕ) (a i : I) :=
  μ i * side μ P (point μ i) J a

def SideConditions (μ : I → ℝ) (J : ℕ) (P : ℕ → ℕ → I → V → ℝ) :=
  ∀ j ≤ J, ∀ t < 512, Contacts (P j t) ∧ Escapes μ (switch μ (P j t)) (alpha j)

theorem side_kernels (h : Law μ) (atom : ∀ i, 1 / μ i ≤ 2^J) (p : SideConditions μ J P) :
    Kernel μ (forward μ P J) ∧ Kernel μ (backward μ P J) := by
  have w : Weighted μ (point μ) := by
    intro x
    simp [point,mul_ite,(h.pos x).ne']
  have q := side_weighted h w (fun j hj t ht => (p j hj t ht).1)
  have d := fun i => (side_from_point h p i (atom i)).1
  constructor
  · refine ⟨fun i a => mul_nonneg (h.pos a).le ((d i).1 a), fun i => (d i).2, ?_⟩
    intro a
    simp only [forward, mul_left_comm (μ _) (μ a), ← mul_sum, q a, mul_one]
  · refine ⟨fun a i => mul_nonneg (h.pos i).le ((d i).1 a), q, ?_⟩
    intro i
    simp only [backward, mul_left_comm (μ _) (μ i), ← mul_sum, (d i).2, mul_one]

theorem compose_kernel (a : Kernel μ A) (k : Kernel μ K) (l : Kernel μ L) :
    Kernel μ (compose A K L) := by
  refine ⟨fun i j => sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (a.nn i x) (k.nn x y)) (l.nn y j), ?_, ?_⟩
  · intro i
    unfold compose
    rw [sum_comm]
    conv => lhs; arg 2; ext; rw [sum_comm]
    simp only [← mul_sum, l.row, mul_one, k.row, a.row]
  · intro j
    simp only [compose,mul_sum,← mul_assoc]
    rw [sum_comm]
    conv => lhs; arg 2; ext; rw [sum_comm]
    simp only [← sum_mul,a.stat]
    rw [sum_comm]
    simp only [← sum_mul,k.stat,l.stat]

def windowMatrix (μ : I → ℝ) (J : ℕ) (P Q : ℕ → ℕ → I → V → ℝ) (C : I → V → ℝ) :=
  compose (forward μ P J) (switch μ C) (backward μ Q J)

theorem window_product (h : Law μ) (atom : ∀ i, 1 / μ i ≤ 2^J)
    {Q : ℕ → ℕ → I → V → ℝ} (p : SideConditions μ J P) (q : SideConditions μ J Q)
    {S : Type*} [Fintype S] {ν : S → ℝ} {C : S → V → ℝ} {ref : Finset V → ℝ}
    (c : Contacts C) (v : Law ν) (sel : Selected ν C ref)
    (hr : ∀ B, ref B ∈ Set.Icc (0 : ℝ) 1) (e : I ↪ S)
    (survive : ∀ i, μ i ≤ 2 * ν (e i)) :
    Kernel μ (windowMatrix μ J P Q (C ∘ e)) ∧ Lower μ (windowMatrix μ J P Q (C ∘ e)) := by
  have contacts : Contacts (C ∘ e) := ⟨fun i => c.nn (e i), fun i => c.row (e i)⟩
  have a := (side_kernels h atom p).1
  have b := (side_kernels h atom q).2
  refine ⟨compose_kernel a (switch_kernel h contacts) b, window h contacts a b ?_ ?_
    ref (selected_variance c v sel hr e survive)⟩
  · intro i
    simp only [forward, mul_div_cancel_left₀ _ (h.pos _).ne']
    exact (side_from_point h p i (atom i)).2
  · intro i
    simp only [backward, mul_div_cancel_left₀ _ (h.pos i).ne']
    exact (side_from_point h q i (atom i)).2

end DP
