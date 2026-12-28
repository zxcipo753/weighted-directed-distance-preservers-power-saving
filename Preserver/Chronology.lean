module
public import Preserver.Schedule

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → ℝ} {f X Y Z : I → I → ℝ}
def transition (μ : I → ℝ) (f : I → I → ℝ) (i j : I) := μ j * f i j

def Legal (μ : I → ℝ) (f X Y : I → I → ℝ) :=
  Kernel μ (transition μ f) ∧ Tight μ (transition μ f) X Y

theorem update (h : Law μ) (u : Legal μ f X Y) {P : I → V → ℝ} (p : Contacts P)
    (v : Tight μ (switch μ P) Y Z) :
    Legal μ (fun i => step (switch μ P) (f i)) X Z := by
  have eq : transition μ (fun i => step (switch μ P) (f i)) = product (transition μ f) (switch μ P) := by
    funext i j
    simp only [transition,step,product,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [← mul_assoc,balance μ P j a]
    ring
  unfold Legal
  rw [eq]
  exact ⟨product_kernel u.1 (switch_kernel h p),product_tight h u.1 (switch_kernel h p) u.2 v⟩

theorem stationary (h : Law μ) (X : I → I → ℝ) : Legal μ (point μ) X X := by
  have eq : transition μ (point μ) = fun i j => if i = j then 1 else 0 := by
    funext i j
    unfold transition point
    split
    · rename_i e
      rw [e,mul_div_cancel₀ _ (h.pos _).ne']
    · rw [mul_zero]
  unfold Legal
  rw [eq]
  constructor
  · constructor
    · intro i j; split <;> norm_num
    · intro i; simp
    · intro j; simp [mul_ite]
  · have zero : ∀ i, fare X X i i = 0 := fun i => le_antisymm
      (fare_le i i (by simp)) (by simpa using fare_upper X X i i i)
    simp [Tight,flow,mul_ite,ite_mul,zero]

theorem group_tight (h : Law μ) {P : ℕ → I → V → ℝ} (B : ℕ → I → I → ℝ)
    (u : Legal μ f X (B 0)) (ass : ∀ t < 512,
      Contacts (P t) ∧ Tight μ (switch μ (P t)) (B t) (B (t+1))) :
    Legal μ (fun i => group μ P (f i) 512) X (B 512) := by
  suffices ∀ n ≤ 512, Legal μ (fun i => group μ P (f i) n) X (B n) from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => u
  | succ n ih =>
    intro hn
    exact update h (ih (Nat.le_of_succ_le hn)) (ass _ hn).1 (ass _ hn).2

theorem forward_tight (h : Law μ) {P : ℕ → ℕ → I → V → ℝ} (B : ℝ → I → I → ℝ)
    (J : ℕ) (ass : ∀ j ≤ J, ∀ t < 512, Contacts (P j t) ∧
      Tight μ (switch μ (P j t)) (B (offset j t)) (B (offset j (t+1)))) :
    Tight μ (forward μ P J) (B (span (J+1))) (B 0) := by
  suffices ∀ n ≤ J, ∀ f X, Legal μ f X (B (span (n+1))) →
      Legal μ (fun i => side μ P (f i) n) X (B 0) from
    (this _ le_rfl _ _ (stationary h _)).2
  have advance (n : ℕ) (hn : n ≤ J) (f X : I → I → ℝ)
      (a : Legal μ f X (B (span (n+1)))) :
      Legal μ (fun i => group μ (P n) (f i) 512) X (B (span n)) := by
    have c : offset n 512 = span n := by rw [offset,span_next];norm_num
    rw [← c]
    exact group_tight h (fun t => B (offset n t)) (by simpa [offset] using a) (ass n hn)
  intro n
  induction n with
  | zero =>
    intro hn f X a
    have m := advance 0 hn f X a
    rw [show span 0 = 0 by simp [span]] at m
    exact m
  | succ n ih =>
    intro hn f X a
    exact ih (Nat.le_of_succ_le hn) _ _ (advance _ hn f X a)

theorem backward_tight {P : ℕ → ℕ → I → V → ℝ} {J : ℕ}
    (ass : Tight μ (forward μ P J) (-Y) (-X)) : Tight μ (backward μ P J) X Y := by
  have eq : flow μ (backward μ P J) (fare X Y) =
      flow μ (forward μ P J) (fare (-Y) (-X)) := by
    unfold flow
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have fe : fare X Y j i = fare (-Y) (-X) i j := by
      apply le_antisymm <;> apply fare_le <;> intro t
      · simpa [sub_eq_add_neg,add_comm] using fare_upper (-Y) (-X) t i j
      · simpa [sub_eq_add_neg,add_comm] using fare_upper X Y t j i
    rw [fe]
    unfold forward backward
    ring
  unfold Tight
  rw [eq]
  apply ass.trans_eq
  simp only [diagonal, Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring

variable [LinearOrder I] (r : Records I V)

def rowData (d : Fin 4) (b : Bool) (j t : ℕ) :=
  contacts r (slotStart d b j t) (slotStart d b j t + width j)

def face (d : Fin 4) (b : Bool) (a : ℝ) :=
  if b then -boundary r (centerEnd d + a) else boundary r (centerStart d - a)

theorem chronological (h : Law μ) (d : Fin 4) (b : Bool) (j t : ℕ) (ht : t < 512)
    (p : Contacts (rowData r d b j t)) :
    Tight μ (switch μ (rowData r d b j t))
      (face r d b (offset j t)) (face r d b (offset j (t+1))) := by
  have hi := (slot_bounds d b j t ht).2
  cases b
  · apply local_tight h p r.F
    · exact fun a i v e => (between r hi i v e a).1
    · intro a i v e
      have q := (between r hi i v e a).2
      simp only [face, Bool.false_eq_true, ite_false, offset_next,
        show centerStart d - (offset j t - width j) = centerStart d - offset j t + width j by ring]
      exact q
  · apply local_tight h p (fun i v => -r.F i v)
    · intro a i v e
      have q := (between r hi i v e a).2
      simp only [slotStart,ite_true,offset_next,
        show centerEnd d + (offset j t - width j) + width j = centerEnd d + offset j t by ring] at q
      simp only [face,ite_true,Pi.neg_apply]
      linarith
    · intro a i v e
      have q := (between r hi i v e a).1
      simp only [slotStart,ite_true] at q
      simp only [face,ite_true,Pi.neg_apply]
      linarith

end DP
