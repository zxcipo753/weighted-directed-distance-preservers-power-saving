module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
open Finset
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]

structure Law (μ : I → ℝ) : Prop where
  pos : ∀ i, 0 < μ i
  total : ∑ i, μ i = 1

structure Kernel (μ : I → ℝ) (K : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ K i j
  row : ∀ i, ∑ j, K i j = 1
  stat : ∀ j, ∑ i, μ i * K i j = μ j

def Lower (μ : I → ℝ) (K : I → I → ℝ) : Prop :=
  ∀ i j, 3 / 4 * μ j ≤ K i j

def triple (μ : I → ℝ) (K L : I → I → ℝ) (i j l : I) : ℝ :=
  μ i * K i j * μ l + μ i * (μ j * L j l) - μ i * μ j * μ l

structure Coupled (μ : I → ℝ) (K L : I → I → ℝ) (C : I → I → I → ℝ) : Prop where
  nn : ∀ i j l, 0 ≤ C i j l
  total : ∑ i, ∑ j, ∑ l, C i j l = 1
  left : ∀ i j, ∑ l, C i j l = μ i * K i j
  right : ∀ j l, ∑ i, C i j l = μ j * L j l
  outer : ∀ i l, ∑ j, C i j l = μ i * μ l

variable {μ : I → ℝ} {K L : I → I → ℝ}

theorem coupling (h : Law μ) (k : Kernel μ K) (l : Kernel μ L)
    (hk : Lower μ K) (hl : Lower μ L) :
    ∃ C, Coupled μ K L C := by
  have left : ∀ i j, ∑ a, triple μ K L i j a = μ i * K i j := by
    intro i j
    simp only [triple, sum_sub_distrib, sum_add_distrib, ← mul_sum, l.row, h.total]
    ring
  refine ⟨triple μ K L, ?_, ?_, left, ?_, ?_⟩
  · intro i j a
    have hi := h.pos i
    have hj := h.pos j
    have ha := h.pos a
    unfold triple
    linarith only [mul_le_mul_of_nonneg_left (hk i j) (mul_pos hi ha).le,
      mul_le_mul_of_nonneg_left (hl j a) (mul_pos hi hj).le,
      mul_pos (mul_pos hi hj) ha]
  · simp only [left, ← mul_sum, k.row, mul_one, h.total]
  · intro j a
    simp only [triple, sum_sub_distrib, sum_add_distrib, ← sum_mul, k.stat, h.total]
    ring
  · intro i a
    simp only [triple, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
      k.row, l.stat, h.total]
    ring

def join (μ : I → ℝ) (C D : I → I → I → ℝ) (i j l a : I) : ℝ :=
  C i j l * D l a i / (μ i * μ l)

theorem join_laws {K₃ K₄ : I → I → ℝ} {C D : I → I → I → ℝ}
    (h : Law μ) (c : Coupled μ K L C) (d : Coupled μ K₃ K₄ D) :
    (∀ i j l a, 0 ≤ join μ C D i j l a) ∧
    (∀ i j l, ∑ a, join μ C D i j l a = C i j l) ∧
    (∀ l a i, ∑ j, join μ C D i j l a = D l a i) ∧
    (∀ i l, ∑ j, ∑ a, join μ C D i j l a = μ i * μ l) ∧
    ∑ i, ∑ l, ∑ j, ∑ a, join μ C D i j l a = 1 := by
  have left : ∀ i j l, ∑ a, join μ C D i j l a = C i j l := by
    intro i j l
    simp only [join, div_eq_mul_inv, ← sum_mul, ← mul_sum, d.outer]
    have hi := h.pos i
    have hl := h.pos l
    field_simp
  refine ⟨fun i j l a => div_nonneg (mul_nonneg (c.nn i j l) (d.nn l a i))
    (mul_pos (h.pos i) (h.pos l)).le, left, ?_, ?_, ?_⟩
  · intro l a i
    simp only [join, div_eq_mul_inv, ← sum_mul, c.outer]
    have hi := h.pos i
    have hl := h.pos l
    field_simp
  · simp only [left, c.outer, implies_true]
  · simp only [left, c.outer, ← mul_sum, h.total, mul_one]

def load (μ : I → ℝ) (P : I → V → ℝ) (v : V) : ℝ := ∑ i, μ i * P i v

def switch (μ : I → ℝ) (P : I → V → ℝ) (i j : I) : ℝ :=
  ∑ v, P i v * (μ j * P j v / load μ P v)

structure Contacts (P : I → V → ℝ) : Prop where
  nn : ∀ i v, 0 ≤ P i v
  row : ∀ i, ∑ v, P i v = 1

variable {P : I → V → ℝ}

theorem load_ge (h : Law μ) (p : Contacts P) (i : I) (v : V) :
    μ i * P i v ≤ load μ P v :=
  single_le_sum (f := fun j => μ j * P j v)
    (fun j _ => mul_nonneg (h.pos j).le (p.nn j v)) (mem_univ i)

theorem load_nn (h : Law μ) (p : Contacts P) (v : V) : 0 ≤ load μ P v :=
  sum_nonneg fun i _ => mul_nonneg (h.pos i).le (p.nn i v)

theorem off_load (h : Law μ) (p : Contacts P) {v : V} (hz : load μ P v = 0)
    (i : I) : P i v = 0 := by
  by_contra hn
  exact (mul_pos (h.pos i) (lt_of_le_of_ne (p.nn i v) (Ne.symm hn))).not_ge
    ((load_ge h p i v).trans hz.le)

theorem load_sum (h : Law μ) (p : Contacts P) : ∑ v, load μ P v = 1 := by
  unfold load
  rw [sum_comm]
  simp only [← mul_sum, p.row, mul_one, h.total]

theorem balance (μ : I → ℝ) (P : I → V → ℝ) (i j : I) :
    μ i * switch μ P i j = μ j * switch μ P j i := by
  simp only [switch, mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem switch_kernel (h : Law μ) (p : Contacts P) : Kernel μ (switch μ P) := by
  have row : ∀ i, ∑ j, switch μ P i j = 1 := by
    intro i
    unfold switch
    rw [sum_comm, ← p.row i]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    simp only [div_eq_mul_inv, ← sum_mul]
    change P i v * (load μ P v * (load μ P v)⁻¹) = _
    by_cases hz : load μ P v = 0
    · rw [off_load h p hz i, zero_mul]
    · rw [mul_inv_cancel₀ hz, mul_one]
  refine ⟨fun i j => sum_nonneg fun v _ => mul_nonneg (p.nn i v)
    (div_nonneg (mul_nonneg (h.pos j).le (p.nn j v)) (load_nn h p v)), row, ?_⟩
  intro j
  simp_rw [fun i => balance μ P i j]
  rw [← mul_sum, row, mul_one]

end DP
