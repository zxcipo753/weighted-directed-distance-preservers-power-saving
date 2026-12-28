module
public import Preserver.Core

@[expose] public section
noncomputable section
open Finset
namespace DP
set_option exponentiation.threshold 1024
variable {I V J : Type*} [Fintype I] [Fintype V] [Fintype J]
variable {μ : I → ℝ} {P : I → V → ℝ}

def normSq (μ f : I → ℝ) := ∑ i, μ i * (f i)^2
def testMass (P : I → V → ℝ) (B : Finset V) (i : I) := ∑ v ∈ B, P i v
def output (μ : I → ℝ) (P : I → V → ℝ) (f : I → ℝ) (v : V) :=
  ∑ i, μ i * f i * P i v

def Density (μ f : I → ℝ) := (∀ i, 0 ≤ f i) ∧ ∑ i, μ i * f i = 1

theorem output_sum (p : Contacts P) {f : I → ℝ} (hf : Density μ f) :
    ∑ v, output μ P f v = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, p.row, mul_one, hf.2]

omit [Fintype I] in
theorem test_range (p : Contacts P) (B : Finset V) (i : I) :
    testMass P B i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun v _ => p.nn i v,
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun v _ _ => p.nn i v)).trans
      (p.row i).le⟩

def Selected (ν : J → ℝ) (Q : J → V → ℝ) (ref : Finset V → ℝ) :=
  ∀ (A : Finset J) (B : Finset V),
    |∑ i ∈ A, ν i * (testMass Q B i - ref B)| ≤ 1 / 2^280

theorem selected_variance {ν : J → ℝ} {Q : J → V → ℝ} {ref : Finset V → ℝ}
    (p : Contacts Q) (h : Law ν) (s : Selected ν Q ref)
    (hr : ∀ B, ref B ∈ Set.Icc (0 : ℝ) 1) (e : I ↪ J)
    (survive : ∀ i, μ i ≤ 2 * ν (e i)) (B : Finset V) :
    normSq μ (fun i => testMass Q B (e i) - ref B) ≤ 4 / 2^280 := by
  classical
  let z := fun j => testMass Q B j - ref B
  let A := univ.filter fun j => 0 < z j
  let C := univ.filter fun j => ¬ 0 < z j
  have ha : ∑ j ∈ A, ν j * z j ≤ 1 / 2^280 := (abs_le.mp (s A B)).2
  have hc : -(1 / 2^280) ≤ ∑ j ∈ C, ν j * z j := (abs_le.mp (s C B)).1
  have he : ∑ j, ν j * |z j| = (∑ j ∈ A, ν j * z j) - ∑ j ∈ C, ν j * z j := by
    unfold A C
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < z j
    · simp [hj, abs_of_pos hj]
    · simp [hj, abs_of_nonpos (le_of_not_gt hj)]
  calc
    _ ≤ ∑ i, 2 * (ν (e i) * |z (e i)|) := by
      refine sum_le_sum fun i _ => ?_
      have h1 := test_range p B (e i)
      have h2 := hr B
      have hu : |z (e i)| ≤ 1 := abs_le.mpr
        ⟨by unfold z; linarith [h1.1, h2.2], by unfold z; linarith [h1.2, h2.1]⟩
      rw [← mul_assoc]
      have hz : z (e i)^2 ≤ |z (e i)| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (z (e i))]
      exact mul_le_mul (survive i) hz (sq_nonneg _) (by have := h.pos (e i); positivity)
    _ = 2 * ∑ j ∈ univ.map e, ν j * |z j| := by rw [sum_map, mul_sum]
    _ ≤ 2 * ∑ j, ν j * |z j| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        mul_nonneg (h.pos j).le (abs_nonneg _)
    _ ≤ _ := by norm_num at ha hc ⊢; linarith only [he, ha, hc]

omit [Fintype V] in
theorem center (h : Law μ) {f : I → ℝ} (hf : Density μ f)
    (smooth : normSq μ f ≤ 2^258) (B : Finset V) (r : ℝ)
    (var : normSq μ (fun i => testMass P B i - r) ≤ 4 / 2^280) :
    |(∑ v ∈ B, output μ P f v) - r| ≤ 1 / 2^10 := by
  let z := fun i => testMass P B i - r
  have he : (∑ v ∈ B, output μ P f v) - r = ∑ i, μ i * f i * z i := by
    unfold output z testMass
    rw [sum_comm]
    simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, hf.2, one_mul]
  rw [he]
  calc
    _ ≤ ∑ i, |μ i * f i * z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (μ i * f i ^ 2 / 2^269 + μ i * z i ^ 2 * 2^267) := by
      apply sum_le_sum
      intro i _
      rw [mul_assoc, abs_mul, abs_of_pos (h.pos i)]
      have hh : |f i * z i| ≤ f i ^ 2 / 2^269 + z i ^ 2 * 2^267 := by
        apply abs_le.mpr
        constructor
        · have H := sq_nonneg (f i + 2^268 * z i)
          norm_num at H ⊢
          linarith only [H]
        · have H := sq_nonneg (f i - 2^268 * z i)
          norm_num at H ⊢
          linarith only [H]
      exact (mul_le_mul_of_nonneg_left hh (h.pos i).le).trans_eq (by ring)
    _ ≤ _ := by
      simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul]
      unfold normSq at smooth var
      change ∑ i, μ i * z i ^ 2 ≤ _ at var
      norm_num at smooth var ⊢
      linarith only [smooth, var]

theorem overlap (h : Law μ) (p : Contacts P) {f g : I → ℝ}
    (hf : Density μ f) (hg : Density μ g) (fs : normSq μ f ≤ 2^258)
    (gs : normSq μ g ≤ 2^258) (ref : Finset V → ℝ)
    (var : ∀ B, normSq μ (fun i => testMass P B i - ref B) ≤ 4 / 2^280) :
    3 / 4 ≤ ∑ v, output μ P f v * output μ P g v / load μ P v := by
  classical
  let X := output μ P f
  let Y := output μ P g
  let B := univ.filter fun v => Y v < X v
  have hx : |(∑ v ∈ B, X v) - ref B| ≤ 1 / 2^10 := center h hf fs B _ (var B)
  have hy : |(∑ v ∈ B, Y v) - ref B| ≤ 1 / 2^10 := center h hg gs B _ (var B)
  have minsum : ∑ v, min (X v) (Y v) = (∑ v, X v) - (∑ v ∈ B, X v) + ∑ v ∈ B, Y v := by
    unfold B
    rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : Y v < X v
    · simp [hv, min_eq_right hv.le]
    · simp [hv, min_eq_left (le_of_not_gt hv)]
  have tx : ∑ v, X v = 1 := output_sum p hf
  calc
    _ ≤ ∑ v, (2 * min (X v) (Y v) - load μ P v) := by
      rw [sum_sub_distrib, ← mul_sum, minsum, load_sum h p]
      linarith only [tx, (abs_le.mp hx).2, (abs_le.mp hy).1]
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      rcases (load_nn h p v).eq_or_lt with hz | hv
      · have zx : X v = 0 := by simp [X, output, off_load h p hz.symm]
        rw [← hz, div_zero]
        linarith [min_le_left (X v) (Y v)]
      have nx : 0 ≤ X v := sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (h.pos i).le (hf.1 i)) (p.nn i v)
      have ny : 0 ≤ Y v := sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (h.pos i).le (hg.1 i)) (p.nn i v)
      apply (le_div_iff₀ hv).mpr
      change _ ≤ X v * Y v
      have hm := mul_le_mul (min_le_left (X v) (Y v)) (min_le_right (X v) (Y v))
        (le_min nx ny) nx
      linarith only [hm, sq_nonneg (min (X v) (Y v) - load μ P v)]

def compose (A K D : I → I → ℝ) (i l : I) := ∑ a, ∑ b, A i a * K a b * D b l

theorem window (h : Law μ) (p : Contacts P) {A D : I → I → ℝ}
    (a : Kernel μ A) (d : Kernel μ D)
    (left : ∀ i, normSq μ (fun x => A i x / μ x) ≤ 2^258)
    (right : ∀ l, normSq μ (fun x => D x l / μ l) ≤ 2^258)
    (ref : Finset V → ℝ)
    (var : ∀ B, normSq μ (fun i => testMass P B i - ref B) ≤ 4 / 2^280) :
    Lower μ (compose A (switch μ P) D) := by
  intro i l
  let f := fun x => A i x / μ x
  let g := fun x => D x l / μ l
  have hf : Density μ f := by
    refine ⟨fun x => div_nonneg (a.nn i x) (h.pos x).le, ?_⟩
    simp only [f, mul_div_cancel₀ _ (h.pos _).ne', a.row]
  have hg : Density μ g := by
    refine ⟨fun x => div_nonneg (d.nn x l) (h.pos l).le, ?_⟩
    simp only [g, div_eq_mul_inv, ← mul_assoc, ← sum_mul, d.stat, mul_inv_cancel₀ (h.pos l).ne']
  apply (le_div_iff₀ (h.pos l)).mp
  refine (overlap h p hf hg (left i) (right l) ref var).trans_eq ?_
  simp only [compose, switch, output, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun x y => ∑ v, A i x * (P x v * (μ y * P y v * (load μ P v)⁻¹)) * D y l * (μ l)⁻¹)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  unfold f g
  have := h.pos y
  field_simp

end DP
