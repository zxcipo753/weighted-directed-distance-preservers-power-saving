module
public import Preserver.Selection

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace DP
variable {I V D : Type*} [Fintype I] [Fintype V] [Fintype D]

def remaining (ν : I → ℝ) (P : D → I → V → ℝ) (H : Finset I) (d : D) (v : V) :=
  ∑ i ∈ H, ν i * P d i v

def clippedLoad (ν : I → ℝ) (P : D → I → V → ℝ) (cap : D → ℝ) (H : Finset I) :=
  ∑ d, ∑ v, min (remaining ν P H d v) (cap d)

theorem pruning {ν : I → ℝ} {P : D → I → V → ℝ} {b : D → ℝ}
    (h : Law ν) (p : ∀ d, Contacts (P d)) (bp : ∀ d, 0 < b d)
    (total : ∑ d, b d ≤ 1 / 16) {u : ℝ} (hu : 0 < u)
    (size : (Fintype.card V:ℝ) = u) :
    ∃ H : Finset I, 7/8 ≤ mass ν H ∧ ∀ i ∈ H, ∀ d,
      testMass (P d) (univ.filter fun v => mix ν (P d) H v < b d/u) i ≤ 1/2 := by
  let cap := fun d => b d/u
  let c := clippedLoad ν P cap
  let score := fun H => mass ν H - 2*c H
  obtain ⟨H,_,best⟩ := exists_max_image (univ : Finset (Finset I)) score univ_nonempty
  have mx := best univ (mem_univ _)
  have mh : mass ν univ = 1 := h.total
  have upper : c univ ≤ 1/16 := by
    apply le_trans _ total
    refine sum_le_sum fun d _ => ?_
    calc
      _ ≤ ∑ _v : V, cap d := sum_le_sum fun v _ => min_le_right _ _
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, size]; unfold cap; field_simp
  have lower : 0 ≤ c H := sum_nonneg fun d _ => sum_nonneg fun v _ =>
    le_min (sum_nonneg fun i _ => mul_nonneg (h.pos i).le ((p d).nn i v))
      (div_pos (bp d) hu).le
  unfold score at mx
  have heavy : 7/8 ≤ mass ν H := by linarith
  refine ⟨H,heavy,?_⟩
  intro i hi d
  let A := H.erase i
  let light := univ.filter fun v => mix ν (P d) H v < b d/u
  let diff := fun e v => min (remaining ν P H e v) (cap e) -
    min (remaining ν P A e v) (cap e)
  have dec : ∀ e v, remaining ν P A e v + ν i * P e i v = remaining ν P H e v :=
    fun _ _ => sum_erase_add _ _ hi
  have non : ∀ e v, 0 ≤ diff e v := by
    intro e v
    apply sub_nonneg.mpr
    exact min_le_min_right _ (by linarith only [dec e v, mul_nonneg (h.pos i).le ((p e).nn i v)])
  have mh1 : mass ν H ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (h.pos j).le)).trans_eq h.total
  have charged : ν i * testMass (P d) light i ≤ c H - c A := by
    have eq : c H - c A = ∑ e, ∑ v, diff e v := by
      simp only [c, clippedLoad,diff,sum_sub_distrib]
    rw [eq]
    apply le_trans _ (single_le_sum (f := fun e => ∑ v, diff e v)
      (fun e _ => sum_nonneg fun v _ => non e v) (mem_univ d))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ light) fun v _ _ => non d v)
    unfold testMass
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have hlt : remaining ν P H d v / mass ν H < cap d := (mem_filter.mp hv).2
    have mpos : 0 < mass ν H := by linarith
    have le := ((div_lt_iff₀ mpos).mp hlt).le.trans
      (mul_le_of_le_one_right (div_pos (bp d) hu).le mh1)
    have le' : remaining ν P A d v ≤ cap d := by
      linarith only [le,dec d v,mul_nonneg (h.pos i).le ((p d).nn i v)]
    unfold diff
    rw [min_eq_left le, min_eq_left le']
    linarith only [dec d v]
  have best' := best A (mem_univ _)
  unfold score at best'
  have drop : mass ν A + ν i = mass ν H := sum_erase_add H ν hi
  apply le_of_mul_le_mul_left _ (h.pos i)
  change ν i * testMass (P d) light i ≤ _
  linarith only [charged, best', drop]

end DP
