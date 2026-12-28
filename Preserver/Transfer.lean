module
public import Preserver.Condition

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I T V : Type*} [Fintype I] [Fintype T] [Fintype V]
  [LinearOrder I] [LinearOrder T]
  {q : I → ℝ} {μ : T → ℝ} {u : ℝ} {n : ℕ}
  {r : Records I V} {a : Records T V}

structure Estimates (n : ℕ) (u : ℝ) (r : Records I V) (q : I → ℝ) : Prop where
  law : Law q
  low : ∀ i, 1 / (n:ℝ)^4 ≤ q i
  high : ∀ i, q i < scaleS
  size : ∀ i, radius n ≤ (r.n i:ℝ)
  dev : ∀ B, ∑ i, q i * |proportion r i B - B.card / u| ≤ scaleS^8
  mom : ∀ (B : Finset V) (A : Finset I),
    ∑ i ∈ A, q i * proportion r i B ^ (2+delta) ≤
      (1+delta)*((B.card:ℝ)/u)^(2-2*delta) +
      (∑ i ∈ A, q i) * (radius n)^(-(2+delta))

structure Transfer (q : I → ℝ) (μ : T → ℝ) (r : Records I V) (a : Records T V)
    (e : T ↪ I) (m : ℝ) : Prop where
  law : Law μ
  heavy : scaleS ≤ m
  upper : m ≤ 1
  matchMass : ∀ i, q (e i) = m * μ i
  matchSize : ∀ i, a.n i = r.n (e i)
  matchFreq : ∀ i B, proportion a i B = proportion r (e i) B

variable {m : ℝ} {e : T ↪ I}

omit [Fintype V] in
theorem transferred_dev (z : Estimates n u r q) (tr : Transfer q μ r a e m)
    (B : Finset V) : ∑ i, μ i * |proportion a i B - B.card / u| ≤ scaleS^7 := by
  apply le_of_mul_le_mul_left _ scaleS_bound.1
  have sm := (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
    (fun j _ _ => mul_nonneg (z.law.pos j).le
      (abs_nonneg (proportion r j B - B.card / u)))).trans (z.dev B)
  rw [sum_map] at sm
  rw [show scaleS^8 = scaleS * scaleS^7 by ring] at sm
  simp only [tr.matchMass, mul_assoc,← mul_sum] at sm
  simp only [tr.matchFreq]
  exact (mul_le_mul_of_nonneg_right tr.heavy
    (sum_nonneg fun i _ => mul_nonneg (tr.law.pos i).le (abs_nonneg _))).trans sm

omit [Fintype V] in
theorem transferred_mom (z : Estimates n u r q) (tr : Transfer q μ r a e m)
    (hu : 0 < u) (A : Finset T) (B : Finset V) :
    scaleS * (∑ i ∈ A, μ i * proportion a i B ^ (2+delta)) ≤
      (1+delta)*((B.card:ℝ)/u)^(2-2*delta) +
      scaleS * (∑ i ∈ A, μ i) * (radius n)^(-(2+delta)) := by
  let X := ∑ i ∈ A, μ i * proportion r (e i) B ^ (2+delta)
  let Y := (∑ i ∈ A, μ i) * (radius n)^(-(2+delta))
  let C := (1+delta)*((B.card:ℝ)/u)^(2-2*delta)
  have h := z.mom B (A.map e)
  simp only [sum_map,tr.matchMass,mul_assoc,← mul_sum] at h
  change m * X ≤ C + m * Y at h
  have pos : 0 ≤ C := by
    have := delta_range.1
    unfold C
    positivity
  simp only [tr.matchFreq,mul_assoc]
  change scaleS * X ≤ C + scaleS * Y
  rcases le_total X Y with b|b
  · linarith only [pos,mul_le_mul_of_nonneg_left b scaleS_bound.1.le]
  · linarith only [h,mul_le_mul_of_nonneg_right tr.heavy (sub_nonneg.mpr b)]

omit [Fintype V] in
theorem transferred_atoms (hn : n ≠ 0) (z : Estimates n u r q) (tr : Transfer q μ r a e m) :
    (∀ i, 1 / μ i ≤ 2^depth n) ∧ ∃ i j : T, i < j := by
  have lt : ∀ i, μ i < 1 := by
    intro i
    have mm := (z.high (e i)).trans_le tr.heavy
    rw [tr.matchMass] at mm
    exact lt_of_mul_lt_mul_left (by simpa using mm : m * μ i < m * 1)
      (scaleS_bound.1.le.trans tr.heavy)
  constructor
  · intro i
    have p := tr.law.pos i
    have l := z.low (e i)
    rw [tr.matchMass] at l
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := l.trans (mul_le_of_le_one_left p.le tr.upper)
    rw [div_le_iff₀ (by positivity)] at h
    exact (div_le_iff₀ p).mpr (by
      linarith only [h,mul_le_mul_of_nonneg_right (depth_bound n) p.le])
  · have ne : (univ : Finset T).Nonempty := by
      by_contra! h
      have t := tr.law.total
      rw [h,sum_empty] at t
      norm_num at t
    obtain ⟨i,_⟩ := ne
    by_contra! le
    have eq : ∀ j, j = i := fun j => le_antisymm (le i j) (le j i)
    have val : ∑ j, μ j = μ i := sum_eq_single i
      (fun j _ ne => (ne (eq j)).elim) (by simp)
    exact (lt i).ne (val.symm.trans tr.law.total)

theorem transferred_escape (th : threshold n) (hu : 0 < u) (size : (Fintype.card V:ℝ) = u)
    (z : Estimates n u r q) (tr : Transfer q μ r a e m)
    (surv : ∀ (s : Slot (depth n)) i, testMass (slotLaw a s)
      (univ.filter fun v => load μ (slotLaw a s) v < duration s/u) i ≤ 1/2)
    (d : Fin 4) (b : Bool) : SideConditions μ (depth n) (rowData a d b) := by
  have sz : ∀ i, radius n ≤ (a.n i:ℝ) := by
    intro i
    rw [tr.matchSize]
    exact z.size _
  intro j hj t ht
  have p := row_law th sz d b j t hj ht
  have du : delta ≤ 1/16 := by
    exact (pow_le_pow_left₀ scaleS_bound.1.le scaleS_bound.2 24).trans (by norm_num)
  refine ⟨p.1,escape tr.law p.1 j rfl scaleS_bound.1 delta_range.1.le du
    (enough th hj) hu size (fun B i => proportion a i B) ?_ p.2
    (surv (d,b,⟨j,Nat.lt_succ_of_le hj⟩,⟨t,ht⟩)) (transferred_dev z tr) (transferred_mom z tr hu)⟩
  intro B i
  unfold proportion
  positivity

end DP
