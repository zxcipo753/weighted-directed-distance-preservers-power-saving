module
public import Preserver.Budget

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V E : Type*} [Fintype I] [Fintype V] [Fintype E]
  (G : Graph V E)

def covered (paths : I → List E) : Finset E := univ.biUnion fun i => (paths i).toFinset

def uses (paths : I → List E) (e : E) := univ.filter fun i => e ∈ paths i

variable [LinearOrder I]

def owner (paths : I → List E) (e : ↥(covered paths)) : I :=
  (uses paths e).min' (by
    obtain ⟨i,_,he⟩ := mem_biUnion.mp e.property
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp he⟩⟩)

omit [Fintype E] in
theorem owner_mem (paths : I → List E) (e : ↥(covered paths)) : e.val ∈ paths (owner paths e) :=
  (mem_filter.mp (min'_mem (uses paths e) _)).2

omit [Fintype E] in
theorem owner_min (paths : I → List E) (e : ↥(covered paths)) (i : I)
    (he : e.val ∈ paths i) : owner paths e ≤ i :=
  min'_le (uses paths e) i (mem_filter.mpr ⟨mem_univ _,he⟩)

def assigned (paths : I → List E) (i : I) :=
  univ.filter fun e : ↥(covered paths) => owner paths e = i

def heads (paths : I → List E) (i : I) :=
  (assigned paths i).image fun e => G.head e.val

omit [Fintype V] [Fintype E] in
theorem count_heads (paths : I → List E)
    (simple : ∀ i, Set.InjOn G.head {e | e ∈ paths i}) :
    ∑ i, (heads G paths i).card = (covered paths).card := by
  have h : ∀ i, (heads G paths i).card = (assigned paths i).card := by
    intro i
    apply card_image_iff.mpr
    intro e he d hd eq
    have o : ∀ a ∈ assigned paths i, a.val ∈ paths i := by
      intro a ha
      have own := (mem_filter.mp ha).2
      rw [← own]
      exact owner_mem paths a
    exact Subtype.ext (simple i (o e he) (o d hd) eq)
  simp_rw [h]
  have eq : ∑ i, (assigned paths i).card = (univ : Finset ↥(covered paths)).card := by
    simp only [assigned, card_filter]
    rw [sum_comm]
    simp
  simpa using eq

omit [Fintype V] [LinearOrder I] in
theorem union_preserves (D : Finset (V × V)) (paths : I → List E)
    (reach : ∀ z ∈ D, ∀ l, Walk G z.1 z.2 l →
      ∃ i, Walk G z.1 z.2 (paths i) ∧ lengthOf G (paths i) ≤ lengthOf G l) :
    Preserves G D (covered paths) := by
  intro z hz
  refine le_antisymm ?_ (distance_anti G (subset_univ _) _ _)
  apply le_sInf
  rintro _ ⟨l,w,_,rfl⟩
  obtain ⟨i,wi,le⟩ := reach z hz l w
  have kept : ∀ e ∈ paths i, e ∈ covered paths := fun e he =>
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr he⟩
  exact le_trans (b := ENNReal.ofReal (lengthOf G (paths i)))
    (sInf_le ⟨paths i,wi,kept,rfl⟩) (ENNReal.ofReal_le_ofReal le)

theorem from_owned_extremal (D : Finset (V × V)) (paths : I → List E)
    (count : Fintype.card I = D.card) (hn : 1 ≤ Fintype.card V)
    (range : inRange (Fintype.card V) D.card)
    (simple : ∀ i, Set.InjOn G.head {e | e ∈ paths i})
    (reach : ∀ z ∈ D, ∀ l, Walk G z.1 z.2 l →
      ∃ i, Walk G z.1 z.2 (paths i) ∧ lengthOf G (paths i) ≤ lengthOf G l)
    {δ : ℝ} (dd : 0 ≤ δ) (du : δ ≤ 1)
    (ext : ∑ i, weight D.card δ (Fintype.card V) (heads G paths i).card <
      ((Fintype.card V:ℝ) / Real.sqrt D.card)^δ * (Fintype.card V:ℝ)^(-δ/8)) :
    Admits G D (((3:ℕ):ℝ) * budget (δ/24) (Fintype.card V) D.card) := by
  simp only [Nat.cast_ofNat]
  have np : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hp := (Real.rpow_pos_of_pos np _).trans_le range.1
  refine ⟨covered paths, union_preserves G D paths reach, ?_⟩
  rw [← count_heads G paths simple, Nat.cast_sum]
  exact budget_from_extremal (fun i => (heads G paths i).card) hn (by exact_mod_cast hp)
    count range dd du ext

theorem all_orders (D : Finset (V × V)) {ε : ℝ} (eps : ε ≤ 1) (n₀ : ℕ)
    (hn : 1 ≤ Fintype.card V) (range : inRange (Fintype.card V) D.card)
    (large : n₀ ≤ Fintype.card V → Admits G D (((3:ℕ):ℝ) * budget ε (Fintype.card V) D.card)) :
    Admits G D ((((3:ℕ):ℝ) + (n₀:ℝ)^2) * budget ε (Fintype.card V) D.card) := by
  simp only [Nat.cast_ofNat] at large ⊢
  have n1 : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have p1 := (Real.one_le_rpow n1 (by norm_num : (0:ℝ) ≤ 1/2)).trans range.1
  have b1 : 1 ≤ budget ε (Fintype.card V) D.card := by
    unfold budget
    rw [Real.sqrt_eq_rpow]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow n1 (sub_nonneg.mpr eps))
      (Real.one_le_rpow p1 (by norm_num))
  rcases le_total n₀ (Fintype.card V) with h|h
  · obtain ⟨T,t,b⟩ := large h
    exact ⟨T,t,b.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))⟩
  obtain ⟨T,t,eq⟩ := quadratic G
  refine ⟨T,fun z _ => eq _ _,?_⟩
  have c : (T.card:ℝ) ≤ (n₀:ℝ)^2 := by
    exact_mod_cast t.trans (Nat.pow_le_pow_left h 2)
  exact c.trans ((show (n₀:ℝ)^2 ≤ 3 + (n₀:ℝ)^2 by linarith).trans
    (le_mul_of_one_le_right (by positivity) b1))

end DP
