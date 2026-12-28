module
public import Preserver.Reduction

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {V E : Type*} {G : Graph V E} {x y : V} {l k : List E}

theorem walk_parts (w : Walk G x y (l ++ k)) :
    ∃ z, Walk G x z l ∧ Walk G z y k := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil _,w⟩
  | cons a l ih =>
    cases w with
    | cons _ t =>
      obtain ⟨z,u,v⟩ := ih t
      exact ⟨z,.cons _ u,v⟩

theorem split_arc {e : E} (w : Walk G x y (l ++ e :: k)) :
    Walk G x (G.tail e) l ∧ Walk G (G.head e) y k := by
  obtain ⟨z,a,b⟩ := walk_parts w
  cases b with
  | cons _ t => exact ⟨a,t⟩

variable [Fintype E]

theorem consecutive {a b : E} {r : List E}
    (h : Optimal G x y (l ++ a :: (k ++ b :: r))) :
    Optimal G (G.head a) (G.head b) (k ++ [b]) := by
  obtain ⟨p,t⟩ := split_arc h.1
  obtain ⟨m,s⟩ := split_arc t
  have pre : Walk G x (G.head a) (l ++ [a]) := append_walk p (.cons _ (.nil _))
  have mid : Walk G (G.head a) (G.head b) (k ++ [b]) := append_walk m (.cons _ (.nil _))
  exact subpath (by simpa using h) pre mid s

theorem comparable {a b : E} (o : Optimal G x y l) (ha : a ∈ l) (hb : b ∈ l)
    (ne : G.head a ≠ G.head b) :
    (∃ r, Optimal G (G.head a) (G.head b) (r ++ [b])) ∨
    (∃ r, Optimal G (G.head b) (G.head a) (r ++ [a])) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  rcases List.mem_append.mp hb with h|h
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
    right
    exact ⟨t,consecutive (l := s) (r := v) (by simpa using o)⟩
  · rcases List.mem_cons.mp h with rfl|h
    · exact (ne rfl).elim
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
    exact Or.inl ⟨s,consecutive o⟩

variable {D : Finset (V × V)} {paths : Fin D.card → List E} {d : Fin D.card → V × V}

def recordPairs (G : Graph V E) (paths : Fin D.card → List E) (U : Finset V)
    (i : Fin D.card) := U.offDiag.filter fun z =>
      ∃ e ∈ assigned paths i, ∃ r, Optimal G z.1 z.2 (r ++ [e.val])

theorem exclusive (U : Finset V) {z : V × V} {i j : Fin D.card}
    (a : z ∈ recordPairs G paths U i) (b : z ∈ recordPairs G paths U j) : i = j := by
  obtain ⟨e,he,r,hr⟩ := (mem_filter.mp a).2
  obtain ⟨f,hf,t,ht⟩ := (mem_filter.mp b).2
  have eq := congrArg List.getLast? (unique_walk hr ht)
  simp at eq
  subst f
  exact (mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2

theorem pair_cover (c : ∀ i, Chosen G (d i) (paths i)) (U : Finset V) (i : Fin D.card) :
    (heads G paths i ∩ U).offDiag ⊆ recordPairs G paths U i ∪
      (recordPairs G paths U i).image Prod.swap := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
  obtain ⟨ax,ux⟩ := mem_inter.mp hx
  obtain ⟨ay,uy⟩ := mem_inter.mp hy
  obtain ⟨a,ha,ea⟩ := mem_image.mp ax
  obtain ⟨b,hb,eb⟩ := mem_image.mp ay
  change G.head a.val = x at ea
  change G.head b.val = y at eb
  subst x y
  have mem : ∀ e ∈ assigned paths i, e.val ∈ paths i := by
    intro e he
    rw [← (mem_filter.mp he).2]
    exact owner_mem paths e
  have o := c i
  unfold Chosen at o
  split at o
  · rcases comparable o (mem a ha) (mem b hb) ne with ⟨r,t⟩|⟨r,t⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨ux,uy,ne⟩,b,hb,r,t⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(G.head b.val,G.head a.val),
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨uy,ux,Ne.symm ne⟩,a,ha,r,t⟩,rfl⟩)
  · have z := mem a ha
    simp [o] at z

theorem pairs_bound (c : ∀ i, Chosen G (d i) (paths i)) (U : Finset V) :
    ∑ i, (heads G paths i ∩ U).offDiag.card ≤ 2 * U.offDiag.card := by
  let P := recordPairs G paths U
  have dis : (↑(univ : Finset (Fin D.card)) : Set _).PairwiseDisjoint P := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ h k => ne (exclusive U h k)
  have sum : ∑ i, (P i).card ≤ U.offDiag.card := by
    rw [← card_biUnion dis]
    exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 sum)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have le := (card_le_card (pair_cover c U i)).trans (card_union_le _ _)
  rw [card_image_iff.mpr Prod.swap_injective.injOn] at le
  simpa [two_mul,P] using le

theorem square_count (c : ∀ i, Chosen G (d i) (paths i)) (U : Finset V) :
    ∑ i, (if 2 ≤ (heads G paths i ∩ U).card then ((heads G paths i ∩ U).card:ℝ)^2 else 0)
      ≤ 4 * (U.card:ℝ)^2 := by
  have aux : ∀ B : Finset V, (if 2 ≤ B.card then (B.card:ℝ)^2 else 0) ≤
      2 * (B.offDiag.card:ℝ) := by
    intro B
    split
    · rename_i h
      rw [offDiag_card, Nat.cast_sub (by nlinarith), Nat.cast_mul]
      have hh : (2:ℝ) ≤ B.card := by exact_mod_cast h
      nlinarith
    · positivity
  have ub : U.offDiag.card ≤ U.card^2 := by rw [offDiag_card,sq]; omega
  have le : (∑ i, ((heads G paths i ∩ U).offDiag.card:ℝ)) ≤ 2 * (U.card:ℝ)^2 := by
    exact_mod_cast (pairs_bound c U).trans (Nat.mul_le_mul_left 2 ub)
  apply (sum_le_sum (s := univ) fun i _ => aux (heads G paths i ∩ U)).trans
  rw [← mul_sum]
  linarith

end DP
