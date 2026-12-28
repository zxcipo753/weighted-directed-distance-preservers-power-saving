module
public import Preserver.Ownership

@[expose] public section

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {V E : Type*} {G : Graph V E} {x y : V} {l k : List E}

def Simple (G : Graph V E) (x : V) (l : List E) := (x :: l.map G.head).Nodup

theorem tails (w : Walk G x y l) {e : E} (he : e ∈ l) :
    G.tail e ∈ x :: l.map G.head := by
  induction w with
  | nil => simp at he
  | cons a w ih =>
    rcases List.mem_cons.mp he with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem simple_head (h : Simple G x l) : Set.InjOn G.head {e | e ∈ l} := by
  have aux (l : List E) (nd : (l.map G.head).Nodup) : Set.InjOn G.head {e | e ∈ l} := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.nodup_cons] at nd
      intro a ha b hb eq
      rcases List.mem_cons.mp ha with rfl|h1 <;> rcases List.mem_cons.mp hb with rfl|h2
      · rfl
      · exact (nd.1 (List.mem_map.mpr ⟨_,h2,eq.symm⟩)).elim
      · exact (nd.1 (List.mem_map.mpr ⟨_,h1,eq⟩)).elim
      · exact ih nd.2 h1 h2 eq
  exact aux l (List.nodup_cons.mp h).2

theorem walk_tail {e : E} (w : Walk G x y (e::l)) : Walk G (G.head e) y l := by
  cases w
  assumption

theorem same_arcs (w : Walk G x y l) (v : Walk G x y k)
    (sl : Simple G x l) (sk : Simple G x k) (eq : ∀ e, e ∈ l ↔ e ∈ k) : l = k := by
  induction w generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons e l => exact (List.not_mem_nil ((eq e).mpr List.mem_cons_self)).elim
  | @cons e l y w ih =>
    have h := (eq e).mp List.mem_cons_self
    cases k with
    | nil => simp at h
    | cons a t =>
      have vt := walk_tail v
      have same : e = a := by
        rcases List.mem_cons.mp h with hh|hh
        · exact hh
        · exact ((List.nodup_cons.mp sk).1 (tails vt hh)).elim
      subst a
      have n1 := List.Nodup.of_map G.head (List.nodup_cons.mp sl).2
      have n2 := List.Nodup.of_map G.head (List.nodup_cons.mp sk).2
      congr 1
      apply ih vt (List.nodup_cons.mp sl).2 (List.nodup_cons.mp sk).2
      intro d
      by_cases hd : d = e
      · subst d
        simp [(List.nodup_cons.mp n1).1,(List.nodup_cons.mp n2).1]
      · simpa [hd] using eq d

theorem cost_nonneg (G : Graph V E) (l : List E) : 0 ≤ lengthOf G l := by
  induction l with
  | nil => simp [lengthOf]
  | cons a l ih =>
    simp only [lengthOf,List.map_cons,List.sum_cons]
    exact add_nonneg (G.nonneg a) ih

theorem after_visit (w : Walk G x y l) (sl : Simple G x l) {z : V}
    (mem : z ∈ x :: l.map G.head) :
    ∃ t, Walk G z y t ∧ Simple G z t ∧ lengthOf G t ≤ lengthOf G l ∧ t.length ≤ l.length := by
  induction w with
  | nil a =>
    simp at mem
    subst z
    exact ⟨[],.nil _,sl,le_rfl,le_rfl⟩
  | cons e w ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · exact ⟨_,.cons e w,sl,le_rfl,le_rfl⟩
    obtain ⟨t,wt,st,ht,lt⟩ := ih (List.nodup_cons.mp sl).2 hm
    refine ⟨t,wt,st,ht.trans ?_,Nat.le_succ_of_le lt⟩
    simp [lengthOf,G.nonneg]

theorem simplify_walk (w : Walk G x y l) :
    ∃ t, Walk G x y t ∧ Simple G x t ∧ lengthOf G t ≤ lengthOf G l ∧
      t.length ≤ l.length ∧ (t.length = l.length → t = l) := by
  induction w with
  | nil a => exact ⟨[],.nil _,by simp [Simple],le_rfl,le_rfl,fun _ => rfl⟩
  | @cons e l y w ih =>
    obtain ⟨t,wt,st,ht,lt,et⟩ := ih
    by_cases hz : G.tail e ∈ G.head e :: t.map G.head
    · obtain ⟨r,wr,sr,hr,lr⟩ := after_visit wt st hz
      refine ⟨r,wr,sr,hr.trans (ht.trans ?_),Nat.le_succ_of_le (lr.trans lt),?_⟩
      · simp [lengthOf,G.nonneg]
      · simp only [List.length_cons]
        omega
    · refine ⟨e::t,.cons e wt,List.nodup_cons.mpr ⟨hz,st⟩,?_,Nat.succ_le_succ lt,?_⟩
      · simp only [lengthOf,List.map_cons,List.sum_cons]
        exact add_le_add le_rfl ht
      · intro he
        rw [et (Nat.succ.inj he)]

def pool (E : Type*) [Fintype E] : ℕ → Finset (List E)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun e => (pool E n).image (List.cons e))

variable [Fintype E]

theorem pool_mem {n : ℕ} (hl : l.length ≤ n) : l ∈ pool E n := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.le_zero,List.length_eq_zero_iff] at hl
    simp [hl,pool]
  | succ n ih =>
    rw [pool]
    cases l with
    | nil => simp
    | cons e t =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨e,mem_univ _,mem_image_of_mem _
        (ih (Nat.le_of_succ_le_succ hl))⟩)

def number (E : Type*) [Fintype E] (e : E) : ℕ := (Fintype.equivFin E e).val
def bits (l : List E) := ((l.map (number E)).map (fun i => (2:ℕ)^i)).sum
def rank (G : Graph V E) (l : List E) : ℝ ×ₗ ℕ ×ₗ ℕ :=
  toLex (lengthOf G l,toLex (l.length,bits l))

theorem binary_decode (sl : Simple G x l) (e : E) :
    number E e ∈ (bits l).bitIndices ↔ e ∈ l := by
  have inj : Function.Injective (number E) :=
    fun _ _ h => (Fintype.equivFin E).injective (Fin.ext h)
  have nd := List.Nodup.map inj (List.Nodup.of_map G.head (List.nodup_cons.mp sl).2)
  let S := (l.map (number E)).toFinset
  have perm : (l.map (number E)).Perm (S.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup nd (sort_nodup _ _)).mpr (by simp [S])
  unfold bits
  rw [(perm.map (fun i => (2:ℕ)^i)).sum_eq, Nat.bitIndices_sum_map_two_pow (sortedLT_sort S),
    mem_sort,List.mem_toFinset]
  exact List.mem_map_of_injective inj

def Optimal (G : Graph V E) (x y : V) (l : List E) :=
  Walk G x y l ∧ ∀ t, Walk G x y t → rank G l ≤ rank G t

theorem optimal_simple (o : Optimal G x y l) : Simple G x l := by
  obtain ⟨t,wt,st,ht,lt,et⟩ := simplify_walk o.1
  have he := o.2 t wt
  simp only [rank,Prod.Lex.toLex_le_toLex] at he
  have eq : t.length = l.length := by
    rcases he with h|⟨_,h|h⟩
    · linarith
    · omega
    · exact h.1.symm
  rwa [et eq] at st

theorem unique_walk (o : Optimal G x y l) (v : Optimal G x y k) : l = k := by
  have he := le_antisymm (o.2 _ v.1) (v.2 _ o.1)
  simp only [rank,toLex_inj,Prod.mk.injEq] at he
  have a := optimal_simple o
  have b := optimal_simple v
  refine same_arcs o.1 v.1 a b fun e => ?_
  rw [← binary_decode a,← binary_decode b,he.2.2]

variable [Fintype V]

theorem choose_path (w : Walk G x y l) : ∃ k, Optimal G x y k := by
  let S := (pool E (Fintype.card V)).filter fun t => Walk G x y t
  have incl : ∀ t, Walk G x y t → Simple G x t → t ∈ S := by
    intro t wt st
    have h := List.Nodup.length_le_card (List.nodup_cons.mp st).2
    rw [List.length_map] at h
    exact mem_filter.mpr ⟨pool_mem h,wt⟩
  obtain ⟨t,wt,st,_⟩ := simplify_walk w
  obtain ⟨k,hk,minimal⟩ := exists_min_image S (rank G) ⟨t,incl t wt st⟩
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  intro r wr
  obtain ⟨a,wa,sa,ha,la,ea⟩ := simplify_walk wr
  refine (minimal _ (incl a wa sa)).trans ?_
  rcases ha.eq_or_lt with he|he
  · rcases la.eq_or_lt with hl|hl
    · rw [ea hl]
    · exact Prod.Lex.le_iff.mpr (.inr ⟨he,Prod.Lex.le_iff.mpr (.inl hl)⟩)
  · exact Prod.Lex.le_iff.mpr (.inl he)

end DP
