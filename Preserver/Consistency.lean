module
public import Preserver.Paths

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {V E : Type*} {G : Graph V E} {x y z : V} {l k : List E}

theorem append_walk (a : Walk G x y l) (b : Walk G y z k) : Walk G x z (l++k) := by
  induction a with
  | nil => exact b
  | cons e w ih => exact .cons e (ih b)

variable [Fintype E]

theorem rank_append (G : Graph V E) (a b l k : List E) :
    rank G (a ++ l ++ b) ≤ rank G (a ++ k ++ b) ↔ rank G l ≤ rank G k := by
  simp only [rank,Prod.Lex.toLex_le_toLex,lengthOf,bits,List.map_append,List.sum_append,
    List.length_append,add_le_add_iff_left,add_le_add_iff_right,
    add_lt_add_iff_left,add_lt_add_iff_right,add_left_cancel_iff,add_right_cancel_iff]

theorem subpath {w : V} {a b : List E} (o : Optimal G w z (a++l++b))
    (p : Walk G w x a) (m : Walk G x y l) (s : Walk G y z b) : Optimal G x y l :=
  ⟨m,fun t h => (rank_append G a b l t).mp (o.2 _ (append_walk (append_walk p h) s))⟩

def Chosen (G : Graph V E) (d : V × V) (l : List E) :=
  if ∃ k, Walk G d.1 d.2 k then Optimal G d.1 d.2 l else l = []

theorem chosen_simple {d : V × V} (c : Chosen G d l) : Simple G d.1 l := by
  unfold Chosen at c
  split at c
  · exact optimal_simple c
  · simp [c,Simple]

variable [Fintype V]
def demand (D : Finset (V × V)) (i : Fin D.card) : V × V :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm i : ↥D).val

omit [Fintype V] in
theorem demand_onto (D : Finset (V × V)) {d : V × V} (hd : d ∈ D) :
    ∃ i, demand D i = d := by
  let e : ↥D ≃ Fin D.card := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  refine ⟨e ⟨d,hd⟩,?_⟩
  change (e.symm (e ⟨d,hd⟩)).val = d
  rw [e.symm_apply_apply]

theorem chosen_family (G : Graph V E) (D : Finset (V × V)) :
    ∃ paths : Fin D.card → List E, ∀ i, Chosen G (demand D i) (paths i) := by
  have hz : ∀ d : V × V, ∃ l, Chosen G d l := by
    intro d
    unfold Chosen
    split
    · rename_i h
      obtain ⟨l,w⟩ := h
      exact choose_path w
    · exact ⟨[],rfl⟩
  choose path h using hz
  exact ⟨fun i => path (demand D i), fun i => h _⟩

omit [Fintype V] in
theorem chosen_reaches {D : Finset (V × V)} {paths : Fin D.card → List E}
    (c : ∀ i, Chosen G (demand D i) (paths i)) :
    ∀ d ∈ D, ∀ t, Walk G d.1 d.2 t →
      ∃ i, Walk G d.1 d.2 (paths i) ∧ lengthOf G (paths i) ≤ lengthOf G t := by
  intro d hd t wt
  obtain ⟨i,eq⟩ := demand_onto D hd
  have h := c i
  rw [eq,Chosen,ite_eq_left (show ∃ k, Walk G d.1 d.2 k from ⟨t,wt⟩)] at h
  refine ⟨i,h.1,?_⟩
  have m := Prod.Lex.le_iff.mp (h.2 t wt)
  exact m.elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)

end DP
