module
public import Preserver.Prices

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {V E I : Type*} {G : Graph V E} {paths : I → List E}
  {F : I → V → ℝ} {cost : E → ℝ}

def Prices (G : Graph V E) (paths : I → List E) (F : I → V → ℝ) (cost : E → ℝ) :=
  (∀ e, 0 < cost e) ∧ ∀ i e, F i (G.head e) - F i (G.tail e) ≤ cost e ∧
      (F i (G.head e) - F i (G.tail e) = cost e ↔ e ∈ paths i)

theorem along (h : Prices G paths F cost) (i : I) {x y : V} {l : List E}
    (w : Walk G x y l) (incl : ∀ e ∈ l, e ∈ paths i) :
    F i x ≤ F i y ∧ ∀ t, F t y - F t x ≤ F i y - F i x := by
  induction w with
  | nil => simp
  | cons e w ih =>
    obtain ⟨le,sub⟩ := ih fun a ha => incl a (List.mem_cons_of_mem _ ha)
    have eq := (h.2 i e).2.mpr (incl e List.mem_cons_self)
    exact ⟨by linarith [h.1 e],fun t => by linarith only [sub t,(h.2 t e).1,eq]⟩

def Before (G : Graph V E) (paths : I → List E) (F : I → V → ℝ) (i : I) (a b : E) :=
  F i (G.head a) < F i (G.head b) ∧ ∀ t,
    F t (G.head b) - F t (G.head a) ≤ F i (G.head b) - F i (G.head a) ∧
    (b ∉ paths t → F t (G.head b) - F t (G.head a) < F i (G.head b) - F i (G.head a))

theorem earlier (h : Prices G paths F cost) (i : I) {x y : V} (w : Walk G x y (paths i))
    {a b : E} {l m r : List E} (eq : paths i = l ++ a :: (m ++ b :: r)) :
    Before G paths F i a b := by
  rw [eq] at w
  have mid := (split_arc (split_arc w).2).1
  have inc : ∀ e ∈ m, e ∈ paths i := by
    intro e he
    rw [eq]
    simp [he]
  obtain ⟨le,sub⟩ := along h i mid inc
  have be := (h.2 i b).2.mpr (by rw [eq];simp)
  refine ⟨by linarith only [le,be,h.1 b],?_⟩
  intro t
  have d := h.2 t b
  refine ⟨by linarith only [be,d.1,sub t],?_⟩
  intro ne
  linarith only [be, sub t, lt_of_le_of_ne d.1 (mt d.2.mp ne)]

theorem order_records (h : Prices G paths F cost) (i : I) {x y : V} (w : Walk G x y (paths i))
    {a b : E} (ha : a ∈ paths i) (hb : b ∈ paths i) (ne : G.head a ≠ G.head b) :
    Before G paths F i a b ∨ Before G paths F i b a := by
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp ha
  rw [eq] at hb
  rcases List.mem_append.mp hb with h1|h1
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h1
    right
    exact earlier h i w (l := s) (m := t) (r := v) (by simpa using eq)
  · rcases List.mem_cons.mp h1 with rfl|h1
    · exact (ne rfl).elim
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h1
    exact Or.inl (earlier h i w eq)

structure Records (I V : Type*) [LinearOrder I] where
  n : I → ℕ
  data : I → ℕ → V
  F : I → V → ℝ
  inj : ∀ i, Set.InjOn (data i) {k | k < n i}
  mono : ∀ t i a b, a ≤ b → b < n i →
    F t (data i b) - F t (data i a) ≤ F i (data i b) - F i (data i a)
  strict : ∀ t i a b, t < i → a < b → b < n i →
    F t (data i b) - F t (data i a) < F i (data i b) - F i (data i a)

variable [Fintype V] [Fintype E] {D : Finset (V × V)}

theorem record_system {d : Fin D.card → V × V} {paths : Fin D.card → List E} (ch : ∀ i, Chosen G (d i) (paths i))
    (U : Finset V) (ne : U.Nonempty) (R : ℝ) :
    ∃ r : Records ↥(retain R (heads G paths) U) ↥U,
      (∀ i, r.n i = (heads G paths i.val ∩ U).card) ∧
      ∀ i k, k < r.n i → (r.data i k).val ∈ heads G paths i.val := by
  obtain ⟨F,c,pos,hc⟩ := price_potentials G d paths ch
  have h : Prices G paths F c := ⟨pos,hc⟩
  let J := ↥(retain R (heads G paths) U)
  let L := fun i : J => heads G paths i.val ∩ U
  have cmp : ∀ (i : J), ∀ x ∈ L i, ∀ y ∈ L i, x ≠ y → F i.val x ≤ F i.val y →
      F i.val x < F i.val y ∧ ∀ t : J, F t.val y - F t.val x ≤ F i.val y - F i.val x ∧
      (t < i → F t.val y - F t.val x < F i.val y - F i.val x) := by
    intro i x hx y hy ne le
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    have am := owner_mem paths a
    have bm := owner_mem paths b
    rw [(mem_filter.mp ha).2] at am
    rw [(mem_filter.mp hb).2] at bm
    have w := (chosen_nonempty (ch i.val) am).1
    rcases order_records h i.val w am bm ne with ab|ba
    · refine ⟨ab.1, fun t => ⟨(ab.2 t.val).1,fun lt => (ab.2 t.val).2 ?_⟩⟩
      intro mem
      have m := owner_min paths b t.val mem
      rw [(mem_filter.mp hb).2] at m
      exact lt.not_ge m
    · exact (ba.1.not_ge le).elim
  let S := fun i : J => (L i).image (F i.val)
  have card : ∀ i, (S i).card = (L i).card := by
    intro i
    apply card_image_iff.mpr
    intro x hx y hy eq
    exact Classical.byContradiction fun ne => (cmp i x hx y hy ne eq.le).1.ne eq
  let M := fun i : J => (S i).orderEmbOfFin (card i)
  obtain ⟨v,hv⟩ := ne
  have sel : ∀ (i : J) (k : ℕ), ∃ w : ↥U, ∀ hk : k < (L i).card,
      w.val ∈ L i ∧ F i.val w.val = M i ⟨k,hk⟩ := by
    intro i k
    by_cases hk : k < (L i).card
    · obtain ⟨w,m,eq⟩ := mem_image.mp (orderEmbOfFin_mem (S i) (card i) ⟨k,hk⟩)
      exact ⟨⟨w,(mem_inter.mp m).2⟩,fun _ => ⟨m,eq⟩⟩
    · exact ⟨⟨v,hv⟩,fun he => (hk he).elim⟩
  choose data pick using sel
  have lt : ∀ (i : J) (a b : ℕ), a < b → b < (L i).card →
      F i.val (data i a).val < F i.val (data i b).val := by
    intro i a b hab hb
    rw [(pick i a (hab.trans hb)).2,(pick i b hb).2]
    exact (M i).strictMono (show (⟨a,hab.trans hb⟩ : Fin (L i).card) < ⟨b,hb⟩ from hab)
  have both (i : J) (a b : ℕ) (hab : a < b) (hb : b < (L i).card) :=
    (cmp i _ (pick i a (hab.trans hb)).1 _ (pick i b hb).1
      (fun eq => (lt i a b hab hb).ne (congrArg (F i.val) eq)) (lt i a b hab hb).le).2
  refine ⟨⟨fun i => (L i).card,data,fun i w => F i.val w.val,?_,?_,?_⟩,
    fun i => rfl,fun i k hk => (mem_inter.mp (pick i k hk).1).1⟩
  · intro i a ha b hb eq
    have fe := congrArg (fun w : ↥U => F i.val w.val) eq
    rcases lt_trichotomy a b with e|e|e
    · exact ((lt i a b e hb).ne fe).elim
    · exact e
    · exact ((lt i b a e ha).ne fe.symm).elim
  · intro t i a b hab hb
    rcases hab.eq_or_lt with rfl|l
    · simp
    · exact (both i a b l hb t).1
  · exact fun t i a b ti ab hb => (both i a b ab hb t).2 ti

end DP
