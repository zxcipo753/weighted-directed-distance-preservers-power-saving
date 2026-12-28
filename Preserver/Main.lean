module
public import Preserver.Contradiction

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V E : Type*} [Fintype I] [Fintype V] [Fintype E] [LinearOrder I]

omit [Fintype V] in
theorem frequency_eq {R : ℝ} {L : I → Finset V} {U : Finset V}
    (r : Records ↥(retain R L U) ↥U)
    (len : ∀ i, r.n i = (L i.val ∩ U).card)
    (mem : ∀ i k, k < r.n i → (r.data i k).val ∈ L i.val)
    (i : ↥(retain R L U)) (B : Finset ↥U) :
    proportion r i B = fraction R L U (B.map (incl U)) i := by
  let S := (range (r.n i)).image (r.data i)
  have inc : S.map (incl U) ⊆ L i.val ∩ U := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    exact mem_inter.mpr ⟨mem i k (mem_range.mp hk),(r.data i k).property⟩
  have card : S.card = (L i.val ∩ U).card := by
    unfold S
    rw [card_image_iff.mpr (fun a ha b hb => r.inj i (mem_range.mp ha) (mem_range.mp hb)),
      card_range,len]
  have whole : S.map (incl U) = L i.val ∩ U := eq_of_subset_of_card_le inc
    (by rw [card_map,card])
  have eq : (B ∩ S).map (incl U) = L i.val ∩ B.map (incl U) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      obtain ⟨b,s⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_inter.mp (inc (mem_map.mpr ⟨w,s,rfl⟩))).1,
        mem_map.mpr ⟨w,b,rfl⟩⟩
    · intro hv
      obtain ⟨l,b⟩ := mem_inter.mp hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp b
      have s : incl U w ∈ S.map (incl U) := by rw [whole]; exact mem_inter.mpr ⟨l,w.property⟩
      obtain ⟨z,hz,eqz⟩ := mem_map.mp s
      exact mem_map.mpr ⟨w,mem_inter.mpr ⟨hw,(incl U).injective eqz ▸ hz⟩,rfl⟩
  unfold proportion fraction
  rw [← eq,card_map,← len]
  unfold S
  congr!

omit [Fintype V] in
theorem lift_estimates {n p : ℕ} {U : Finset V} {L : I → Finset V} (g : Regular n p L U)
    (r : Records ↥(retain (radius n) L U) ↥U)
    (len : ∀ i, r.n i = (L i.val ∩ U).card)
    (mem : ∀ i k, k < r.n i → (r.data i k).val ∈ L i.val) :
    Estimates n U.card r (dist p delta (radius n) L U) := by
  obtain ⟨_,law,atom,rest⟩ := g
  have sb : ∀ B : Finset ↥U, B.map (incl U) ⊆ U := by
    intro B v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact w.property
  refine ⟨law,fun i => (atom i).1,fun i => (atom i).2,?_,?_,?_⟩
  · intro i
    rw [len]
    exact (mem_filter.mp i.property).2
  · intro B
    have d := (rest _ (sb B)).2
    rw [card_map] at d
    simp only [frequency_eq r len mem]
    exact d
  · intro B A
    have m := (rest _ (sb B)).1 A
    rw [card_map] at m
    simp only [frequency_eq r len mem]
    exact m

theorem proposition_three (G : Graph V E) (D : Finset (V × V)) (d : Fin D.card → V × V) :
    extremalFor G D d := by
  by_contra bad
  obtain ⟨th,_,paths,ch,U,g⟩ := obstruction bad
  have hu := g.1
  obtain ⟨r,len,mem⟩ := record_system ch U hu (radius (Fintype.card V))
  exact contradiction th (by exact_mod_cast card_pos.mpr hu : (0:ℝ) < U.card)
    (by rw [Fintype.card_coe]) (lift_estimates g r len mem)

theorem extremal_owned (G : Graph V E) (D : Finset (V × V)) : extremal G D :=
  proposition_three G D (demand D)

universe u v

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (V × V)), 1 ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        (n₀ ≤ Fintype.card V → Admits G D (((3:ℕ):ℝ) * budget ε (Fintype.card V) D.card)) ∧
        Admits G D (C * budget ε (Fintype.card V) D.card) :=
  main_from_extremal extremal_owned

theorem corollary_two :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (Sym2 V)), n₀ ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget ε (Fintype.card V) D.card :=
  roundtrip_from_extremal extremal_owned

end DP
