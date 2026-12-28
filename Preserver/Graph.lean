module
public import Preserver.Core

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP

structure Graph (V E : Type*) where
  tail : E → V
  head : E → V
  w : E → ℝ
  nonneg : ∀ e, 0 ≤ w e

variable {V E : Type*} (G : Graph V E)

inductive Walk (G : Graph V E) : V → V → List E → Prop where
  | nil (x : V) : Walk G x x []
  | cons (e : E) {l : List E} {y : V} :
      Walk G (G.head e) y l → Walk G (G.tail e) y (e::l)

def lengthOf (l : List E) : ℝ := (l.map G.w).sum
def distance (T : Finset E) (x y : V) : ENNReal :=
  sInf {r | ∃ l, Walk G x y l ∧ (∀ e ∈ l, e ∈ T) ∧ ENNReal.ofReal (lengthOf G l) = r}

theorem distance_anti {T U : Finset E} (sub : T ⊆ U) (x y : V) :
    distance G U x y ≤ distance G T x y := by
  apply sInf_le_sInf
  rintro _ ⟨l,w,m,rfl⟩
  exact ⟨l,w,fun e he => sub (m e he),rfl⟩

theorem distance_unreachable (T : Finset E) (x y : V) (h : ∀ l, ¬ Walk G x y l) :
    distance G T x y = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨l,w,_⟩
  exact (h l w).elim

variable [Fintype E]
def Preserves (D : Finset (V × V)) (T : Finset E) :=
  ∀ z ∈ D, distance G T z.1 z.2 = distance G univ z.1 z.2

def Admits (D : Finset (V × V)) (bound : ℝ) :=
  ∃ T, Preserves G D T ∧ (T.card:ℝ) ≤ bound

def Roundtrip (D : Finset (Sym2 V)) (T : Finset E) :=
  ∀ x y, s(x,y) ∈ D → distance G T x y + distance G T y x =
    distance G univ x y + distance G univ y x

theorem preserves_larger {D : Finset (V × V)} {T U : Finset E}
    (h : Preserves G D T) (sub : T ⊆ U) : Preserves G D U := by
  intro z hz
  exact le_antisymm ((distance_anti G sub _ _).trans_eq (h z hz))
    (distance_anti G (subset_univ U) _ _)

theorem union_roundtrip (D : Finset (Sym2 V)) (b : ℝ)
    (bound : ∀ P : Finset (V × V), P.card = D.card → Admits G P b) :
    ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ 2*b := by
  have rep : ∀ z : Sym2 V, ∃ p : V × V, s(p.1,p.2) = z :=
    Sym2.ind fun x y => ⟨(x,y),rfl⟩
  choose orient eq using rep
  have inj : Function.Injective orient := by
    intro a b he
    exact (eq a).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) he).trans (eq b))
  let P := D.image orient
  have cp : P.card = D.card := card_image_iff.mpr inj.injOn
  obtain ⟨T,ht,bt⟩ := bound P cp
  obtain ⟨U,hu,bu⟩ := bound (P.image Prod.swap)
    ((card_image_iff.mpr Prod.swap_injective.injOn).trans cp)
  refine ⟨T ∪ U, ?_, ?_⟩
  · intro x y h
    have hz : orient s(x,y) ∈ P := mem_image_of_mem orient h
    have a := preserves_larger G ht (subset_union_left (s₂ := U)) _ hz
    have c := preserves_larger G hu (subset_union_right (s₁ := T)) _
      (mem_image_of_mem Prod.swap hz)
    simp only [Prod.fst_swap, Prod.snd_swap] at c
    rcases Sym2.eq_iff.mp (eq s(x,y)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at a c
      rw [a,c]
    · rw [h1,h2] at a c
      rw [a,c]
  · have bc : ((T ∪ U).card:ℝ) ≤ T.card + (U.card:ℝ) := by exact_mod_cast card_union_le T U
    linarith

variable [Fintype V]

theorem quadratic : ∃ T : Finset E, (T.card ≤ Fintype.card V ^ 2) ∧
    ∀ x y, distance G T x y = distance G univ x y := by
  let ends := fun e => (G.tail e, G.head e)
  let pairs := univ.image ends
  have pick : ∀ p : ↥pairs, ∃ e : E, ends e = p.val ∧
      ∀ d, ends d = p.val → G.w e ≤ G.w d := by
    rintro ⟨p,hp⟩
    obtain ⟨d,_,ed⟩ := mem_image.mp hp
    let S := univ.filter fun e => ends e = p
    obtain ⟨e,he,low⟩ := exists_min_image S G.w
      ⟨d,mem_filter.mpr ⟨mem_univ _,ed⟩⟩
    exact ⟨e,(mem_filter.mp he).2,fun a h => low a (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose best hb using pick
  let T := univ.image best
  refine ⟨T,?_,?_⟩
  · calc
      _ ≤ (univ : Finset ↥pairs).card := card_image_le
      _ = pairs.card := by simp
      _ ≤ Fintype.card (V × V) := card_le_univ _
      _ = _ := by rw [Fintype.card_prod, sq]
  have replace : ∀ {x y l}, Walk G x y l →
      ∃ k, Walk G x y k ∧ (∀ e ∈ k, e ∈ T) ∧ lengthOf G k ≤ lengthOf G l := by
    intro x y l w
    induction w with
    | nil x => exact ⟨[],.nil _,by simp,le_rfl⟩
    | cons e w ih =>
      obtain ⟨k,hk,ht,le⟩ := ih
      let p : ↥pairs := ⟨ends e, mem_image_of_mem ends (mem_univ _)⟩
      have eq : ends (best p) = ends e := (hb p).1
      have src : G.tail (best p) = G.tail e := congrArg Prod.fst eq
      have dst : G.head (best p) = G.head e := congrArg Prod.snd eq
      refine ⟨best p :: k,?_,?_,?_⟩
      · rw [← src]
        exact .cons _ (dst.symm ▸ hk)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact mem_image_of_mem best (mem_univ _)
        · exact ht a ha
      · simp only [lengthOf, List.map_cons, List.sum_cons]
        exact add_le_add ((hb p).2 e rfl) le
  intro x y
  refine le_antisymm ?_ (distance_anti G (subset_univ T) x y)
  apply le_sInf
  rintro _ ⟨l,w,_,rfl⟩
  obtain ⟨k,wk,mk,le⟩ := replace w
  exact (sInf_le (s := {r | ∃ l, Walk G x y l ∧ (∀ e ∈ l, e ∈ T) ∧
    ENNReal.ofReal (lengthOf G l) = r}) ⟨k,wk,mk,rfl⟩).trans (ENNReal.ofReal_le_ofReal le)

def inRange (n p : ℕ) :=
  (n:ℝ) ^ ((1:ℝ)/2) ≤ p ∧ (p:ℝ) ≤ (n:ℝ) ^ ((3:ℝ)/2)

def budget (ε : ℝ) (n p : ℕ) := (n:ℝ) ^ (1-ε) * Real.sqrt p

theorem roundtrip (ε : ℝ) (D : Finset (Sym2 V))
    (h : ∀ P : Finset (V × V), P.card = D.card →
      Admits G P (((3:ℕ):ℝ) * budget ε (Fintype.card V) D.card)) :
    ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget ε (Fintype.card V) D.card := by
  simp only [Nat.cast_ofNat] at h ⊢
  rw [show (6:ℝ) = 2 * 3 by norm_num, mul_assoc]
  exact union_roundtrip G D _ h

end DP
