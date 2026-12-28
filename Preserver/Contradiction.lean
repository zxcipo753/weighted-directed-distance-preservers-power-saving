module
public import Preserver.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V] [LinearOrder I]
  {q : I → ℝ} {u : ℝ} {n : ℕ} {r : Records I V}

omit [Fintype V] in
theorem condition_twice (h : Law q) (r : Records I V)
    {S : Finset I} (s : 2*scaleS ≤ mass q S)
    {H : Finset ↥S} (k : 7/8 ≤ mass (cond q S) H) :
    Transfer q (cond (cond q S) H) r (restrict (restrict r S) H)
      ((incl H).trans (incl S)) (mass q S * mass (cond q S) H) := by
  have a : 0 < mass q S := by linarith [scaleS_bound.1]
  have b : 0 < mass (cond q S) H := by linarith
  have v := cond_law h a
  refine ⟨cond_law v b,?_,?_,?_,fun _ => rfl,fun _ _ => rfl⟩
  · linarith only [s,mul_le_mul_of_nonneg_left k a.le,scaleS_bound.1]
  · exact (mul_le_of_le_one_right a.le (mass_one v H)).trans (mass_one h S)
  · intro i
    change q i.val.val = mass q S * mass (cond q S) H *
      (q i.val.val / mass q S / mass (cond q S) H)
    field_simp

theorem contradiction (th : threshold n) (hu : 0 < u) (size : (Fintype.card V:ℝ) = u)
    (z : Estimates n u r q) : False := by
  have h := z.law
  have c := central_law th z.size
  obtain ⟨S,s,sel⟩ := selection h (fun d => (c d).1) hu size
    (fun B i => proportion r i B) (fun d => (c d).2) z.dev
  let ν := cond q S
  let rS := restrict r S
  have a : 0 < mass q S := by linarith [scaleS_bound.1]
  have v : Law ν := cond_law h a
  have sz : ∀ i, radius n ≤ (rS.n i:ℝ) := fun i => z.size i.val
  have ct (x : Slot (depth n)) : Contacts (slotLaw rS x) :=
    (row_law th sz x.1 x.2.1 _ _ (Nat.le_of_lt_succ x.2.2.1.isLt) x.2.2.2.isLt).1
  obtain ⟨H,k,sv⟩ := pruning v ct (fun _ => width_pos _) (allocation (depth n)) hu size
  let μ := cond ν H
  let R := restrict rS H
  have tr := condition_twice h r s k
  have law : Law μ := tr.law
  have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) th.1)
  obtain ⟨atom,two⟩ := transferred_atoms hn z tr
  have keep : ∀ (x : Slot (depth n)) i, testMass (slotLaw R x)
      (univ.filter fun v => load μ (slotLaw R x) v < duration x/u) i ≤ 1/2 := by
    intro x i
    have eq : load μ (slotLaw R x) = mix ν (slotLaw rS x) H :=
      funext (cond_mix ν (slotLaw rS x) H)
    rw [eq]
    exact sv i.val i.property x
  have sides : ∀ d b, SideConditions μ (depth n) (rowData R d b) :=
    transferred_escape th hu size z tr keep
  have len : ∀ i, 32 ≤ (R.n i:ℝ) := fun i => (sizes th sz).1 i.val
  have cent (d : Fin 4) : Contacts (central R d) :=
    ⟨fun i => (c d).1.nn i.val.val,fun i => (c d).1.row i.val.val⟩
  refine impossible R law atom len two sides cent ?_
  intro d
  have cs : Contacts (central rS d) :=
    ⟨fun i => (c d).1.nn i.val,fun i => (c d).1.row i.val⟩
  have sv' : ∀ i : ↥H, μ i ≤ 2 * ν (incl H i) := cond_upper v (by linarith)
  exact window_product law atom (sides d false) (sides d true) cs v
    (cond_selected a sel d) (ref_range h.pos (c d).1 a) (incl H) sv'

end DP
