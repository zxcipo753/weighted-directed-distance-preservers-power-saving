module
public import Preserver.Reroute

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]
  {q : I → ℝ} {S : Finset I}

def cond (q : I → ℝ) (S : Finset I) (i : ↥S) := q i.val / mass q S

theorem mass_one (h : Law q) (S : Finset I) : mass q S ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (h.pos i).le)).trans_eq h.total

theorem cond_law (h : Law q) (s : 0 < mass q S) : Law (cond q S) := by
  refine ⟨fun i => div_pos (h.pos i.val) s,?_⟩
  simp only [cond, div_eq_mul_inv, ← sum_mul, sum_coe_sort]
  exact mul_inv_cancel₀ s.ne'

theorem cond_lower (h : Law q) (s : 0 < mass q S) (i : ↥S) :
    q i.val ≤ cond q S i :=
  (le_div_iff₀ s).mpr (mul_le_of_le_one_right (h.pos _).le (mass_one h S))

theorem cond_upper (h : Law q) (s : 1/2 ≤ mass q S) (i : ↥S) :
    cond q S i ≤ 2 * q i.val := by
  apply (div_le_iff₀ (by linarith : 0 < mass q S)).mpr
  linarith only [mul_le_mul_of_nonneg_left s (h.pos i.val).le]

def incl (S : Finset I) : ↥S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype I] [Fintype V] in
theorem cond_mix (q : I → ℝ) (P : I → V → ℝ) (S : Finset I) (v : V) :
    load (cond q S) (P ∘ incl S) v = mix q P S v := by
  unfold load mix
  rw [← sum_coe_sort S (fun i => q i * P i v)]
  simp only [div_eq_mul_inv,sum_mul,cond,Function.comp_apply,incl,Function.Embedding.coeFn_mk]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype I] [Fintype V] in
theorem cond_selected {P : Fin 4 → I → V → ℝ} (s : 0 < mass q S) (g : Good eta q P S)
    (d : Fin 4) : Selected (cond q S) (P d ∘ incl S) (prob q (P d) S) := by
  intro A B
  have sub : A.map (incl S) ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  have ap := g d _ sub B
  rw [sum_map] at ap
  have eq : ∑ i ∈ A, cond q S i * (testMass (P d ∘ incl S) B i - prob q (P d) S B) =
      (∑ i ∈ A, q (incl S i) * (testMass (P d) B (incl S i) - prob q (P d) S B)) / mass q S := by
    simp only [div_eq_mul_inv,sum_mul,cond,testMass,Function.comp_apply,incl,
      Function.Embedding.coeFn_mk]
    exact sum_congr rfl fun i _ => by ring
  rw [eq,abs_div,abs_of_pos s,div_le_iff₀ s]
  exact ap

omit [Fintype I] in
theorem ref_range {Q : I → V → ℝ} (h : ∀ i, 0 < q i) (p : Contacts Q) (s : 0 < mass q S)
    (B : Finset V) : prob q Q S B ∈ Set.Icc (0:ℝ) 1 := by
  have nn := mix_nn h p.nn S
  exact ⟨sum_nonneg fun v _ => nn v, (sum_le_sum_of_subset_of_nonneg
    (subset_univ B) (fun v _ _ => nn v)).trans (mix_total p s).le⟩

variable [LinearOrder I]

def restrict (r : Records I V) (S : Finset I) : Records ↥S V where
  n i := r.n i.val
  data i := r.data i.val
  F t := r.F t.val
  inj i := r.inj i.val
  mono t i := r.mono t.val i.val
  strict t i a b lt := r.strict t.val i.val a b lt

def slotLaw (r : Records I V) {J : ℕ} (d : Slot J) :=
  rowData r d.1 d.2.1 d.2.2.1.val d.2.2.2.val

variable {r : Records I V} {n : ℕ}

omit [Fintype I] [Fintype V] in
theorem sizes (th : threshold n) (sz : ∀ i, radius n ≤ (r.n i:ℝ)) :
    (∀ i, 32 ≤ (r.n i:ℝ)) ∧ ∀ i, ∀ j ≤ depth n, 32 ≤ width j * r.n i := by
  have all := fun i j hj => (enough th hj).trans
    (mul_le_mul_of_nonneg_left (sz i) (width_pos j).le)
  refine ⟨fun i => (all i 0 (Nat.zero_le _)).trans ?_,all⟩
  exact mul_le_of_le_one_left (by positivity) (by norm_num [width])

omit [Fintype I] in
theorem row_law (th : threshold n) (sz : ∀ i, radius n ≤ (r.n i:ℝ))
    (d : Fin 4) (b : Bool) (j t : ℕ) (hj : j ≤ depth n) (ht : t < 512) :
    Contacts (rowData r d b j t) ∧ ∀ B i, testMass (rowData r d b j t) B i ≤
      2 * proportion r i B / width j := by
  obtain ⟨lo,hi⟩ := slot_bounds d b j t ht
  exact block_law r lo hi (width_pos j) (by ring)
    (fun i => (by norm_num : (2:ℝ) ≤ 32).trans ((sizes th sz).2 i j hj))

omit [Fintype I] in
theorem central_law (th : threshold n) (sz : ∀ i, radius n ≤ (r.n i:ℝ)) (d : Fin 4) :
    Contacts (central r d) ∧ ∀ B i, testMass (central r d) B i ≤ 32 * proportion r i B := by
  obtain ⟨lo,hi⟩ := limits d
  have l : 0 ≤ centerStart d := by unfold centerStart;linarith
  have u : centerEnd d ≤ 1 := by unfold centerEnd;linarith
  have ln : centerEnd d - centerStart d = 1/16 := by unfold centerEnd centerStart;ring
  obtain ⟨p,b⟩ := block_law r l u (by norm_num) ln
    (fun i => by linarith [(sizes th sz).1 i])
  exact ⟨p,fun B i => (b B i).trans_eq (by ring)⟩

end DP
