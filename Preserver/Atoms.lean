module
public import Preserver.Maximizer

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP

theorem weight_cap {u p n r : ℝ} (hu : 0 < u) (hp : 0 < p) (rle : r ≤ u) (un : u ≤ n) :
    weight p delta u r ≤ (n/p)^delta := by
  have d := delta_range.1
  have du := delta_range.2
  have hn := hu.trans_le un
  unfold weight
  simp only [Nat.cast_ofNat]
  split
  · rename_i big
    apply le_trans (min_le_right _ _)
    calc
      _ ≤ u^(2-delta) / (p^delta * u^(2-2*delta)) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) rle
          (by linarith)) (by positivity)
      _ = (u/p)^delta := by
        rw [Real.div_rpow hu.le hp.le, show 2-delta = delta + (2-2*delta) by ring,
          Real.rpow_add hu]
        field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right un hp.le) d.le
  · positivity

theorem weight_floor {u p n r : ℝ} (hu : 0 < u) (hp : 0 < p)
    (un : u ≤ n) (pn : p ≤ n^(2:ℕ)) (big : 2 ≤ r) :
    1/n^2 ≤ weight p delta u r := by
  have d := delta_range.1
  have du := delta_range.2
  have hn := hu.trans_le un
  have r1 : 1 ≤ r := by linarith
  have big' : ((2:ℕ):ℝ) ≤ r := by simpa only [Nat.cast_ofNat] using big
  rw [weight, ite_eq_left big']
  simp only [Nat.cast_ofNat]
  apply le_min
  · exact (one_div_le_one_div_of_le (by positivity) ((sq_le_sq₀ hu.le hn.le).mpr un)).trans
      (div_le_div_of_nonneg_right (Real.one_le_rpow r1 (by linarith)) (by positivity))
  · have le : p^delta * u^(2-2*delta) ≤ n^2 := by
      apply le_trans (mul_le_mul (Real.rpow_le_rpow hp.le pn d.le)
        (Real.rpow_le_rpow hu.le un (by linarith : 0 ≤ 2-2*delta)) (by positivity) (by positivity))
      rw [← Real.rpow_two,← Real.rpow_mul hn.le,← Real.rpow_add hn,
        show 2*delta+(2-2*delta) = 2 by ring,Real.rpow_two]
    exact (one_div_le_one_div_of_le (by positivity) le).trans
      (div_le_div_of_nonneg_right (Real.one_le_rpow r1 (by linarith)) (by positivity))

theorem atom_cap {n p S w : ℝ} (hn : 1 ≤ n) (hp : 0 < p)
    (low : n^((1:ℝ)/2) ≤ p) (hs : 0 < S)
    (large : target n p ≤ (1+delta)*S) (cap : w ≤ (n/p)^delta)
    (thr : n^(-delta/16) ≤ delta/16) :
    w / S ≤ 2 * n^(-delta/8) ∧ 2 * n^(-delta/8) < scaleS := by
  have np : 0 < n := by linarith
  have d := delta_range.1
  have du := delta_range.2
  have eq : n^(-delta/8) * n^(-delta/8) * (n / Real.sqrt p)^delta =
      n^delta / (n^(delta/4) * (Real.sqrt p)^delta) := by
    rw [← Real.rpow_add np,show -delta/8+-delta/8 = -(delta/4) by ring,
      Real.rpow_neg np.le,Real.div_rpow np.le (by positivity)]
    field_simp
  have mix : n^(delta/4) * (Real.sqrt p)^delta ≤ p^delta := by
    have h : n^(delta/4) ≤ (Real.sqrt p)^delta := by
      rw [Real.sqrt_eq_rpow]
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
        (Real.rpow_le_rpow (by positivity) low (by norm_num : (0:ℝ) ≤ 1/2)) d.le)
      rw [← Real.rpow_mul np.le,← Real.rpow_mul np.le,show (1:ℝ)/2*(1/2)*delta = delta/4 by ring]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [← Real.mul_rpow (by positivity) (by positivity),← sq,Real.sq_sqrt hp.le]
  have cmp : (n/p)^delta ≤ n^(-delta/8) * target n p := by
    unfold target
    simp only [Nat.cast_ofNat]
    rw [mul_left_comm,mul_comm ((n / Real.sqrt p)^delta),eq,Real.div_rpow np.le hp.le]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) mix
  constructor
  · apply (div_le_iff₀ hs).mpr
    have h : target n p ≤ 2*S := by linarith only [large,mul_le_mul_of_nonneg_right du hs.le]
    exact (cap.trans cmp).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
  · have a := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) thr 2
    rw [← Real.rpow_two,← Real.rpow_mul np.le,show -delta/16*2 = -delta/8 by ring] at a
    have sm : delta ≤ scaleS := by
      unfold delta
      exact (pow_le_pow_of_le_one scaleS_bound.1.le
        (by linarith [scaleS_bound.2]) (by decide : 1 ≤ 24)).trans_eq (pow_one _)
    nlinarith

theorem atom_floor {n p S w : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (hs : 0 < S)
    (upper : S ≤ p * (n/p)^delta) (pn : p ≤ n^2) (floor : 1/n^2 ≤ w) :
    1/n^4 ≤ w/S := by
  have np : 0 < n := by linarith
  have d := delta_range.1
  have du := delta_range.2
  have ub : S ≤ n^2 := by
    apply upper.trans
    calc
      _ = p^(1-delta) * n^delta := by
        rw [Real.rpow_sub hp,Real.rpow_one,Real.div_rpow np.le hp.le]
        ring
      _ ≤ (n^2)^(1-delta) * (n^2)^delta :=
        mul_le_mul (Real.rpow_le_rpow hp.le pn (by linarith))
          (Real.rpow_le_rpow np.le (by nlinarith) d.le) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel,Real.rpow_one]
  apply (le_div_iff₀ hs).mpr
  refine le_trans ?_ floor
  exact (mul_le_mul_of_nonneg_left ub (show 0 ≤ 1/n^4 by positivity)).trans_eq (by field_simp)

variable {V E : Type*} [Fintype V] [Fintype E]

def Regular (n p : ℕ) {I : Type*} [Fintype I] (L : I → Finset V) (U : Finset V) :=
  let R := radius n
  let q := dist p delta R L U
  U.Nonempty ∧ Law q ∧
  (∀ i, 1 / (n:ℝ)^4 ≤ q i ∧ q i < scaleS) ∧
  ∀ B ⊆ U,
    (∀ A : Finset ↥(retain R L U), ∑ i ∈ A, q i *
      fraction R L U B i ^ (2+delta) ≤ (1+delta) * ((B.card:ℝ) / U.card)^(2-2*delta) +
      (∑ i ∈ A, q i) * R^(-(2+delta))) ∧
    ∑ i, q i * |fraction R L U B i - B.card / (U.card:ℝ)| ≤ scaleS^8

theorem regular_at_max {I : Type*} [Fintype I] {n p : ℕ} (cn : Fintype.card V = n)
    (cp : Fintype.card I = p) (th : threshold n) (range : inRange n p)
    {L : I → Finset V} {U : Finset V} (hu : U.Nonempty)
    (mx : ∀ B, score p delta L B ≤ score p delta L U)
    (sqc : ∑ i, (if 2 ≤ (L i ∩ U).card then ((L i ∩ U).card:ℝ)^2 else 0) ≤
      4*(U.card:ℝ)^2) (large : target n p ≤ score p delta L U) :
    Regular n p L U := by
  obtain ⟨hp,hr,thr,t⟩ := scales th range
  have d := delta_range.1
  have du := delta_range.2
  obtain ⟨ss,kept⟩ := subtotal_large hp hu d du hr sqc
    (t.trans (mul_le_mul_of_nonneg_left large d.le))
  refine ⟨hu,retained_law hp hu hr ss,?_,retained_restriction hp hu hr scaleS_bound.1
    scaleS_bound.2 rfl thr mx ss kept⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans th.1
  have pn : (p:ℝ) ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact range.2.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have up : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have un : (U.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ U).trans_eq cn
  have cap : ∀ i, weight p delta U.card (L i ∩ U).card ≤ ((n:ℝ)/p)^delta :=
    fun i => weight_cap up hp (by exact_mod_cast card_le_card (inter_subset_right : L i ∩ U ⊆ U)) un
  have upper : subtotal p delta (radius n) L U ≤ (p:ℝ) * ((n:ℝ)/p)^delta := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      weight_nn hp delta U.card (L i ∩ U).card).trans
    exact (sum_le_sum (s := univ) fun i _ => cap i).trans_eq
      (by rw [sum_const,card_univ,cp,nsmul_eq_mul])
  intro i
  have lo : (2:ℝ) ≤ (L i.val ∩ U).card := hr.trans (mem_filter.mp i.property).2
  have hi := atom_cap hn hp range.1 ss (large.trans kept) (cap i.val) th.2
  exact ⟨atom_floor hn hp ss upper pn (weight_floor up hp un pn lo), hi.1.trans_lt hi.2⟩

def extremalFor (G : Graph V E) (D : Finset (V × V)) (d : Fin D.card → V × V) :=
  threshold (Fintype.card V) → inRange (Fintype.card V) D.card →
  ∀ paths : Fin D.card → List E, (∀ i, Chosen G (d i) (paths i)) →
  ∀ U : Finset V, U.Nonempty →
    score D.card delta (heads G paths) U < target (Fintype.card V) D.card

theorem obstruction {G : Graph V E} {D : Finset (V × V)} {d : Fin D.card → V × V}
    (bad : ¬extremalFor G D d) :
    threshold (Fintype.card V) ∧ inRange (Fintype.card V) D.card ∧
    ∃ paths : Fin D.card → List E, (∀ i, Chosen G (d i) (paths i)) ∧
      ∃ U : Finset V, Regular (Fintype.card V) D.card (heads G paths) U := by
  unfold extremalFor at bad
  push Not at bad
  obtain ⟨th,r,paths,c,B,hB,large⟩ := bad
  let F := score D.card delta (heads G paths)
  obtain ⟨U,_,mx⟩ := exists_max_image (univ : Finset (Finset V)) F univ_nonempty
  have t : target (Fintype.card V) D.card ≤ F U := large.trans (mx B (mem_univ _))
  have ne : U.Nonempty := by
    by_contra! hu
    rw [hu] at t
    have hp := (scales th r).1
    have n : (0:ℝ) < Fintype.card V := by
      exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans th.1
    have pos : 0 < target (Fintype.card V) D.card := by unfold target; positivity
    have z : F ∅ = 0 := by simp [F,score,weight,Nat.cast_ofNat]
    exact pos.not_ge (t.trans_eq z)
  exact ⟨th,r,paths,c,U,regular_at_max rfl (Fintype.card_fin _) th r ne
    (fun A => mx A (mem_univ _)) (square_count c U) t⟩

end DP
