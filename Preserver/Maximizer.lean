module
public import Preserver.Pairs

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] {p δ R : ℝ} {L : I → Finset V} {U : Finset V}

def score (p δ : ℝ) (L : I → Finset V) (U : Finset V) :=
  ∑ i, weight p δ U.card (L i ∩ U).card

def retain (R : ℝ) (L : I → Finset V) (U : Finset V) :=
  univ.filter fun i => R ≤ ((L i ∩ U).card:ℝ)

def subtotal (p δ R : ℝ) (L : I → Finset V) (U : Finset V) :=
  ∑ i ∈ retain R L U, weight p δ U.card (L i ∩ U).card

def dist (p δ R : ℝ) (L : I → Finset V) (U : Finset V) (i : ↥(retain R L U)) :=
  weight p δ U.card (L i ∩ U).card / subtotal p δ R L U

theorem weight_nn (hp : 0 < p) (δ : ℝ) (u r : ℕ) :
    0 ≤ weight p δ u r := by
  unfold weight
  simp only [Nat.cast_ofNat]
  split
  · exact le_min (by positivity) (by positivity)
  · exact le_rfl

theorem trim (_hp : 0 < p) (hu : U.Nonempty) (hd : 0 ≤ δ) (hr : 2 ≤ R)
    (sqc : ∑ i, (if 2 ≤ (L i ∩ U).card then ((L i ∩ U).card:ℝ)^2 else 0) ≤
      4*(U.card:ℝ)^2) :
    score p δ L U - subtotal p δ R L U ≤ 4 * R ^ δ := by
  let T := retain R L U
  have up : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have rp : 0 < R := by linarith
  unfold score subtotal
  rw [← sum_sdiff_eq_sub (subset_univ _)]
  calc
    _ ≤ ∑ i ∈ univ \ T, (if 2 ≤ (L i ∩ U).card then ((L i ∩ U).card:ℝ)^2 else 0) *
        (R^δ / (U.card:ℝ)^2) := by
      refine sum_le_sum fun i hi => ?_
      have lo : ((L i ∩ U).card:ℝ) < R := lt_of_not_ge fun ge =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,ge⟩)
      unfold weight
      simp only [Nat.cast_ofNat]
      have iff : (2:ℝ) ≤ (L i ∩ U).card ↔ 2 ≤ (L i ∩ U).card := by norm_cast
      simp only [iff]
      split
      · apply le_trans (min_le_left _ _)
        rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) hd, Real.rpow_two, ← mul_div_assoc]
        gcongr
      · simp
    _ ≤ ∑ i, (if 2 ≤ (L i ∩ U).card then ((L i ∩ U).card:ℝ)^2 else 0) *
        (R^δ / (U.card:ℝ)^2) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      split <;> positivity
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right sqc (by positivity)).trans_eq (by field_simp)

theorem subtotal_large (hp : 0 < p) (hu : U.Nonempty) (hd : 0 < δ) (du : δ ≤ 1) (hr : 2 ≤ R)
    (sqc : ∑ i, (if 2 ≤ (L i ∩ U).card then ((L i ∩ U).card:ℝ)^2 else 0) ≤
      4*(U.card:ℝ)^2) (large : 16 * R^δ ≤ δ * score p δ L U) :
    0 < subtotal p δ R L U ∧ score p δ L U ≤ (1+δ) * subtotal p δ R L U := by
  have rp : 0 < R := by linarith
  have pow := Real.rpow_pos_of_pos rp δ
  have f : 0 < score p δ L U := pos_of_mul_pos_right (by linarith : 0 < δ * score p δ L U) hd.le
  have loss := trim hp hu hd.le hr sqc
  have s : score p δ L U ≤ 2*subtotal p δ R L U := by
    linarith only [large,loss,mul_le_mul_of_nonneg_right du f.le,f]
  exact ⟨by linarith,by linarith only [large,loss,pow,mul_le_mul_of_nonneg_left s hd.le]⟩

theorem retained_law (hp : 0 < p) (hu : U.Nonempty) (hr : 2 ≤ R)
    (ss : 0 < subtotal p δ R L U) : Law (dist p δ R L U) := by
  constructor
  · intro i
    have ru := (mem_filter.mp i.property).2
    have ri : (2:ℝ) ≤ (L i.val ∩ U).card := hr.trans ru
    have pos : (0:ℝ) < (L i.val ∩ U).card := by linarith
    have up : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
    unfold dist
    have ri' : ((2:ℕ):ℝ) ≤ (L i.val ∩ U).card := by simpa only [Nat.cast_ofNat] using ri
    rw [weight, ite_eq_left ri']
    simp only [Nat.cast_ofNat]
    exact div_pos (lt_min (by positivity) (by positivity)) ss
  · unfold dist
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_coe_sort (retain R L U) (fun i => weight p δ U.card (L i ∩ U).card)]
    exact mul_inv_cancel₀ ss.ne'

def fraction (R : ℝ) (L : I → Finset V) (U B : Finset V) (i : ↥(retain R L U)) :=
  ((L i ∩ B).card:ℝ) / (L i ∩ U).card

theorem portion (hp : 0 < p) (hu : U.Nonempty) (hr : 2 ≤ R)
    (mx : ∀ B : Finset V, score p δ L B ≤ score p δ L U)
    (kept : score p δ L U ≤ (1+δ) * subtotal p δ R L U)
    (B : Finset V) (sub : B ⊆ U) :
    Slice p δ U.card (subtotal p δ R L U) (B.card / (U.card:ℝ))
      (fun i : ↥(retain R L U) => (L i ∩ U).card) (fraction R L U B) := by
  have up : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have pos : ∀ i : ↥(retain R L U), (0:ℝ) < (L i.val ∩ U).card :=
    fun i => lt_of_lt_of_le (by linarith : 0 < R) (mem_filter.mp i.property).2
  have eq : ∀ i : ↥(retain R L U), fraction R L U B i * (L i.val ∩ U).card =
      ((L i.val ∩ B).card:ℝ) := fun i => div_mul_cancel₀ _ (pos i).ne'
  constructor
  · intro i
    refine ⟨by unfold fraction; positivity, (div_le_iff₀ (pos i)).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast card_le_card (inter_subset_inter_left sub)
  · intro zero i
    have z : (B.card:ℝ) = 0 := (div_eq_zero_iff.mp zero).resolve_right up.ne'
    have be : B = ∅ := card_eq_zero.mp (by exact_mod_cast z)
    simp [fraction,be]
  · intro i
    rw [eq]
    norm_cast
    omega
  · simp only [eq,div_mul_cancel₀ _ up.ne']
    rw [sum_coe_sort (retain R L U) (fun i => weight p δ B.card (L i ∩ B).card)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => weight_nn hp _ _ _)).trans ((mx B).trans kept)

theorem retained_restriction (hp : 0 < p) (hu : U.Nonempty) (hr : 2 ≤ R)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (d : δ = s^24)
    (thr : R ^ (-(2+δ)) ≤ δ/16)
    (mx : ∀ B : Finset V, score p δ L B ≤ score p δ L U)
    (ss : 0 < subtotal p δ R L U) (kept : score p δ L U ≤ (1+δ) * subtotal p δ R L U)
    (B : Finset V) (sub : B ⊆ U) :
    (∀ A : Finset ↥(retain R L U), ∑ i ∈ A, dist p δ R L U i *
      fraction R L U B i ^ (2+δ) ≤ (1+δ) * ((B.card:ℝ) / U.card)^(2-2*δ) +
      (∑ i ∈ A, dist p δ R L U i) * R^(-(2+δ))) ∧
    ∑ i, dist p δ R L U i * |fraction R L U B i - B.card / (U.card:ℝ)| ≤ s^8 := by
  have up : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hq := retained_law hp hu hr ss
  have bc : (B.card:ℝ)/U.card ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_iff₀ up).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast card_le_card sub
  have comp : fraction R L U (U \ B) = fun i => 1 - fraction R L U B i := by
    funext i
    have eq : L i.val ∩ U ∩ B = L i.val ∩ B := by
      rw [inter_assoc,inter_eq_right.mpr sub]
    have card := card_inter_add_card_sdiff (L i.val ∩ U) B
    rw [eq,inter_sdiff_assoc] at card
    have pos : (0:ℝ) < (L i.val ∩ U).card :=
      lt_of_lt_of_le (by linarith : 0 < R) (mem_filter.mp i.property).2
    unfold fraction
    field_simp
    have ce : ((L i.val ∩ B).card:ℝ) + (L i.val ∩ (U \ B)).card = (L i.val ∩ U).card := by
      exact_mod_cast card
    linarith only [ce]
  have bet : ((U \ B).card:ℝ) / U.card = 1 - B.card / (U.card:ℝ) := by
    have t := card_sdiff_add_card_eq_card sub
    field_simp
    have ce : ((U \ B).card:ℝ) + B.card = U.card := by exact_mod_cast t
    linarith only [ce]
  have co := portion hp hu hr mx kept (U \ B) sdiff_subset
  rw [comp,bet] at co
  exact restriction hq hp up hs hs' d bc ss hr thr _ _
    (fun i => (mem_filter.mp i.property).2) (fun i => div_mul_cancel₀ _ ss.ne')
    (portion hp hu hr mx kept B sub) co

theorem scaleS_bound : 0 < scaleS ∧ scaleS ≤ 1/2 := by
  unfold scaleS
  rw [Nat.cast_ofNat]
  refine ⟨by positivity,?_⟩
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 1 ≤ 300 * (rounds+1) by omega)).trans_eq (pow_one _)

def radius (n : ℝ) := n^((1:ℝ)/16)
def target (n p : ℝ) := (n / Real.sqrt p)^delta * n^(-delta/((8:ℕ):ℝ))

theorem scales {n p : ℕ} (th : threshold n) (range : inRange n p) :
    0 < (p:ℝ) ∧ 2 ≤ radius n ∧ (radius n)^(-(2+delta)) ≤ delta/16 ∧
    16 * (radius n)^delta ≤ delta * target n p := by
  have th2 := th.2
  simp only [Nat.cast_ofNat] at th2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans th.1
  have np : (0:ℝ) < n := by linarith
  have hp := (Real.rpow_pos_of_pos np _).trans_le range.1
  have d := delta_range.1
  have du := delta_range.2
  refine ⟨hp,?_,?_,?_⟩
  · have nl : (2:ℝ)^16 ≤ n := by
      exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 16 ≤ 2048)).trans th.1
    apply le_trans _ (Real.rpow_le_rpow (by norm_num) nl (by norm_num : (0:ℝ) ≤ 1/16))
    rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  · unfold radius
    rw [← Real.rpow_mul np.le]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans th2
  · have b : (n:ℝ)^((1:ℝ)/4) ≤ (n:ℝ)/Real.sqrt p := by
      rw [le_div_iff₀ (by positivity)]
      have ps : Real.sqrt p ≤ (n:ℝ)^((3:ℝ)/4) := by
        rw [Real.sqrt_eq_rpow]
        refine (Real.rpow_le_rpow hp.le range.2 (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
        rw [← Real.rpow_mul np.le]
        norm_num
      exact (mul_le_mul_of_nonneg_left ps (by positivity)).trans_eq (by rw [← Real.rpow_add np]; norm_num)
    have t : (n:ℝ)^(delta/8) ≤ target n p := by
      unfold target
      simp only [Nat.cast_ofNat]
      apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) b d.le)
        (Real.rpow_nonneg np.le (-delta/8)))
      rw [← Real.rpow_mul np.le,← Real.rpow_add np]
      exact le_of_eq (by congr 1;ring)
    have a := mul_le_mul_of_nonneg_right th2 (Real.rpow_pos_of_pos np (delta/8)).le
    rw [← Real.rpow_add np,show -delta/16+delta/8 = 1/16 * delta by ring,
      Real.rpow_mul np.le] at a
    unfold radius
    linarith only [a,mul_le_mul_of_nonneg_left t d.le]

end DP
