module
public import Preserver.Window

@[expose] public section
open Finset
noncomputable section
namespace DP
variable {I : Type*} [Fintype I] {q : I → ℝ} {δ R p u S β : ℝ}

def weight (p δ u r : ℝ) :=
  if ((2:ℕ):ℝ) ≤ r then min (r ^ (((2:ℕ):ℝ) + δ) / u ^ 2)
    (r ^ (((2:ℕ):ℝ) - δ) / (p ^ δ * u ^ (((2:ℕ):ℝ) - ((2:ℕ):ℝ) * δ))) else 0

theorem scaled_weight {r x : ℝ} (hp : 0 < p) (hu : 0 < u) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1 / 10) (hb : β ∈ Set.Icc (0:ℝ) 1) (hr : 2 ≤ r)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (big : 2 ≤ x * r) :
    weight p δ u r * x ^ (2 + δ) ≤
    weight p δ (β * u) (x * r) * β ^ (2 - 2 * δ) ∨ β = 0 := by
  rcases hb.1.eq_or_lt with h|h
  · exact Or.inr h.symm
  left
  have rp : 0 < r := by linarith
  have xp : 0 < x := lt_of_le_of_ne hx.1 (by intro e; rw [← e, zero_mul] at big; linarith)
  have e : 0 < 2 - 2 * δ := by linarith
  have b : β ^ 2 ≤ β ^ (2 - 2 * δ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge h hb.2 (by linarith)
  have a : x ^ (2 + δ) ≤ x ^ (2 - δ) :=
    Real.rpow_le_rpow_of_exponent_ge xp hx.2 (by linarith)
  have aux (a b c : ℝ) (hc : 0 ≤ c) : min a b * c = min (a*c) (b*c) := by
    rcases le_total a b with l|l
    · rw [min_eq_left l, min_eq_left (mul_le_mul_of_nonneg_right l hc)]
    · rw [min_eq_right l, min_eq_right (mul_le_mul_of_nonneg_right l hc)]
  have hr' : ((2:ℕ):ℝ) ≤ r := by simpa only [Nat.cast_ofNat] using hr
  have big' : ((2:ℕ):ℝ) ≤ x * r := by simpa only [Nat.cast_ofNat] using big
  rw [weight, ite_eq_left hr', weight, ite_eq_left big', aux _ _ _
    (Real.rpow_nonneg h.le _)]
  simp only [Nat.cast_ofNat]
  apply le_min
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hx.1 _)).trans ?_
    rw [Real.mul_rpow hx.1 rp.le, mul_pow]
    field_simp
    rw [show (2:ℝ) * (1 - δ) = 2 - 2*δ by ring]
    exact b
  · refine (mul_le_mul (min_le_right _ _) a (Real.rpow_nonneg hx.1 _)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hx.1 rp.le, Real.mul_rpow h.le hu.le]
    field_simp

theorem moment (hq : Law q) (hp : 0 < p) (hu : 0 < u) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1 / 10) (hb : β ∈ Set.Icc (0:ℝ) 1) (hs : 0 < S) (hR : 2 ≤ R)
    (r x : I → ℝ) (ret : ∀ i, R ≤ r i) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (zero : β = 0 → ∀ i, x i = 0)
    (counts : ∀ i, x i * r i ≤ 1 ∨ 2 ≤ x i * r i)
    (law : ∀ i, q i * S = weight p δ u (r i))
    (maximal : ∑ i, weight p δ (β * u) (x i * r i) ≤ (1 + δ) * S)
    (A : Finset I) :
    ∑ i ∈ A, q i * x i ^ (2 + δ) ≤ (1 + δ) * β ^ (2 - 2 * δ) +
      (∑ i ∈ A, q i) * R ^ (-(2 + δ)) := by
  have rp : 0 < R := by linarith
  have hk : 0 < 2 + δ := by linarith
  have bn := hb.1
  have wn : ∀ i, 0 ≤ weight p δ (β * u) (x i * r i) := by
    intro i
    have := (hx i).1
    have : 0 < r i := rp.trans_le (ret i)
    unfold weight
    split
    · exact le_min (by positivity) (by positivity)
    · exact le_rfl
  have agg := (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun i _ _ => wn i)).trans maximal
  apply le_of_mul_le_mul_right _ hs
  rw [sum_mul, add_mul, mul_right_comm (1 + δ)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right agg (Real.rpow_nonneg bn _)) le_rfl)
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have qi := hq.pos i
  rcases counts i with sm|big
  · refine le_add_of_nonneg_of_le (mul_nonneg (wn i) (by positivity)) ?_
    apply mul_le_mul_of_nonneg_right _ hs.le
    apply mul_le_mul_of_nonneg_left _ qi.le
    rw [Real.rpow_neg rp.le, ← Real.inv_rpow rp.le]
    apply Real.rpow_le_rpow (hx i).1 _ hk.le
    rw [← one_div, le_div_iff₀ rp]
    exact (mul_le_mul_of_nonneg_left (ret i) (hx i).1).trans sm
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_right_comm, law]
    exact (scaled_weight hp hu hd hd' hb (hR.trans (ret i)) (hx i) big).resolve_right
      (by intro he; rw [zero he i, zero_mul] at big; linarith)

theorem power_loss {x a t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 1 ≤ a)
    (ht : 0 ≤ t) : x ^ a - x ^ (a + t) ≤ t := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : a ≠ 0),
      Real.zero_rpow (by linarith : a + t ≠ 0), sub_zero]
    exact ht
  have logb : -Real.log x ≤ x⁻¹ := by
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at e
    linarith
  have le : 1 - x ^ t ≤ x⁻¹ * t := by
    rw [Real.rpow_def_of_pos h]
    linarith only [Real.add_one_le_exp (Real.log x * t),
      mul_le_mul_of_nonneg_right logb ht]
  rw [Real.rpow_add h, ← mul_one_sub]
  have xa : x ^ a ≤ x := (Real.rpow_le_rpow_of_exponent_ge h hx.2 ha).trans_eq
    (Real.rpow_one _)
  exact (mul_le_mul xa le (sub_nonneg.mpr (Real.rpow_le_one h.le hx.2 ht)) h.le).trans_eq
    (by field_simp)

theorem second_moment (hq : Law q) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 10)
    (hb : β ∈ Set.Icc (0:ℝ) 1) {x : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (m : ∑ i, q i * x i ^ (2 + δ) ≤ (1 + δ) * β ^ (2 - 2 * δ) + δ / 16) :
    normSq q x ≤ β^2 + 5 * δ := by
  have h1 := power_loss hb (show 1 ≤ 2 - 2 * δ by linarith) (show 0 ≤ 2 * δ by positivity)
  rw [sub_add_cancel, Real.rpow_two] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hb.1 hb.2
    (by linarith : 0 ≤ 2 - 2 * δ)) hd
  have h3 : normSq q x - (∑ i, q i * x i ^ (2 + δ)) ≤ δ := by
    unfold normSq
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, q i * δ := by
        apply sum_le_sum
        intro i _
        rw [← mul_sub, ← Real.rpow_two]
        exact mul_le_mul_of_nonneg_left (power_loss (hx i) (by norm_num) hd) (hq.pos i).le
      _ = _ := by rw [← sum_mul, hq.total, one_mul]
  linarith only [h1,h2,h3,m,hd]

structure Slice (p δ u S β : ℝ) (r x : I → ℝ) : Prop where
  range : ∀ i, x i ∈ Set.Icc (0:ℝ) 1
  empty : β = 0 → ∀ i, x i = 0
  counts : ∀ i, x i * r i ≤ 1 ∨ 2 ≤ x i * r i
  maximal : ∑ i, weight p δ (β * u) (x i * r i) ≤ (1 + δ) * S

theorem restriction {s : ℝ} (hq : Law q) (hp : 0 < p) (hu : 0 < u)
    (hsmall : 0 < s) (hsmall' : s ≤ 1 / 2) (delta : δ = s ^ 24)
    (hb : β ∈ Set.Icc (0:ℝ) 1) (hs : 0 < S) (hR : 2 ≤ R)
    (threshold : R ^ (-(2 + δ)) ≤ δ / 16)
    (r x : I → ℝ) (ret : ∀ i, R ≤ r i) (law : ∀ i, q i * S = weight p δ u (r i))
    (sl : Slice p δ u S β r x) (co : Slice p δ u S (1-β) r (fun i => 1-x i)) :
    (∀ A : Finset I, ∑ i ∈ A, q i * x i ^ (2 + δ) ≤ (1 + δ) * β ^ (2 - 2 * δ) +
      (∑ i ∈ A, q i) * R ^ (-(2 + δ))) ∧ ∑ i, q i * |x i - β| ≤ s^8 := by
  have hd : 0 ≤ δ := by rw [delta]; positivity
  have hd' : δ ≤ 1 / 10 := by
    rw [delta]
    exact (pow_le_pow_left₀ hsmall.le hsmall' 24).trans (by norm_num)
  have m := moment hq hp hu hd hd' hb hs hR r x ret sl.range sl.empty sl.counts law sl.maximal
  refine ⟨m, ?_⟩
  have bc : 1-β ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
  have mc := moment hq hp hu hd hd' bc hs hR r _ ret co.range co.empty co.counts law co.maximal
  have a := m univ
  have b := mc univ
  rw [hq.total, one_mul] at a b
  have left := second_moment hq hd hd' hb sl.range (a.trans (add_le_add le_rfl threshold))
  have right := second_moment hq hd hd' bc co.range (b.trans (add_le_add le_rfl threshold))
  have variance : normSq q (fun i => x i - β) ≤ 5*δ := by
    have id : normSq q (fun i => x i - β) = (1-β) * normSq q x +
        β * normSq q (fun i => 1 - x i) - (∑ i, q i) * (β * (1-β)) := by
      simp only [normSq, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [id, hq.total]
    linarith only [mul_le_mul_of_nonneg_left left bc.1, mul_le_mul_of_nonneg_left right hb.1]
  have sm : 5 * δ ≤ (s^8)^2 := by
    rw [delta, ← pow_mul, show 24 = 8 + 8 * 2 from rfl, pow_add, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by
      have := pow_le_pow_left₀ hsmall.le hsmall' 8
      norm_num at this
      linarith)
  have avg : 2 * s^8 * (∑ i, q i * |x i - β|) ≤
      normSq q (fun i => x i - β) + (s^8)^2 := by
    calc
      _ ≤ ∑ i, (q i * (x i - β)^2 + q i * (s^8)^2) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have hh := sq_nonneg (|x i - β| - s^8)
        rw [sub_sq, sq_abs] at hh
        linarith only [mul_nonneg (hq.pos i).le hh]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hq.total, one_mul]; rfl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*s^8)
  linarith only [avg, variance, sm]

end DP
