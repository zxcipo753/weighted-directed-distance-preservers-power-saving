module
public import Preserver.Restriction
public import Preserver.Graph

@[expose] public section
noncomputable section
open Finset
namespace DP

theorem large_record {D n p δ z r : ℝ} (hd : 0 < D) (hn : 0 < n)
    (hp : 0 < p) (eq : n^2 = p * D^2) (hz : 1 ≤ z) (dd : 0 ≤ δ) (du : δ ≤ 1)
    (big : 2 ≤ r) (lo : D/z ≤ r) :
    r * (D^δ / z^3) ≤ p * (D / z) * weight p δ n r := by
  have zp : 0 < z := by linarith
  have rp : 0 < r := by linarith
  have bound (x : ℝ) (nn : 0 ≤ x) (up : x ≤ 2) :
      r * (D^x / z^2) ≤ r^(1+x) := by
    rw [Real.rpow_add rp, Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ rp.le
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) lo nn)
    rw [Real.div_rpow hd.le zp.le]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hz up
  have pos : 0 < p * (D / z) := by positivity
  have big' : ((2:ℕ):ℝ) ≤ r := by simpa only [Nat.cast_ofNat] using big
  rw [weight, ite_eq_left big', ← div_le_iff₀' pos]
  simp only [Nat.cast_ofNat]
  apply le_min
  · have k := bound (1+δ) (by linarith) (by linarith)
    rw [show (1:ℝ)+(1+δ) = 2+δ by ring, Real.rpow_add hd, Real.rpow_one] at k
    rw [eq]
    field_simp at k ⊢
    exact k
  · have k := bound (1-δ) (by linarith) (by linarith)
    rw [show (1:ℝ)+(1-δ) = 2-δ by ring, Real.rpow_sub hd, Real.rpow_one] at k
    have den : p^δ * n^(2-2*δ) = n^2 / (D^δ)^2 := by
      rw [Real.rpow_sub hn, Real.rpow_two, Real.rpow_mul hn.le, Real.rpow_two,
        eq, Real.mul_rpow hp.le (sq_nonneg D), ← Real.rpow_two D,
        ← Real.rpow_mul hd.le, mul_comm (2:ℝ) δ, Real.rpow_mul hd.le, Real.rpow_two]
      field_simp
      rw [Real.rpow_two]
    rw [den, eq]
    field_simp at k ⊢
    exact k

theorem count_from_extremal {I : Type*} [Fintype I] (r : I → ℕ)
    {D n p δ z : ℝ} (hd : 0 < D) (hn : 0 < n) (hp : 0 < p)
    (pc : (Fintype.card I:ℝ) = p) (eq : n^2 = p * D^2) (hz : 1 ≤ z)
    (dd : 0 ≤ δ) (du : δ ≤ 1) (one : 1 ≤ D/z)
    (ext : ∑ i, weight p δ n (r i) < D^δ / z^3) :
    ∑ i, (r i:ℝ) ≤ 3 * (p * (D / z)) := by
  have zp : 0 < z := by linarith
  let T := D^δ / z^3
  have tp : 0 < T := by unfold T; positivity
  have b : ∀ i, (r i:ℝ) * T ≤ D/z*T + p * (D/z) * weight p δ n (r i) := by
    intro i
    by_cases le : (r i:ℝ) ≤ D/z
    · have w : 0 ≤ weight p δ n (r i) := by
        unfold weight
        simp only [Nat.cast_ofNat]
        split
        · exact le_min (by positivity) (by positivity)
        · exact le_rfl
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right le tp.le) (by positivity)
    have big : 2 ≤ r i := by
      have : (1:ℝ) < r i := one.trans_lt (lt_of_not_ge le)
      exact_mod_cast this
    exact le_add_of_nonneg_of_le (by positivity)
      (large_record hd hn hp eq hz dd du (by exact_mod_cast big) (le_of_not_ge le))
  have s := sum_le_sum (s := univ) fun i _ => b i
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, pc, ← mul_sum] at s
  change ∑ i, weight p δ n (r i) < T at ext
  apply le_of_mul_le_mul_right _ tp
  linarith only [s, mul_lt_mul_of_pos_left ext (show 0 < p*(D/z) by positivity),
    show 0 < p*(D/z)*T by positivity]

theorem budget_from_extremal {I : Type*} [Fintype I] (r : I → ℕ)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) (pc : Fintype.card I = p)
    (range : inRange n p) {δ : ℝ} (dd : 0 ≤ δ) (du : δ ≤ 1)
    (ext : ∑ i, weight p δ n (r i) < ((n:ℝ) / Real.sqrt p)^δ * (n:ℝ)^(-δ/8)) :
    ∑ i, (r i:ℝ) ≤ ((3:ℕ):ℝ) * budget (δ/24) n p := by
  simp only [Nat.cast_ofNat]
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have sq := Real.sq_sqrt pp.le
  let D := (n:ℝ) / Real.sqrt p
  let z := (n:ℝ)^(δ/24)
  have dp : 0 < D := by unfold D; positivity
  have zp : 1 ≤ z := Real.one_le_rpow n1 (by positivity)
  have eq : (n:ℝ)^2 = p * D^2 := by
    unfold D
    rw [div_pow, sq]
    field_simp
  have low : 1 ≤ D/z := by
    rw [le_div_iff₀ (by linarith : 0 < z), one_mul]
    unfold z D
    refine (Real.rpow_le_rpow_of_exponent_le n1
      (by linarith : δ/24 ≤ 1/4)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have e : (n:ℝ)^((1:ℝ)/4) * (n:ℝ)^((3:ℝ)/4) = n := by
      rw [← Real.rpow_add np]
      norm_num
    have s : Real.sqrt p ≤ (n:ℝ)^((3:ℝ)/4) := by
      rw [Real.sqrt_eq_rpow]
      refine (Real.rpow_le_rpow pp.le range.2 (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
      rw [← Real.rpow_mul np.le]
      norm_num
    exact (mul_le_mul_of_nonneg_left s (by positivity)).trans_eq e
  have t : D^δ / z^3 = D^δ * (n:ℝ)^(-δ/8) := by
    unfold z
    rw [show -δ/8 = -(δ/24 * (3:ℝ)) by ring, Real.rpow_neg np.le, Real.rpow_mul np.le,
      show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have b : (p:ℝ) * (D/z) = budget (δ/24) n p := by
    unfold D z budget
    rw [Real.rpow_sub np,Real.rpow_one]
    field_simp
    exact sq.symm
  rw [← b]
  exact count_from_extremal r dp np pp (by exact_mod_cast pc) eq zp dd du low (by rw [t]; exact ext)

end DP
