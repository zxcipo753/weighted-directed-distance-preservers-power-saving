module
public import Preserver.Restriction
public import Preserver.Side

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → ℝ}
  {a b s δ β R : ℝ}

def width (j : ℕ) : ℝ := 1 / 2^(26 + j / 512)

theorem scale (j : ℕ) : alpha j ≤ (width j / 64)^8 := by
  have h : 8 * (32 + j / 512) ≤ 256 + j := by omega
  have e : width j / 64 = 1 / (2:ℝ)^(32+j/512) := by
    unfold width
    rw [pow_add, pow_add]
    ring
  rw [alpha, e, div_pow, one_pow, ← pow_mul, mul_comm (32+j/512)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem tiny (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 0 < s) (sm : a ≤ s^4) (sc : a ≤ (b / 64)^8)
    (_hd : 0 ≤ δ) (hd' : δ ≤ 1 / 16) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (le : β ≤ 4 * a / b) :
    (1 + δ) * β ^ (2 - 2 * δ) ≤ s * a * (b / 32) ^ (2 + δ) := by
  have root : a ^ ((1:ℝ)/4) ≤ s := by
    refine (Real.rpow_le_rpow ha.le sm (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hs.le]
    norm_num
  have more : a ^ ((5:ℝ)/8) ≤ (b/64)^5 := by
    refine (Real.rpow_le_rpow ha.le sc (by norm_num : (0:ℝ) ≤ 5/8)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have c : β ^ (2 - 2 * δ) ≤ (4/b)^2 * ((s * a) * (b/64)^5) := by
    calc
      _ ≤ β ^ ((15:ℝ)/8) := Real.rpow_le_rpow_of_exponent_ge_of_imp
        hβ.1 hβ.2 (by linarith) (by intros; exfalso; linarith)
      _ ≤ (4/b * a) ^ ((15:ℝ)/8) := Real.rpow_le_rpow hβ.1
        (le.trans_eq (by ring)) (by norm_num)
      _ = (4/b) ^ ((15:ℝ)/8) * ((a ^ ((1:ℝ)/4) * a) * a ^ ((5:ℝ)/8)) := by
        rw [Real.mul_rpow (by positivity) ha.le]
        congr 1
        calc
          _ = a ^ ((1:ℝ)/4 + 1 + 5/8) := by norm_num
          _ = _ := by rw [Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one]
      _ ≤ _ := by
        have base : 1 ≤ 4/b := (le_div_iff₀ hb).mpr (by linarith)
        have up : (4/b) ^ ((15:ℝ)/8) ≤ (4/b)^2 := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le base (by norm_num)
        gcongr
  have lo : (b/32)^3 ≤ (b/32)^(2+δ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
    norm_num
    linarith
  calc
    _ ≤ 2 * ((4/b)^2 * (s*a * (b/64)^5)) := mul_le_mul (by linarith) c
      (Real.rpow_nonneg hβ.1 _) (by norm_num)
    _ ≤ s*a * (b/32)^3 := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)

theorem small_mean (h : Law μ) (A : Finset I) (mass : a = ∑ i ∈ A, μ i)
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s)
    (sc : a ≤ (b / 64)^8) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 16)
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (le : β ≤ 4 * a / b)
    (hr : 32 ≤ b*R) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (dev : ∑ i ∈ A, μ i * |x i - β| ≤ s^7)
    (mom : s * (∑ i ∈ A, μ i * x i ^ (2 + δ)) ≤
      (1 + δ) * β ^ (2 - 2 * δ) + s * a * R ^ (-(2 + δ))) :
    ∑ i ∈ A, μ i * x i ≤ a * (b / 8) := by
  rcases le_total a (s^4) with sm|sm
  · have rp : 0 < R := pos_of_mul_pos_right (by linarith : 0 < b*R) hb.le
    have hi : R ^ (-(2+δ)) ≤ (b/32)^(2+δ) := by
      rw [Real.rpow_neg rp.le, ← Real.inv_rpow rp.le]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [← one_div, div_le_div_iff₀ rp (by norm_num)]
      linarith
    have m : ∑ i ∈ A, μ i * x i ^ (2+δ) ≤ 2*a*(b/32)^(2+δ) := by
      apply le_of_mul_le_mul_left _ hs
      linarith only [mom, tiny ha hb hb' hs sm sc hd hd' hβ le,
        mul_le_mul_of_nonneg_left hi (show 0 ≤ s*a by positivity)]
    let t := b / 32
    have ht : 0 < t := by unfold t; positivity
    have eq : t^(2+δ) = t * t^(1+δ) := by
      rw [show (2:ℝ)+δ = 1 + (1+δ) by ring, Real.rpow_add ht, Real.rpow_one]
    have point : ∀ i, x i * t^(1+δ) ≤ t^(2+δ) + x i ^ (2+δ) := by
      intro i
      rcases le_total (x i) t with hl|hl
      · rw [eq]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (by positivity))
          (Real.rpow_nonneg (hx i) _)
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [show (2:ℝ)+δ = 1+(1+δ) by ring, Real.rpow_add (ht.trans_le hl), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hl (by positivity)) (hx i)
    have sum := sum_le_sum (s := A) fun i _ => mul_le_mul_of_nonneg_left (point i) (h.pos i).le
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, ← mass] at sum
    change ∑ i ∈ A, μ i * x i ^ (2+δ) ≤ 2*a*t^(2+δ) at m
    rw [eq] at m sum
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (1+δ))
    have be : b / 8 = 4*t := by unfold t; ring
    rw [be]
    linarith only [sum,m,show 0 < a*t*t^(1+δ) by positivity]
  · have hsc : a ≤ (b/64)^2 := sc.trans
      (pow_le_pow_of_le_one (by positivity) (by linarith) (by decide))
    have h1 : β ≤ b/32 := le.trans ((div_le_iff₀ hb).mpr (by nlinarith))
    have h2 : s^7 ≤ a * (b/32) := by
      have h3 : s^3 ≤ b/32 := by
        have hs1 : s ≤ 1 := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num)
          (sm.trans (hsc.trans (by norm_num; rw [abs_of_pos (by positivity : 0 < b/64)]; linarith)))
        have h4 : (s^3)^2 ≤ s^4 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hs.le hs1 (by decide)
        nlinarith [h4.trans (sm.trans hsc)]
      rw [show 7 = 4 + 3 from rfl, pow_add]
      exact mul_le_mul sm h3 (by positivity) ha.le
    have sum := sum_le_sum (s := A) fun i _ =>
      mul_le_mul_of_nonneg_left (le_abs_self (x i - β)) (h.pos i).le
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mass] at sum
    linarith only [sum, dev, h2, mul_le_mul_of_nonneg_left h1 ha.le, mul_pos ha hb]

theorem escape {P : I → V → ℝ} (h : Law μ) (p : Contacts P) (j : ℕ)
    (bw : b = width j) (hs : 0 < s) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 16)
    (hr : 32 ≤ b*R) {u : ℝ} (hu : 0 < u) (size : (Fintype.card V : ℝ) = u)
    (f : Finset V → I → ℝ) (nn : ∀ B i, 0 ≤ f B i)
    (sideLaw : ∀ B i, testMass P B i ≤ 2 * f B i / b)
    (survival : ∀ i, testMass P (univ.filter (fun v => load μ P v < b/u)) i ≤ 1/2)
    (dev : ∀ B, ∑ i, μ i * |f B i - B.card / u| ≤ s^7)
    (mom : ∀ (A : Finset I) (B : Finset V), s * (∑ i ∈ A, μ i * f B i ^ (2 + δ)) ≤
      (1 + δ) * ((B.card:ℝ) / u) ^ (2 - 2 * δ) +
        s * (∑ i ∈ A, μ i) * R ^ (-(2 + δ))) :
    Escapes μ (switch μ P) (alpha j) := by
  intro A ha sm
  let a := ∑ i ∈ A, μ i
  let m := fun v => ∑ i ∈ A, μ i * P i v
  let L := univ.filter fun v => load μ P v < b/u
  let B := univ.filter fun v => b/u ≤ load μ P v ∧ load μ P v / 4 ≤ m v
  have hb : 0 < b := by rw [bw, width]; positivity
  have hb' : b ≤ 1 := by
    rw [bw, width]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have beta : (B.card:ℝ) / u ≤ 4*a/b := by
    have card : (B.card:ℝ) * (b/u/4) ≤ a := by
      calc
        _ = ∑ _v ∈ B, b/u/4 := by simp
        _ ≤ ∑ v ∈ B, m v := by
          refine sum_le_sum fun v hv => ?_
          obtain ⟨l,r⟩ := (mem_filter.mp hv).2
          exact le_trans (by linarith : b/u/4 ≤ load μ P v / 4) r
        _ ≤ ∑ v, m v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun v _ _ => sum_nonneg fun i _ => mul_nonneg (h.pos i).le (p.nn i v)
        _ = _ := by unfold m a; rw [sum_comm]; simp only [← mul_sum, p.row, mul_one]
    field_simp at card ⊢
    linarith
  have br : (B.card:ℝ) / u ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_iff₀ hu).mpr ?_⟩
    rw [one_mul, ← size]
    exact_mod_cast card_le_univ B
  have de := (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ =>
    mul_nonneg (h.pos i).le (abs_nonneg (f B i - B.card / u)))).trans (dev B)
  have fm := small_mean h A (show a = _ from rfl) ha hb hb' hs
    (sm.trans (bw.symm ▸ scale j)) hd hd' br beta hr (f B) (nn B) de (mom A B)
  have bm : ∑ i ∈ A, μ i * testMass P B i ≤ a/4 := by
    apply le_of_mul_le_mul_right _ hb
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ A, 2 * (μ i * f B i) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_assoc, mul_left_comm]
        linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp (sideLaw B i)) (h.pos i).le]
      _ ≤ _ := by rw [← mul_sum]; linarith
  have stepBound : ∀ i, 3/4 * (1/2 - testMass P B i) ≤
      ∑ j ∈ univ \ A, switch μ P i j := by
    intro i
    have low : 3/4 * (1 - testMass P L i - testMass P B i) ≤
        ∑ j ∈ univ \ A, switch μ P i j := by
      unfold testMass L B switch
      rw [← p.row i, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      conv => rhs; rw [sum_comm]
      apply sum_le_sum
      intro v _
      have non : 0 ≤ ∑ j ∈ univ \ A, P i v * (μ j * P j v / load μ P v) :=
        sum_nonneg fun j _ => mul_nonneg (p.nn i v) (div_nonneg
          (mul_nonneg (h.pos j).le (p.nn j v)) (load_nn h p v))
      by_cases light : load μ P v < b/u
      · simp only [light, ite_true, not_le.mpr light, false_and, ite_false]
        linarith
      rw [ite_eq_right light]
      by_cases heavy : load μ P v / 4 ≤ m v
      · rw [ite_eq_left ⟨le_of_not_gt light, heavy⟩]
        linarith
      rw [ite_eq_right (fun h' => heavy h'.2)]
      have pos := (div_pos hb hu).trans_le (le_of_not_gt light)
      have c : ∑ j ∈ univ \ A, μ j * P j v = load μ P v - m v :=
        sum_sdiff_eq_sub (subset_univ A)
      rw [← mul_sum]
      simp only [div_eq_mul_inv, ← sum_mul, c, sub_zero]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_comm (3/4:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (p.nn i v)
      rw [le_div_iff₀ pos]
      linarith
    have sv : testMass P L i ≤ 1/2 := survival i
    linarith
  have ub := sum_le_sum (s := A) fun i _ => mul_le_mul_of_nonneg_left (stepBound i) (h.pos i).le
  simp only [mul_sub, mul_left_comm (μ _) (3/4:ℝ), sum_sub_distrib, ← mul_sum, ← sum_mul] at ub
  unfold a at bm
  linarith only [ub,bm,ha]

end DP
