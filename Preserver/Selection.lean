module
public import Preserver.Window

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]
variable {q : I → ℝ} {P : Fin 4 → I → V → ℝ} {u s η : ℝ}
def mass (q : I → ℝ) (H : Finset I) := ∑ i ∈ H, q i
def mix (q : I → ℝ) (P : I → V → ℝ) (H : Finset I) (v : V) :=
  (∑ i ∈ H, q i * P i v) / mass q H
def prob (q : I → ℝ) (P : I → V → ℝ) (H : Finset I) (B : Finset V) :=
  ∑ v ∈ B, mix q P H v

def clip (x : ℝ) := min x 64
def huber (x : ℝ) := 2 * clip x * x - (clip x)^2

theorem tangent (x y : ℝ) :
    (clip x - clip y)^2 ≤ huber x - huber y - 2 * clip y * (x-y) := by
  have hn := mul_nonneg (sub_nonneg.mpr (min_le_left x 64))
    (sub_nonneg.mpr (min_le_right y 64))
  unfold huber clip
  rcases le_total x 64 with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h] at hn ⊢; linarith

def energy (u : ℝ) (q : I → ℝ) (P : Fin 4 → I → V → ℝ) (H : Finset I) :=
  ∑ d, ∑ v, huber (u * mix q (P d) H v)

def Good (η : ℝ) (q : I → ℝ) (P : Fin 4 → I → V → ℝ) (H : Finset I) :=
  ∀ d (A : Finset I), A ⊆ H → ∀ B : Finset V,
    |∑ i ∈ A, q i * (testMass (P d) B i - prob q (P d) H B)| ≤ η * mass q H

variable {Q : I → V → ℝ} {H A : Finset I}

omit [Fintype I] [Fintype V] in
theorem mix_test (q : I → ℝ) (Q : I → V → ℝ) (H : Finset I) (B : Finset V) :
    prob q Q H B = (∑ i ∈ H, q i * testMass Q B i) / mass q H := by
  simp only [prob, mix, testMass, div_eq_mul_inv, mul_sum, ← sum_mul]
  rw [sum_comm]

omit [Fintype I] [Fintype V] in
theorem mix_nn (hq : ∀ i, 0 < q i) (p : ∀ i v, 0 ≤ Q i v)
    (H : Finset I) (v : V) : 0 ≤ mix q Q H v :=
  div_nonneg (sum_nonneg fun i _ => mul_nonneg (hq i).le (p i v))
    (sum_nonneg fun i _ => (hq i).le)

omit [Fintype I] in
theorem mix_total (p : Contacts Q) (h : 0 < mass q H) : prob q Q H univ = 1 := by
  rw [mix_test]
  simp only [testMass, p.row, mul_one]
  exact div_self h.ne'

theorem energy_bounds (hq : Law q) (hp : ∀ d, Contacts (P d))
    (hu : 0 < u) (h : 0 < mass q H) :
    0 ≤ energy u q P H ∧ energy u q P H ≤ 512*u := by
  have lem (d : Fin 4) (v : V) : 0 ≤ u * mix q (P d) H v :=
    mul_nonneg hu.le (mix_nn hq.pos (hp d).nn H v)
  constructor
  · apply sum_nonneg
    intro d _
    apply sum_nonneg
    intro v _
    have z := lem d v
    unfold huber clip
    exact sub_nonneg.mpr (by
      nlinarith [mul_nonneg (le_min z (by norm_num : (0:ℝ) ≤ 64))
        (sub_nonneg.mpr (min_le_left (u * mix q (P d) H v) 64))])
  · calc
      _ ≤ ∑ _d : Fin 4, 128*u := by
        apply sum_le_sum
        intro d _
        calc
          _ ≤ ∑ v, 128*u * mix q (P d) H v := by
            apply sum_le_sum
            intro v _
            unfold huber
            have b : clip (u * mix q (P d) H v) ≤ 64 := min_le_right _ _
            linarith only [mul_le_mul_of_nonneg_right b (lem d v),
              sq_nonneg (clip (u * mix q (P d) H v))]
          _ = _ := by rw [← mul_sum, show ∑ v, mix q (P d) H v = 1 from mix_total (hp d) h, mul_one]
      _ = _ := by simp; ring

def Spread (u s : ℝ) (q : I → ℝ) (P : Fin 4 → I → V → ℝ) :=
  ∀ H, s ≤ mass q H → ∀ d B, prob q (P d) H B ≤ 32 * ((B.card:ℝ)/u + s^7)

omit [Fintype I] [Fintype V] in
theorem clipping (hu : 0 < u) (sp : Spread u s q P) (h : s ≤ mass q H)
    (d : Fin 4) (B : Finset V) :
    |u * prob q (P d) H B - ∑ v ∈ B, clip (u * mix q (P d) H v)| ≤ u * (32*s^7) := by
  let C := B.filter fun v => 64 < u * mix q (P d) H v
  unfold prob
  rw [mul_sum, ← sum_sub_distrib, abs_of_nonneg
    (sum_nonneg fun v _ => sub_nonneg.mpr (min_le_left _ _))]
  have eq : ∑ v ∈ B, (u * mix q (P d) H v - clip (u * mix q (P d) H v)) =
      u * prob q (P d) H C - C.card * (64:ℝ) := by
    unfold prob
    rw [mul_sum, show (C.card:ℝ) * 64 = ∑ _v ∈ C, (64:ℝ) by simp, ← sum_sub_distrib]
    unfold C
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    unfold clip
    by_cases he : 64 < u * mix q (P d) H v
    · rw [ite_eq_left he, min_eq_right he.le]
    · rw [ite_eq_right he, min_eq_left (le_of_not_gt he), sub_self]
  rw [eq]
  have b := sp H h d C
  field_simp at b
  linarith only [b, show 0 ≤ (C.card:ℝ) by positivity]

omit [Fintype I] [Fintype V] in
theorem split_mix (q : I → ℝ) (Q : I → V → ℝ) (sub : A ⊆ H)
    (h : 0 < mass q H) (a : 0 < mass q A) (c : 0 < mass q (H \ A)) (v : V) :
    mass q A * mix q Q A v + mass q (H \ A) * mix q Q (H \ A) v =
      mass q H * mix q Q H v := by
  unfold mix
  rw [mul_div_cancel₀ _ a.ne', mul_div_cancel₀ _ c.ne', mul_div_cancel₀ _ h.ne', add_comm]
  exact sum_sdiff sub

def cost (u : ℝ) (q : I → ℝ) (P : Fin 4 → I → V → ℝ) (H A : Finset I) :=
  ∑ d, ∑ v, (clip (u * mix q (P d) A v) - clip (u * mix q (P d) H v))^2

omit [Fintype I] in
theorem increment (u : ℝ) (P : Fin 4 → I → V → ℝ) (sub : A ⊆ H)
    (h : 0 < mass q H) (a : 0 < mass q A) (c : 0 < mass q (H \ A)) :
    mass q H * energy u q P H + mass q A * cost u q P H A ≤
      mass q A * energy u q P A + mass q (H \ A) * energy u q P (H \ A) := by
  have add : mass q A + mass q (H \ A) = mass q H := by
    unfold mass
    rw [add_comm, sum_sdiff sub]
  simp only [energy, cost, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d _ => sum_le_sum fun v _ => ?_
  let x := u * mix q (P d) A v
  let y := u * mix q (P d) (H \ A) v
  let z := u * mix q (P d) H v
  have lin : mass q A * (x-z) + mass q (H \ A) * (y-z) = 0 := by
    unfold x y z
    linarith only [congrArg (fun w => u*w) (split_mix q (P d) sub h a c v),
      congrArg (fun w => w * (u * mix q (P d) H v)) add]
  change mass q H * huber z + mass q A * (clip x - clip z)^2 ≤
      mass q A * huber x + mass q (H \ A) * huber y
  linarith only [mul_le_mul_of_nonneg_left (tangent x z) a.le,
    mul_le_mul_of_nonneg_left ((sq_nonneg _).trans (tangent y z)) c.le,
    congrArg (fun w => w * clip z) lin, congrArg (fun w => w * huber z) add]

omit [Fintype I] in
theorem separation (hu : 0 < u) (size : (Fintype.card V:ℝ) = u)
    (he : 0 < η) (tiny : 128*s^7 ≤ η) (sp : Spread u s q P)
    (hh : s ≤ mass q H) (ha : s ≤ mass q A) (d : Fin 4) (B : Finset V)
    (sep : η ≤ |prob q (P d) A B - prob q (P d) H B|) :
    u * η^2 / 4 ≤ cost u q P H A := by
  let x := fun v => clip (u * mix q (P d) A v) - clip (u * mix q (P d) H v)
  have lo : u * η / 2 ≤ |∑ v ∈ B, x v| := by
    have c := abs_le.mp (clipping hu sp hh d B)
    have b := abs_le.mp (clipping hu sp ha d B)
    unfold x
    rw [sum_sub_distrib]
    rcases le_abs.mp sep with l|l
    · apply le_trans _ (le_abs_self _)
      linarith only [c.1,b.2,mul_le_mul_of_nonneg_left l hu.le,
        mul_le_mul_of_nonneg_left tiny hu.le]
    · apply le_trans _ (neg_le_abs _)
      linarith only [c.2,b.1,mul_le_mul_of_nonneg_left l hu.le,
        mul_le_mul_of_nonneg_left tiny hu.le]
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) x
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have bu : (B.card:ℝ) ≤ u := by rw [← size]; exact_mod_cast card_le_univ B
  have sq := pow_le_pow_left₀ (by positivity) lo 2
  rw [sq_abs] at sq
  have ll : u * η^2 / 4 ≤ ∑ v ∈ B, x v ^ 2 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [sq,cs,mul_le_mul_of_nonneg_right bu
      (sum_nonneg (s := B) fun i _ => sq_nonneg (x i))]
  exact ll.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun i _ _ => sq_nonneg (x i))).trans
    (single_le_sum (f := fun e => ∑ v,
      (clip (u * mix q (P e) A v) - clip (u * mix q (P e) H v))^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ d)))

theorem improve (hq : Law q) (hp : ∀ d, Contacts (P d))
    (hu : 0 < u) (size : (Fintype.card V:ℝ) = u)
    (hs : 0 < s) (he : 0 < η) (tiny : 128*s^7 ≤ η) (sp : Spread u s q P)
    (hh : s ≤ mass q H) (next : s ≤ η * mass q H) (bad : ¬ Good η q P H) :
    ∃ A, η * mass q H ≤ mass q A ∧ energy u q P H + u * η^3 / 4 ≤ energy u q P A := by
  unfold Good at bad
  push Not at bad
  obtain ⟨d,A,sub,B,fail⟩ := bad
  let C := H \ A
  let r := prob q (P d) H B
  let z := fun i => q i * (testMass (P d) B i - r)
  have h := hs.trans_le hh
  have unit : r ∈ Set.Icc (0:ℝ) 1 := by
    have nn := mix_nn hq.pos (hp d).nn H
    exact ⟨sum_nonneg fun v _ => nn v, (sum_le_sum_of_subset_of_nonneg
      (subset_univ B) (fun v _ _ => nn v)).trans (mix_total (hp d) h).le⟩
  have bd : ∀ D : Finset I, |∑ i ∈ D, z i| ≤ mass q D := by
    intro D
    apply (abs_sum_le_sum_abs _ D).trans
    apply sum_le_sum
    intro i _
    have v := test_range (hp d) B i
    unfold z
    rw [abs_mul, abs_of_pos (hq.pos i)]
    apply mul_le_of_le_one_right (hq.pos i).le
    exact abs_le.mpr ⟨by linarith [v.1,unit.2], by linarith [v.2,unit.1]⟩
  have sumH : ∑ i ∈ H, z i = 0 := by
    simp only [z,r,mul_sub,sum_sub_distrib,← sum_mul,mix_test]
    rw [show ∑ i ∈ H, q i = mass q H from rfl, mul_div_cancel₀ _ h.ne', sub_self]
  have sumC : ∑ i ∈ C, z i = -(∑ i ∈ A, z i) := by
    rw [show C = H \ A from rfl, sum_sdiff_eq_sub sub, sumH, zero_sub]
  change η * mass q H < |∑ i ∈ A, z i| at fail
  have ma := fail.le.trans (bd A)
  have mc := bd C
  rw [sumC, abs_neg] at mc
  have mb := fail.le.trans mc
  have a := hs.trans_le (next.trans ma)
  have c := hs.trans_le (next.trans mb)
  have add : mass q A + mass q C = mass q H := by
    unfold mass C
    rw [add_comm, sum_sdiff sub]
  have sep : η ≤ |prob q (P d) A B - prob q (P d) H B| := by
    have eq : ∑ i ∈ A, z i = mass q A * (prob q (P d) A B - r) := by
      rw [mul_sub, mix_test, mul_div_cancel₀ _ a.ne']
      simp only [z, mul_sub, sum_sub_distrib, ← sum_mul, mass]
    rw [eq,abs_mul,abs_of_pos a] at fail
    apply le_of_mul_le_mul_left _ a
    change _ ≤ mass q A * |prob q (P d) A B - r|
    linarith only [fail, congrArg (fun w => η * w) add,mul_pos he c]
  have inc := increment u P sub h a c
  have co := separation hu size he tiny sp hh (next.trans ma) d B sep
  by_cases ok : energy u q P H + u * η^3 / 4 ≤ energy u q P A
  · exact ⟨A,ma,ok⟩
  refine ⟨C,mb,?_⟩
  apply le_of_mul_le_mul_left _ c
  change mass q H * _ + _ ≤ _ + mass q C * energy u q P C at inc
  linarith only [inc,mul_le_mul_of_nonneg_left co a.le,
    mul_le_mul_of_nonneg_right ma (show 0 ≤ u*η^2/4 by positivity),
    mul_lt_mul_of_pos_left (lt_of_not_ge ok) a,
    congrArg (fun w => w * (energy u q P H + u * η^3 / 4)) add]

theorem select_group (hq : Law q) (hp : ∀ d, Contacts (P d))
    (hu : 0 < u) (size : (Fintype.card V:ℝ) = u)
    (hs : 0 < s) (he : 0 < η) (he' : η ≤ 1)
    (tiny : 128*s^7 ≤ η) (sp : Spread u s q P)
    (M : ℕ) (cap : 512 < (M:ℝ)*η^3/4) (low : 2*s ≤ η^M) :
    ∃ H, 2*s ≤ mass q H ∧ Good η q P H := by
  by_contra! fail
  have ind : ∀ m : ℕ, m ≤ M → ∃ H, η^m ≤ mass q H ∧
      (m:ℝ) * (u*η^3/4) ≤ energy u q P H := by
    intro m
    induction m with
    | zero =>
      intro _
      have eq : mass q univ = 1 := hq.total
      refine ⟨univ, by rw [eq,pow_zero], ?_⟩
      rw [Nat.cast_zero, zero_mul]
      exact (energy_bounds hq hp hu (by rw [eq]; norm_num)).1
    | succ m ih =>
      intro hm
      obtain ⟨H,h,e⟩ := ih (Nat.le_of_succ_le hm)
      have h1 := low.trans ((pow_le_pow_of_le_one he.le he' (Nat.le_of_succ_le hm)).trans h)
      have h2 := low.trans (pow_le_pow_of_le_one he.le he' hm)
      rw [pow_succ'] at h2
      have g := mul_le_mul_of_nonneg_left h he.le
      obtain ⟨A,a,b⟩ := improve hq hp hu size hs he tiny sp
        (by linarith : s ≤ mass q H) (by linarith) (fail H h1)
      refine ⟨A,by rw [pow_succ']; exact g.trans a,?_⟩
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (add_le_add e le_rfl).trans b
  obtain ⟨H,h,e⟩ := ind M le_rfl
  have pos : 0 < mass q H := (pow_pos he _).trans_le h
  linarith only [mul_lt_mul_of_pos_left cap hu,e,(energy_bounds hq hp hu pos).2]

omit [Fintype V] in
theorem spread_of_deviation (hq : Law q) (hs : 0 < s)
    (u : ℝ) (f : Finset V → I → ℝ)
    (dom : ∀ d B i, testMass (P d) B i ≤ 32 * f B i)
    (dev : ∀ B, ∑ i, q i * |f B i - (B.card:ℝ)/u| ≤ s^8) :
    Spread u s q P := by
  intro H h d B
  rw [mix_test, div_le_iff₀ (hs.trans_le h)]
  have e := (sum_le_sum_of_subset_of_nonneg (subset_univ H) fun i _ _ =>
    mul_nonneg (hq.pos i).le (abs_nonneg (f B i - (B.card:ℝ)/u))).trans (dev B)
  have pt : ∀ i, q i * testMass (P d) B i ≤
      32 * (q i * ((B.card:ℝ)/u) + q i * |f B i - (B.card:ℝ)/u|) := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (dom d B i) (hq.pos i).le,
      mul_le_mul_of_nonneg_left (le_abs_self (f B i - (B.card:ℝ)/u)) (hq.pos i).le]
  have hh := sum_le_sum (s := H) fun i _ => pt i
  rw [← mul_sum, sum_add_distrib, ← sum_mul] at hh
  unfold mass at h ⊢
  linarith only [hh,e,mul_le_mul_of_nonneg_right h (show 0 ≤ s^7 by positivity)]

set_option exponentiation.threshold 2048

def eta : ℝ := 1 / 2^280
def rounds : ℕ := 2^1142
def scaleS : ℝ := (1/((2:ℕ):ℝ))^(300*(rounds+1))

theorem selection (hq : Law q) (hp : ∀ d, Contacts (P d)) (hu : 0 < u)
    (size : (Fintype.card V:ℝ) = u) (f : Finset V → I → ℝ)
    (dom : ∀ d B i, testMass (P d) B i ≤ 32 * f B i)
    (dev : ∀ B, ∑ i, q i * |f B i - (B.card:ℝ)/u| ≤ scaleS^8) :
    ∃ H, 2*scaleS ≤ mass q H ∧ Good eta q P H := by
  have hs : 0 < scaleS := by unfold scaleS; positivity
  have ht : 0 < eta := by unfold eta; positivity
  have lo : 2 * scaleS ≤ eta^rounds := by
    have e : eta = (1/2:ℝ)^280 := by norm_num [eta]
    rw [e, ← pow_mul]
    have h : 280 * rounds + 1 ≤ 300 * (rounds + 1) := by omega
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
    rw [pow_succ] at hh
    unfold scaleS
    rw [Nat.cast_ofNat]
    linarith only [hh]
  have st : scaleS ≤ (1/2:ℝ)^300 := by
    unfold scaleS
    rw [Nat.cast_ofNat]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  have tiny : 128*scaleS^7 ≤ eta := by
    have hs1 : scaleS ≤ 1 := st.trans (by norm_num)
    have hh : scaleS^7 ≤ scaleS^1 := pow_le_pow_of_le_one hs.le hs1 (by decide)
    rw [pow_one] at hh
    exact (mul_le_mul_of_nonneg_left (hh.trans st) (by norm_num : (0:ℝ) ≤ 128)).trans
      (by norm_num [eta])
  exact select_group hq hp hu size hs ht (by norm_num [eta]) tiny
    (spread_of_deviation hq hs u f dom dev) rounds (by norm_num [eta,rounds]) lo

end DP
