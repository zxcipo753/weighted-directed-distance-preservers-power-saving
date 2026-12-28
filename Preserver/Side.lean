module
public import Preserver.Sweep

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [Fintype I] [Fintype V]
variable {μ : I → ℝ} {K : I → I → ℝ} {P : I → V → ℝ}
def step (K : I → I → ℝ) (f : I → ℝ) (i : I) := ∑ j, K i j * f j

theorem step_density (k : Kernel μ K) {f : I → ℝ} (d : Density μ f) :
    Density μ (step K f) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (k.nn i j) (d.1 j), ?_⟩
  simp only [step, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, k.stat, d.2]

theorem psd (h : Law μ) (p : Contacts P) (x : I → ℝ) :
    0 ≤ flow μ (switch μ P) (fun i j => x i * x j) := by
  have eq : flow μ (switch μ P) (fun i j => x i * x j) =
      ∑ v, (output μ P x v)^2 / load μ P v := by
    simp only [flow, switch, output, sq, div_eq_mul_inv, mul_sum, sum_mul]
    conv => rhs; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv => rhs; rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring
  rw [eq]
  exact sum_nonneg fun v _ => div_nonneg (sq_nonneg _) (load_nn h p v)

theorem energy_eq (k : Kernel μ K) (f : I → ℝ) :
    variation μ K f = 2 * normSq μ f - 2 * flow μ K (fun i j => f i * f j) := by
  have fl := flow_left k (fun i => f i ^ 2)
  have fr := flow_right k (fun i => f i ^ 2)
  have alg : ∀ i j, (f i - f j)^2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) :=
    fun i j => by ring
  simp only [variation, normSq, flow, alg, mul_sub, mul_add, mul_left_comm (_ * _) (2:ℝ),
    sum_sub_distrib, sum_add_distrib, ← mul_sum] at fl fr ⊢
  linarith

theorem energy_nn (h : Law μ) (k : Kernel μ K) (f : I → ℝ) : 0 ≤ variation μ K f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h.pos i).le (k.nn i j)) (sq_nonneg _)

theorem decrease (h : Law μ) (p : Contacts P) (f : I → ℝ) :
    2 * normSq μ (step (switch μ P) f) + variation μ (switch μ P) f ≤ 2 * normSq μ f := by
  let T := switch μ P
  let g := step T f
  have k := switch_kernel h p
  have e := energy_nn h k g
  rw [energy_eq k] at e
  have fg : flow μ T (fun i j => g i * f j) = normSq μ g := by
    unfold flow normSq
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    conv => rhs; arg 2; arg 2; unfold g step
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have gf : flow μ T (fun i j => f i * g j) = normSq μ g := by
    rw [← fg]
    unfold flow
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show μ j * T j i = μ i * T i j from balance μ P j i]
    dsimp
    ring
  rw [energy_eq k]
  have n := psd h p (fun i => f i - g i)
  change 2 * normSq μ g + (2 * normSq μ f - 2 * flow μ T (fun i j => f i * f j)) ≤ _
  change 0 ≤ flow μ T (fun i j => (f i - g i) * (f j - g j)) at n
  change 0 ≤ 2 * normSq μ g - 2 * flow μ T (fun i j => g i * g j) at e
  simp only [flow, mul_sub, sub_mul, sum_sub_distrib] at n e fg gf ⊢
  linarith

theorem trunc_bound {α : ℝ} (ha : 0 < α) (h : Law μ) (k : Kernel μ K)
    (esc : Escapes μ K α) {f : I → ℝ} (d : Density μ f) :
    normSq μ f ≤ 64 * variation μ K f + 2 / α := by
  let g := fun i => max (f i - 1 / α) 0
  let A := univ.filter fun i => 0 < g i ^ 2
  have small : ∑ i ∈ A, μ i ≤ α := by
    calc
      _ ≤ ∑ i ∈ A, μ i * f i * α := by
        refine sum_le_sum fun i hi => ?_
        have hp : 0 < g i ^ 2 := (mem_filter.mp hi).2
        have hi' : 1 / α ≤ f i := by
          by_contra! ht
          unfold g at hp
          rw [max_eq_right (sub_nonpos.mpr ht.le)] at hp
          norm_num at hp
        rw [mul_assoc]
        exact le_mul_of_one_le_right (h.pos i).le ((div_le_iff₀ ha).mp hi')
      _ ≤ ∑ i, μ i * f i * α := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => mul_nonneg (mul_nonneg (h.pos i).le (d.1 i)) ha.le
      _ = _ := by rw [← sum_mul, d.2, one_mul]
  have v : variation μ K g ≤ variation μ K f := by
    apply flow_mono h k
    intro i j
    unfold g
    rcases le_total (f i - 1 / α) 0 with hi|hi <;>
      rcases le_total (f j - 1 / α) 0 with hj|hj
    · rw [max_eq_right hi, max_eq_right hj, sub_self, zero_pow (by decide)]
      exact sq_nonneg _
    · rw [max_eq_right hi, max_eq_left hj]
      nlinarith [mul_nonneg (neg_nonneg.mpr hi) hj, sq_nonneg (f i - 1 / α)]
    · rw [max_eq_left hi, max_eq_right hj]
      nlinarith [mul_nonneg hi (neg_nonneg.mpr hj), sq_nonneg (f j - 1 / α)]
    · rw [max_eq_left hi, max_eq_left hj, sub_sub_sub_cancel_right]
  have gg := sweep h k esc g small
  have nn : normSq μ f ≤ normSq μ g + 2 / α := by
    calc
      _ ≤ ∑ i, (μ i * g i ^ 2 + μ i * f i * (2 / α)) := by
        refine sum_le_sum fun i _ => ?_
        have point : f i ^ 2 ≤ g i ^ 2 + f i * (2 / α) := by
          have t : 2 / α = 2 * (1 / α) := by ring
          rw [t]
          unfold g
          rcases le_total 0 (f i - 1 / α) with hi|hi
          · rw [max_eq_left hi]
            linarith only [sq_nonneg (1 / α)]
          · rw [max_eq_right hi]
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (d.1 i) hi, sq_nonneg (f i)]
        rw [mul_assoc (μ i), ← mul_add]
        exact mul_le_mul_of_nonneg_left point (h.pos i).le
      _ = _ := by rw [sum_add_distrib, ← sum_mul, d.2, one_mul]; rfl
  linarith only [gg, nn, v]

def alpha (j : ℕ) : ℝ := 1 / 2^(256+j)

def group (μ : I → ℝ) (P : ℕ → I → V → ℝ) (f : I → ℝ) : ℕ → I → ℝ
  | 0 => f
  | t+1 => step (switch μ (P t)) (group μ P f t)

def side (μ : I → ℝ) (P : ℕ → ℕ → I → V → ℝ) (f : I → ℝ) : ℕ → I → ℝ
  | 0 => group μ (P 0) f 512
  | j+1 => side μ P (group μ (P (j+1)) f 512) j

theorem group_norm {j : ℕ} {Q : ℕ → I → V → ℝ} (h : Law μ)
    (ass : ∀ t < 512, Contacts (Q t) ∧ Escapes μ (switch μ (Q t)) (alpha j))
    {f : I → ℝ} (d : Density μ f) (init : normSq μ f ≤ 8 / alpha j) :
    Density μ (group μ Q f 512) ∧ normSq μ (group μ Q f 512) ≤ 4 / alpha j := by
  have ha : 0 < alpha j := by unfold alpha; positivity
  have ind : ∀ t : ℕ, t ≤ 512 → Density μ (group μ Q f t) ∧
      normSq μ (group μ Q f t) ≤ 4 / alpha j ∨
      Density μ (group μ Q f t) ∧ (512 + (t : ℝ)) * normSq μ (group μ Q f t) ≤
        512 * (8 / alpha j) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Or.inr ⟨d, by simp only [group, Nat.cast_zero, add_zero]; linarith⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, esc⟩ := ass t ht
      have k := switch_kernel h p
      have dec := decrease h p (group μ Q f t)
      have en := energy_nn h k (group μ Q f t)
      rw [group]
      rcases ih (Nat.le_of_succ_le ht) with ⟨dt, lo⟩ | ⟨dt, hi⟩
      · exact Or.inl ⟨step_density k dt, by linarith only [lo, dec, en]⟩
      · have dn := step_density k dt
        by_cases lo : normSq μ (group μ Q f t) ≤ 4 / alpha j
        · exact Or.inl ⟨dn, by linarith only [lo, dec, en]⟩
        have tr := trunc_bound ha h k esc dt
        have loss : 512 * normSq μ (step (switch μ (Q t)) (group μ Q f t)) ≤
            511 * normSq μ (group μ Q f t) := by
          have he : 4 / alpha j = 2 * (2 / alpha j) := by ring
          linarith only [tr, he, dec, lo, en]
        right
        refine ⟨dn, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        have mono := mul_le_mul_of_nonneg_left (show
          normSq μ (step (switch μ (Q t)) (group μ Q f t)) ≤
          normSq μ (group μ Q f t) by linarith only [dec, en])
          (show (0:ℝ) ≤ t by positivity)
        linarith only [mono, hi, loss, dec, en]
  rcases ind 512 le_rfl with u | ⟨df, cap⟩
  · exact u
  norm_num at cap
  exact ⟨df, by linarith only [cap, show 8 / alpha j = 2 * (4 / alpha j) by ring]⟩

set_option exponentiation.threshold 1024
theorem side_norm {J : ℕ} {Q : ℕ → ℕ → I → V → ℝ} (h : Law μ)
    (ass : ∀ j ≤ J, ∀ t < 512, Contacts (Q j t) ∧ Escapes μ (switch μ (Q j t)) (alpha j))
    {f : I → ℝ} (d : Density μ f) (init : normSq μ f ≤ 8 / alpha J) :
    Density μ (side μ Q f J) ∧ normSq μ (side μ Q f J) ≤ 2^258 := by
  induction J generalizing f with
  | zero =>
    have hh := group_norm h (ass 0 le_rfl) d init
    rw [side]
    exact ⟨hh.1, hh.2.trans (by norm_num [alpha])⟩
  | succ j ih =>
    rw [side]
    obtain ⟨dn, cap⟩ := group_norm h (ass _ le_rfl) d init
    apply ih (fun i hi => ass i (Nat.le_succ_of_le hi)) dn
    exact cap.trans_eq (by simp only [alpha, ← Nat.add_assoc, pow_succ, div_div_eq_mul_div]; ring)

def point (μ : I → ℝ) (i x : I) : ℝ := if i = x then 1 / μ i else 0

theorem side_from_point {J : ℕ} {Q : ℕ → ℕ → I → V → ℝ} (h : Law μ)
    (ass : ∀ j ≤ J, ∀ t < 512, Contacts (Q j t) ∧ Escapes μ (switch μ (Q j t)) (alpha j))
    (i : I) (atom : 1 / μ i ≤ 2^J) :
    Density μ (side μ Q (point μ i) J) ∧ normSq μ (side μ Q (point μ i) J) ≤ 2^258 := by
  have hi := h.pos i
  apply side_norm h ass
  · constructor
    · intro x
      unfold point
      split <;> positivity
    · simp [point, mul_ite, hi.ne']
  · have eq : normSq μ (point μ i) = 1 / μ i := by
      simp [normSq, point, ite_pow, mul_ite]
      field_simp
    rw [eq]
    refine atom.trans ?_
    simp only [alpha, div_div_eq_mul_div, div_one, pow_add]
    have : 0 < (2:ℝ)^J := by positivity
    norm_num
    linarith

end DP
