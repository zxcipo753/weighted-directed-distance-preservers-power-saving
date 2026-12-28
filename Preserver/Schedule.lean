module
public import Preserver.Intervals

@[expose] public section
open Finset
noncomputable section
namespace DP

def depth (n : ℕ) := Nat.clog 2 (n^4)

theorem depth_bound (n : ℕ) : (n:ℝ)^4 ≤ 2^depth n := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n^4)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

set_option exponentiation.threshold 4096
theorem enough {n j : ℕ} (th : threshold n) (hj : j ≤ depth n) :
    32 ≤ width j * radius n := by
  have nbig : (2:ℝ)^2048 ≤ n := by exact_mod_cast th.1
  have nh : (2:ℝ) ≤ n :=
    (pow_one (2:ℝ)).symm.le.trans ((pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 2048)).trans nbig)
  have np : (0:ℝ) < n := by linarith
  have e : (2:ℝ)^(j/512) ≤ (n:ℝ)^((1:ℝ)/64) := by
    apply le_of_pow_le_pow_left₀ (by decide : 512 ≠ 0) (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast np.le, show (1:ℝ)/64 * ↑(512:ℕ) = ↑(8:ℕ) by norm_num,
      Real.rpow_natCast]
    have hi : j ≤ Nat.log 2 (n^4) + 1 := hj.trans (Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self (by decide) _).le)
    have pw : (2:ℝ)^Nat.log 2 (n^4) ≤ (n:ℝ)^4 := by
      have hn : n ≠ 0 := by exact_mod_cast np.ne'
      exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 4 hn)
    calc
      _ ≤ (2:ℝ)^(Nat.log 2 (n^4) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (n:ℝ)^4 * (n:ℝ)^4 := by
        rw [pow_succ]
        apply mul_le_mul pw _ (by norm_num) (by positivity)
        exact nh.trans ((pow_one (n:ℝ)).symm.le.trans
          (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 4)))
      _ = _ := by rw [← pow_add]
  have c : (2:ℝ)^31 ≤ (n:ℝ)^((3:ℝ)/64) := by
    have hh := Real.rpow_le_rpow (by positivity) nbig (by norm_num : (0:ℝ) ≤ 3/64)
    rw [← Real.rpow_natCast_mul (by norm_num),
      show (↑(2048:ℕ):ℝ) * (3/64) = ↑(96:ℕ) by norm_num,Real.rpow_natCast] at hh
    exact (pow_le_pow_right₀ (by norm_num) (by decide : 31 ≤ 96)).trans hh
  unfold width radius
  rw [pow_add,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),← mul_assoc,
    show (32:ℝ)*2^26=2^31 by norm_num]
  exact (mul_le_mul c e (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add np]; norm_num)

def span (j : ℕ) := ∑ k ∈ range j, 512 * width k

theorem span_next (j : ℕ) : span (j+1) = span j + 512*width j := sum_range_succ _ _

theorem span_range (j : ℕ) : 0 ≤ span j ∧ span j ≤ 1/128 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (by norm_num) (width_pos i).le,?_⟩
  have eq : span j + 512 * (1024 - ↑(j % 512)) * width j = 1/128 := by
    induction j with
    | zero => norm_num [span,width]
    | succ j ih =>
      rw [span_next]
      by_cases h : j % 512 = 511
      · have a : (j+1) % 512 = 0 := by omega
        have b : width (j+1) = width j/2 := by
          rw [width,width, show 26+(j+1)/512 = (26+j/512)+1 by omega,pow_succ]
          ring
        rw [h] at ih
        rw [a,b]
        norm_num at ih ⊢
        linarith
      · have a : (j+1) % 512 = j % 512 + 1 := by omega
        have b : width (j+1) = width j := by unfold width; rw [show (j+1)/512 = j/512 by omega]
        rw [a,b,Nat.cast_add,Nat.cast_one]
        linarith
  have h : (↑(j%512):ℝ) ≤ 1024 := by exact_mod_cast (show j%512 ≤ 1024 by omega)
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (width_pos j).le)) eq

abbrev Slot (J : ℕ) := Fin 4 × Bool × Fin (J+1) × Fin 512
def duration {J : ℕ} (s : Slot J) := width s.2.2.1.val

theorem allocation (J : ℕ) : ∑ s : Slot J, duration s ≤ 1/16 := by
  have eq : (∑ i : Fin (J+1), ∑ _ : Fin 512, width i.val) = span (J+1) := by
    simpa [span] using Fin.sum_univ_eq_sum_range (fun k => 512*width k) (J+1)
  simp only [duration,Fintype.sum_prod_type,eq]
  simp only [sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith [(span_range (J+1)).2]

def start (d : Fin 4) : ℝ := if d.val < 2 then d.val / (8:ℝ) else (d.val+4)/(8:ℝ)
def centerStart (d : Fin 4) := start d + 1/32
def centerEnd (d : Fin 4) := start d + 3/32
def offset (j t : ℕ) := span (j+1) - (t:ℝ)*width j
def slotStart (d : Fin 4) (b : Bool) (j t : ℕ) :=
  if b then centerEnd d + offset j (t+1) else centerStart d - offset j t

theorem limits (d : Fin 4) : 0 ≤ start d ∧ start d + 1/8 ≤ 1 := by
  have h : (d.val:ℝ) ≤ 3 := by exact_mod_cast (show d.val ≤ 3 by omega)
  unfold start
  split <;> constructor <;> first | positivity | linarith

theorem offset_next (j t : ℕ) : offset j (t+1) = offset j t - width j := by
  unfold offset
  push_cast
  ring

theorem slot_bounds (d : Fin 4) (b : Bool) (j t : ℕ) (ht : t < 512) :
    0 ≤ slotStart d b j t ∧ slotStart d b j t + width j ≤ 1 := by
  have lo : 0 ≤ offset j (t+1) := by
    rw [offset,span_next]
    have e : (↑(t+1):ℝ) ≤ 512 := by exact_mod_cast ht
    linarith only [(span_range j).1,mul_le_mul_of_nonneg_right e (width_pos j).le]
  have hi : offset j t ≤ 1/128 :=
    (sub_le_self _ (mul_nonneg (by positivity) (width_pos j).le)).trans (span_range _).2
  rw [offset_next] at lo
  obtain ⟨h,k⟩ := limits d
  unfold slotStart centerStart centerEnd
  rw [offset_next]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

end DP
