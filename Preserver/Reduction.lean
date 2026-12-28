module
public import Preserver.Consistency
public import Preserver.Selection

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace DP
def delta : ℝ := scaleS ^ 24
def epsilon : ℝ := delta / ((24:ℕ):ℝ)

def threshold (n : ℕ) := 2^2048 ≤ n ∧ (n:ℝ)^(-delta/((16:ℕ):ℝ)) ≤ delta/((16:ℕ):ℝ)

theorem delta_range : 0 < delta ∧ delta ≤ 1 := by
  unfold delta scaleS
  rw [Nat.cast_ofNat]
  exact ⟨by positivity, pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem eventual_threshold : ∃ n₀ : ℕ, ∀ n ≥ n₀, threshold n := by
  have d := delta_range.1
  obtain ⟨N,hN⟩ := exists_nat_gt ((16/delta) ^ (16/delta))
  refine ⟨max (2^2048) N, fun n hn => ⟨(le_max_left _ _).trans hn,?_⟩⟩
  simp only [Nat.cast_ofNat]
  have ge : N ≤ n := (le_max_right _ _).trans hn
  have le : (16/delta) ^ (16/delta) ≤ (n:ℝ) :=
    hN.le.trans (by exact_mod_cast ge)
  have hi := Real.rpow_le_rpow (by positivity) le (show 0 ≤ delta/16 by positivity)
  rw [← Real.rpow_mul (by positivity),show 16/delta * (delta/16) = 1 by field_simp,
    Real.rpow_one] at hi
  rw [show -delta/16 = -(delta/16) by ring,Real.rpow_neg (by positivity)]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) hi).trans_eq (by field_simp)

variable {V E : Type*} [Fintype V] [Fintype E]

def extremal (G : Graph V E) (D : Finset (V × V)) :=
  threshold (Fintype.card V) → inRange (Fintype.card V) D.card →
  ∀ paths : Fin D.card → List E, (∀ i, Chosen G (demand D i) (paths i)) →
  ∀ U : Finset V, U.Nonempty →
    ∑ i, weight D.card delta U.card ((heads G paths i ∩ U).card) <
      ((Fintype.card V:ℝ) / Real.sqrt D.card)^delta *
        (Fintype.card V:ℝ)^(-delta/8)

theorem large_preserver (G : Graph V E) (D : Finset (V × V))
    (prop3 : extremal G D) (hn : threshold (Fintype.card V))
    (range : inRange (Fintype.card V) D.card) :
    Admits G D (((3:ℕ):ℝ) * budget epsilon (Fintype.card V) D.card) := by
  have pos : 1 ≤ Fintype.card V := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hn.1
  obtain ⟨paths,c⟩ := chosen_family G D
  have ne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; exact pos)
  have m := prop3 hn range paths c univ ne
  simp only [card_univ, inter_univ] at m
  exact from_owned_extremal G D paths (Fintype.card_fin _) pos range
    (fun i => simple_head (chosen_simple (c i))) (chosen_reaches c)
    delta_range.1.le delta_range.2 m

universe u v

theorem main_from_extremal
    (prop3 : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Graph V E) (D : Finset (V × V)), extremal G D) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (V × V)), 1 ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        (n₀ ≤ Fintype.card V → Admits G D (((3:ℕ):ℝ) * budget ε (Fintype.card V) D.card)) ∧
        Admits G D (C * budget ε (Fintype.card V) D.card) := by
  obtain ⟨n₀,t⟩ := eventual_threshold
  have d := delta_range.1
  refine ⟨epsilon, by unfold epsilon; positivity,n₀,((3:ℕ):ℝ)+(n₀:ℝ)^2,by positivity,?_⟩
  intro V E _ _ G D hn r
  have large := fun h => large_preserver G D (prop3 G D) (t _ h) r
  exact ⟨large,all_orders G D (by unfold epsilon; rw [Nat.cast_ofNat]; linarith [delta_range.2]) n₀ hn r large⟩

theorem roundtrip_from_extremal
    (prop3 : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Graph V E) (D : Finset (V × V)), extremal G D) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (Sym2 V)), n₀ ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget ε (Fintype.card V) D.card := by
  obtain ⟨n₀,t⟩ := eventual_threshold
  have d := delta_range.1
  refine ⟨epsilon,by unfold epsilon; positivity,n₀,?_⟩
  intro V E _ _ G D hn r
  apply roundtrip
  intro P eq
  rw [← eq] at r ⊢
  exact large_preserver G P (prop3 G P) (t _ hn) r

end DP
