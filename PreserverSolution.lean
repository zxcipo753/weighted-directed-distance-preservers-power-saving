module
public import Preserver

/-!
# Exact distance preservers with a common exponent

The public import supplies `DP.main`, `DP.corollary_two` and `DP.proposition_three`.
The following corollary exposes the witnesses used in the two reductions.
-/

@[expose] public section
open scoped Classical
noncomputable section
namespace DP
universe u v

/-- The constants in Theorem 1 and Corollary 2 can be chosen together. -/
theorem explicit_bounds :
    0 < epsilon ∧ ∃ n₀ : ℕ, 2^2048 ≤ n₀ ∧ (∀ n ≥ n₀, threshold n) ∧
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
        (∀ D : Finset (V × V), 1 ≤ Fintype.card V → inRange (Fintype.card V) D.card →
          (threshold (Fintype.card V) → Admits G D (((3:ℕ):ℝ) * budget epsilon (Fintype.card V) D.card)) ∧
          Admits G D ((((3:ℕ):ℝ) + (n₀:ℝ)^2) * budget epsilon (Fintype.card V) D.card)) ∧
        (∀ D : Finset (Sym2 V), threshold (Fintype.card V) → inRange (Fintype.card V) D.card →
          ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget epsilon (Fintype.card V) D.card) := by
  obtain ⟨n₀, t⟩ := eventual_threshold
  have pos : 0 < epsilon := by
    unfold epsilon delta scaleS
    simp only [Nat.cast_ofNat]
    positivity
  have upper : epsilon ≤ 1 := by
    unfold epsilon
    rw [Nat.cast_ofNat]
    linarith [delta_range.2]
  refine ⟨pos, n₀, (t n₀ le_rfl).1, t, ?_⟩
  intro V E _ _ G
  constructor
  · intro D hn r
    have large := fun h => large_preserver G D (extremal_owned G D) h r
    exact ⟨large, all_orders G D upper n₀ hn r (fun h => large (t _ h))⟩
  · intro D hn r
    apply roundtrip
    intro P eq
    rw [← eq] at r ⊢
    exact large_preserver G P (extremal_owned G P) hn r

end DP
