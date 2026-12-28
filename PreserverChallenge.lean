module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Finset.Sort

/-!
# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

Qian Peng and Peiwei Wu, version 1.0.1. We count arcs in a spanning subgraph.
Write n for the number of vertices and p for the size of a finite demand set.
The first two claims quantify their constants before the graph. Proposition 3
controls the weighted count on every nonempty vertex subset. The last claim
exhibits the common exponent and both conditions on large orders.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP

/-- Directed arcs have two endpoints and a nonnegative real length. Loops and parallel arcs are allowed. -/
structure Graph (V E : Type*) where
  tail : E → V
  head : E → V
  w : E → ℝ
  nonneg : ∀ e, 0 ≤ w e

section
variable {V E : Type*} (G : Graph V E)

/-- A directed walk is empty at its starting vertex or begins with an incident arc followed by a walk. -/
inductive Walk (G : Graph V E) : V → V → List E → Prop where
  | nil (x : V) : Walk G x x []
  | cons (e : E) {l : List E} {y : V} :
      Walk G (G.head e) y l → Walk G (G.tail e) y (e::l)

/-- Sum of the original lengths along the list, counting repetitions. -/
def lengthOf (l : List E) : ℝ := (l.map G.w).sum

/-- Infimum of lengths of walks using arcs in T. The empty infimum is infinity in ENNReal. -/
def distance (T : Finset E) (x y : V) : ENNReal :=
  sInf {r | ∃ l, Walk G x y l ∧ (∀ e ∈ l, e ∈ T) ∧ ENNReal.ofReal (lengthOf G l) = r}

variable [Fintype E]

/-- Keeping T on the same vertices preserves the full graph distance of every ordered demand. -/
def Preserves (D : Finset (V × V)) (T : Finset E) :=
  ∀ z ∈ D, distance G T z.1 z.2 = distance G univ z.1 z.2

/-- Some preserving set T has cardinality at most the given real bound. -/
def Admits (D : Finset (V × V)) (bound : ℝ) :=
  ∃ T, Preserves G D T ∧ (T.card:ℝ) ≤ bound

/-- For each specified unordered pair, the two directed distances have the same sum as before. -/
def Roundtrip (D : Finset (Sym2 V)) (T : Finset E) :=
  ∀ x y, s(x,y) ∈ D → distance G T x y + distance G T y x =
    distance G univ x y + distance G univ y x

variable [Fintype V]

/-- The inclusive range from the square root of n to n raised to the power 3/2. -/
def inRange (n p : ℕ) :=
  (n:ℝ) ^ ((1:ℝ)/2) ≤ p ∧ (p:ℝ) ≤ (n:ℝ) ^ ((3:ℝ)/2)

/-- The scale n^(1−ε) times the square root of p, before the constant factor. -/
def budget (ε : ℝ) (n p : ℕ) := (n:ℝ) ^ (1-ε) * Real.sqrt p

end

/-! ## Tie breaking and ownership -/

section
variable {V E : Type*} {G : Graph V E} {x y : V} {l k : List E}

variable [Fintype E]

/-- A fixed bijective numbering of the finite arc type starting at zero. -/
def number (E : Type*) [Fintype E] (e : E) : ℕ := (Fintype.equivFin E e).val

/-- Sum of powers of two indexed by arc numbers. On a simple path it encodes the arc set. -/
def bits (l : List E) := ((l.map (number E)).map (fun i => (2:ℕ)^i)).sum

/-- Lexicographic key comparing original length, arc count and finally the binary sum. -/
def rank (G : Graph V E) (l : List E) : ℝ ×ₗ ℕ ×ₗ ℕ :=
  toLex (lengthOf G l,toLex (l.length,bits l))

/-- A directed walk whose key is minimal among all walks with the same endpoints. -/
def Optimal (G : Graph V E) (x y : V) (l : List E) :=
  Walk G x y l ∧ ∀ t, Walk G x y t → rank G l ≤ rank G t

/-- Choose the minimum key when reachable and the empty list as a placeholder otherwise. -/
def Chosen (G : Graph V E) (d : V × V) (l : List E) :=
  if ∃ k, Walk G d.1 d.2 k then Optimal G d.1 d.2 l else l = []

end

section
variable {I V E : Type*} [Fintype I] [Fintype V] [Fintype E]
  (G : Graph V E)

/-- The union of the arc sets of all indexed lists. -/
def covered (paths : I → List E) : Finset E := univ.biUnion fun i => (paths i).toFinset

/-- Indices of lists containing a given arc. -/
def uses (paths : I → List E) (e : E) := univ.filter fun i => e ∈ paths i

variable [LinearOrder I]

/-- Least user of a covered arc. Membership in the union supplies the witness for the minimum. -/
def owner (paths : I → List E) (e : ↥(covered paths)) : I :=
  (uses paths e).min' (by
    obtain ⟨i,_,he⟩ := mem_biUnion.mp e.property
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp he⟩⟩)

/-- Covered arcs owned by index i. -/
def assigned (paths : I → List E) (i : I) :=
  univ.filter fun e : ↥(covered paths) => owner paths e = i

/-- Set of head vertices of the arcs owned by i. Chosen paths have distinct heads. -/
def heads (paths : I → List E) (i : I) :=
  (assigned paths i).image fun e => G.head e.val

end

/-! ## Constants and the extremal sum -/

set_option exponentiation.threshold 2048

/-- The upper limit M on successive splits in the selection argument. -/
def rounds : ℕ := 2^1142

/-- The mass scale s = 2^(−300(M+1)). -/
def scaleS : ℝ := (1/((2:ℕ):ℝ))^(300*(rounds+1))

/-- The exponent perturbation δ = s^24. -/
def delta : ℝ := scaleS ^ 24

/-- The positive saving ε = 2^(−7200(2^1142+1))/24. -/
def epsilon : ℝ := delta / ((24:ℕ):ℝ)

/-- Both large-order inequalities of the paper. The first inequality alone is insufficient. -/
def threshold (n : ℕ) := 2^2048 ≤ n ∧ (n:ℝ)^(-delta/((16:ℕ):ℝ)) ≤ delta/((16:ℕ):ℝ)

/-- Weight of a list with r owned heads in a set of size u. Counts below two contribute zero. -/
def weight (p δ u r : ℝ) :=
  if ((2:ℕ):ℝ) ≤ r then min (r ^ (((2:ℕ):ℝ) + δ) / u ^ 2)
    (r ^ (((2:ℕ):ℝ) - δ) / (p ^ δ * u ^ (((2:ℕ):ℝ) - ((2:ℕ):ℝ) * δ))) else 0

section
variable {I V : Type*} [Fintype I] {p δ R : ℝ} {L : I → Finset V} {U : Finset V}

/-- Sum F(U) of the list weights after intersection with U. -/
def score (p δ : ℝ) (L : I → Finset V) (U : Finset V) :=
  ∑ i, weight p δ U.card (L i ∩ U).card

end

/-- Strict upper bound T for the extremal sum, with vertex count n and demand count p. -/
def target (n p : ℝ) := (n / Real.sqrt p)^delta * n^(-delta/((8:ℕ):ℝ))

section
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Under the two size conditions and the demand range, every chosen family
has F(U) strictly below T for every nonempty U. Only the cardinality of D constrains d. -/
def extremalFor (G : Graph V E) (D : Finset (V × V)) (d : Fin D.card → V × V) :=
  threshold (Fintype.card V) → inRange (Fintype.card V) D.card →
  ∀ paths : Fin D.card → List E, (∀ i, Chosen G (d i) (paths i)) →
  ∀ U : Finset V, U.Nonempty →
    score D.card delta (heads G paths) U < target (Fintype.card V) D.card

end

/-! ## Statements in comparison order -/

universe u v

/-- Theorem 1. One positive exponent works for all finite graphs. The ordered bound
has coefficient 3 above a uniform cutoff and an absolute coefficient at every positive order. -/
theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (V × V)), 1 ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        (n₀ ≤ Fintype.card V → Admits G D (((3:ℕ):ℝ) * budget ε (Fintype.card V) D.card)) ∧
        Admits G D (C * budget ε (Fintype.card V) D.card) := by sorry

/-- Corollary 2. Above a uniform cutoff, coefficient 6 suffices for the sums of
directed distances on the specified unordered pairs, allowing infinite sums. -/
theorem corollary_two :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)
        (D : Finset (Sym2 V)), n₀ ≤ Fintype.card V → inRange (Fintype.card V) D.card →
        ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget ε (Fintype.card V) D.card := by sorry

section
variable {I V E : Type*} [Fintype I] [Fintype V] [Fintype E] [LinearOrder I]

/-- Proposition 3. The strict extremal estimate holds for any indexed pairs d,
including an enumeration of D. Repetitions are permitted in d. -/
theorem proposition_three (G : Graph V E) (D : Finset (V × V)) (d : Fin D.card → V × V) :
    extremalFor G D d := by sorry

end

/-- Joint witnesses for Theorem 1 and Corollary 2. The fixed exponent works with
coefficients 3 and 6 under the threshold predicate, and with 3 + n₀² for ordered demands
at every positive order. Every n at least n₀ satisfies the predicate. -/
theorem explicit_bounds :
    0 < epsilon ∧ ∃ n₀ : ℕ, 2^2048 ≤ n₀ ∧ (∀ n ≥ n₀, threshold n) ∧
      ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
        (∀ D : Finset (V × V), 1 ≤ Fintype.card V → inRange (Fintype.card V) D.card →
          (threshold (Fintype.card V) → Admits G D (((3:ℕ):ℝ) * budget epsilon (Fintype.card V) D.card)) ∧
          Admits G D ((((3:ℕ):ℝ) + (n₀:ℝ)^2) * budget epsilon (Fintype.card V) D.card)) ∧
        (∀ D : Finset (Sym2 V), threshold (Fintype.card V) → inRange (Fintype.card V) D.card →
          ∃ T, Roundtrip G D T ∧ (T.card:ℝ) ≤ ((6:ℕ):ℝ) * budget epsilon (Fintype.card V) D.card) := by sorry

end DP
