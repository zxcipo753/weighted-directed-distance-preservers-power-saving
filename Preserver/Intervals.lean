module
public import Preserver.Records
public import Preserver.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace DP
variable {I V : Type*} [LinearOrder I] (r : Records I V)

def cut (n : ℕ) (x : ℝ) := ⌈x*n - 1/2⌉₊
def mark (n : ℕ) (x : ℝ) := min (cut n x) (n-1)
def boundary (x : ℝ) (t i : I) := r.F t (r.data i (mark (r.n i) x))
def block (x y : ℝ) (i : I) :=
  (Ico (cut (r.n i) x) (cut (r.n i) y)).image (r.data i)
def contacts (x y : ℝ) (i : I) (v : V) :=
  if v ∈ block r x y i then 1/((block r x y i).card:ℝ) else 0

theorem cut_le {x : ℝ} (n : ℕ) (h : x ≤ 1) : cut n x ≤ n :=
  Nat.ceil_le.mpr (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem cut_upper {x : ℝ} (n : ℕ) (h : 0 ≤ x) :
    (cut n x:ℝ) ≤ x*n + 1/2 := by
  rcases le_total 0 (x*n - 1/2) with e|e
  · unfold cut
    linarith only [Nat.ceil_lt_add_one e]
  · rw [cut,Nat.ceil_eq_zero.mpr e,Nat.cast_zero]
    positivity

theorem mark_mono (n : ℕ) {x y : ℝ} (h : x ≤ y) : mark n x ≤ mark n y :=
  min_le_min_right _ (Nat.ceil_mono (by gcongr))

theorem block_size {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (i : I) :
    (y-x)*r.n i - 1 ≤ ((block r x y i).card:ℝ) := by
  have inj : Set.InjOn (r.data i) ↑(Ico (cut (r.n i) x) (cut (r.n i) y)) :=
    fun a ha b hb => r.inj i ((mem_Ico.mp ha).2.trans_le (cut_le _ hy))
      ((mem_Ico.mp hb).2.trans_le (cut_le _ hy))
  rw [block,card_image_iff.mpr inj,Nat.card_Ico]
  have lo : (cut (r.n i) y:ℝ) ≤ (↑(cut (r.n i) y - cut (r.n i) x):ℝ) + cut (r.n i) x := by
    exact_mod_cast (show cut (r.n i) y ≤ cut (r.n i) y - cut (r.n i) x + cut (r.n i) x by omega)
  have le : y*r.n i - 1/2 ≤ (cut (r.n i) y:ℝ) := Nat.le_ceil _
  linarith only [lo,le,cut_upper (r.n i) hx]

theorem gap_strict {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (i : I)
    (space : 2 < (y-x)*r.n i) : mark (r.n i) x < mark (r.n i) y := by
  have le : y*r.n i - 1/2 ≤ (cut (r.n i) y:ℝ) := Nat.le_ceil _
  have lt : cut (r.n i) x + 1 < cut (r.n i) y := by
    have a : (cut (r.n i) x:ℝ) + 1 < cut (r.n i) y := by linarith [cut_upper (r.n i) hx]
    exact_mod_cast a
  have := cut_le (r.n i) hy
  unfold mark
  omega

theorem between {x y : ℝ} (hy : y ≤ 1) (i : I) (v : V) (mem : 0 < contacts r x y i v)
    (t : I) :
    r.F t v - boundary r x t i ≤ r.F i v - boundary r x i i ∧
    boundary r y t i - r.F t v ≤ boundary r y i i - r.F i v := by
  have m : v ∈ block r x y i := by
    by_contra hn
    simp [contacts,hn] at mem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  obtain ⟨l,u⟩ := mem_Ico.mp ha
  have le := cut_le (r.n i) hy
  unfold boundary
  constructor
  · exact r.mono _ _ _ _ ((min_le_left _ _).trans l) (u.trans_le le)
  · apply r.mono <;> unfold mark <;> omega

variable [Fintype V]

theorem uniform_block {x y : ℝ} (pos : ∀ i, 0 < (block r x y i).card) :
    Contacts (contacts r x y) := by
  constructor
  · intro i v
    unfold contacts
    split <;> positivity
  · intro i
    unfold contacts
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by exact_mod_cast (pos i).ne')

omit [Fintype V] in
theorem block_mass {x y : ℝ} (i : I) (B : Finset V) :
    testMass (contacts r x y) B i = ((B ∩ block r x y i).card:ℝ)/(block r x y i).card := by
  unfold testMass contacts
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  ring

def proportion (i : I) (B : Finset V) :=
  ((B ∩ (range (r.n i)).image (r.data i)).card:ℝ) / r.n i

theorem block_law {x y b : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hb : 0 < b)
    (len : y-x = b) (size : ∀ i, 2 ≤ b*r.n i) :
    Contacts (contacts r x y) ∧ ∀ B i, testMass (contacts r x y) B i ≤
      2 * proportion r i B / b := by
  have lower (i : I) : b*r.n i ≤ 2*((block r x y i).card:ℝ) := by
    linarith only [size i, len ▸ block_size r hx hy i]
  have pos (i : I) : (0:ℝ) < (block r x y i).card := by linarith [lower i,size i]
  refine ⟨uniform_block r (fun i => by exact_mod_cast pos i),?_⟩
  intro B i
  have sub : block r x y i ⊆ (range (r.n i)).image (r.data i) := by
    apply image_mono
    exact fun a ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le (cut_le _ hy))
  have card : ((B ∩ block r x y i).card:ℝ) ≤ (B ∩ (range (r.n i)).image (r.data i)).card :=
    by exact_mod_cast card_le_card (inter_subset_inter_left sub)
  have np : (0:ℝ) < r.n i := pos_of_mul_pos_right (by linarith [size i] : 0 < b*r.n i) hb.le
  rw [block_mass,proportion]
  have := pos i
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (lower i)
    (show (0:ℝ) ≤ (B ∩ block r x y i).card by positivity),
    mul_le_mul_of_nonneg_right card this.le]

end DP
