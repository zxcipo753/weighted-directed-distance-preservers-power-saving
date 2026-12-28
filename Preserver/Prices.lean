module
public import Preserver.Atoms

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace DP

theorem finite_priorities {T : Type*} (S : Finset T) (a b : T → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ S, ∀ j ∈ S, a i < a j →
      c * a i + b i < c * a j + b j := by
  let R := (S ×ˢ S).filter fun z => a z.1 < a z.2
  let F := fun z : T × T => (b z.1 - b z.2) / (a z.2 - a z.1)
  let M := insert (0:ℝ) (R.image F)
  have ne : M.Nonempty := ⟨0,by simp [M]⟩
  have h := le_max' M 0 (by simp [M])
  refine ⟨M.max' ne + 1, by linarith, ?_⟩
  intro i hi j hj less
  have mem : (i,j) ∈ R := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,less⟩
  have hh : (b i - b j) / (a j - a i) < M.max' ne + 1 :=
    lt_add_of_le_of_pos (le_max' M (F (i,j)) (mem_insert_of_mem (mem_image_of_mem F mem)))
      (by norm_num)
  linarith only [(div_lt_iff₀ (sub_pos.mpr less)).mp hh]

variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def price (G : Graph V E) (a b : ℝ) (l : List E) :=
  a * lengthOf G l + (b * l.length + bits l)

omit [Fintype V] in
theorem price_add (a b : ℝ) (l r : List E) :
    price G a b (l++r) = price G a b l + price G a b r := by
  simp [price,lengthOf,bits]
  ring

omit [Fintype V] in
theorem single_price (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (e : E) :
    0 < price G a b [e] := by
  have := G.nonneg e
  simp only [price,lengthOf,List.map_singleton,List.sum_singleton,List.length_singleton]
  positivity

theorem price_order :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ l k : List E,
      l.length ≤ Fintype.card V + 1 → k.length ≤ Fintype.card V + 1 →
      rank G l < rank G k → price G a b l < price G a b k := by
  let S := pool E (Fintype.card V + 1)
  obtain ⟨b,hb,mid⟩ := finite_priorities S (fun l => l.length) (fun l => bits l)
  obtain ⟨a,ha,big⟩ := finite_priorities S (lengthOf G) (fun l => b*l.length + bits l)
  refine ⟨a,b,ha,hb,?_⟩
  intro l k hl hk h
  simp only [rank,Prod.Lex.toLex_lt_toLex] at h
  rcases h with h|⟨eq,h|⟨e,t⟩⟩
  · exact big _ (pool_mem hl) _ (pool_mem hk) h
  · unfold price
    rw [eq]
    exact add_lt_add_right (mid _ (pool_mem hl) _ (pool_mem hk) (by exact_mod_cast h)) _
  · unfold price
    rw [eq,e]
    gcongr

variable {G} {x y : V} {l : List E}

theorem short (h : Optimal G x y l) : l.length ≤ Fintype.card V := by
  have b := (List.nodup_cons.mp (optimal_simple h)).2.length_le_card
  rwa [List.length_map] at b

theorem cost_strict {a b : ℝ} (order : ∀ l k : List E,
      l.length ≤ Fintype.card V + 1 → k.length ≤ Fintype.card V + 1 →
      rank G l < rank G k → price G a b l < price G a b k)
    (o : Optimal G x y l) {t : List E} (w : Walk G x y t)
    (len : t.length ≤ Fintype.card V + 1) (ne : l ≠ t) :
    price G a b l < price G a b t := by
  apply order _ _ (Nat.le_succ_of_le (short o)) len
  apply lt_of_le_of_ne (o.2 _ w)
  intro eq
  exact (ne (unique_walk o ⟨w,fun k h => eq ▸ o.2 k h⟩))

def penalty (l t : List E) : ℝ := ((t.filter fun e => decide (e ∉ l)).length : ℝ)

theorem adjust {I : Type*} [Fintype I] (G : Graph V E) (paths : I → List E) :
    ∃ cost : E → ℝ, (∀ e, 0 < cost e) ∧ ∀ i, ∃ val : List E → ℝ,
      (∀ t e, val (t ++ [e]) ≤ val t + cost e ∧
        (val (t ++ [e]) = val t + cost e ↔ e ∈ paths i)) ∧
      ∀ x y l, Optimal G x y l → ∀ t, Walk G x y t → t.length ≤ Fintype.card V + 1 →
        val l ≤ val t := by
  obtain ⟨a,b,ha,hb,order⟩ := price_order G
  let S := pool E (Fintype.card V+1)
  let P := fun u : I × List E => price G a b u.2
  let F := fun u : I × List E => -penalty (paths u.1) u.2
  obtain ⟨c,hc,lt⟩ := finite_priorities (univ ×ˢ S) P F
  refine ⟨fun e => c * price G a b [e],fun e => mul_pos hc (single_price G a b ha hb e),?_⟩
  intro i
  refine ⟨fun t => c * price G a b t + -penalty (paths i) t,?_,?_⟩
  · intro t e
    by_cases h : e ∈ paths i
    · simp [penalty,price_add,h,mul_add]
      constructor <;> linarith
    · simp [penalty,price_add,h,mul_add]
      constructor <;> linarith
  · intro x y l o t w len
    by_cases eq : l = t
    · rw [eq]
    have p : (i,l) ∈ (univ : Finset I) ×ˢ S :=
      mem_product.mpr ⟨mem_univ _,pool_mem (Nat.le_succ_of_le (short o))⟩
    have q : (i,t) ∈ (univ : Finset I) ×ˢ S := mem_product.mpr ⟨mem_univ _,pool_mem len⟩
    exact (lt _ p _ q (cost_strict order o w len eq)).le

omit [Fintype V] in
theorem chosen_nonempty {d : V × V} (h : Chosen G d l) {e : E} (he : e ∈ l) :
    Optimal G d.1 d.2 l := by
  unfold Chosen at h
  split at h
  · exact h
  · simp [h] at he

theorem price_potentials {I : Type*} [Fintype I] (G : Graph V E) (d : I → V × V)
    (paths : I → List E) (ch : ∀ i, Chosen G (d i) (paths i)) :
    ∃ (F : I → V → ℝ) (cost : E → ℝ), (∀ e, 0 < cost e) ∧ ∀ i e,
      F i (G.head e) - F i (G.tail e) ≤ cost e ∧
      (F i (G.head e) - F i (G.tail e) = cost e ↔ e ∈ paths i) := by
  obtain ⟨cost,pos,vals⟩ := adjust G paths
  have one : ∀ i, ∃ f : V → ℝ, ∀ e, f (G.head e) - f (G.tail e) ≤ cost e ∧
      (f (G.head e) - f (G.tail e) = cost e ↔ e ∈ paths i) := by
    intro i
    obtain ⟨val,ap,best⟩ := vals i
    let s := (d i).1
    let reach := fun v => ∃ k, Walk G s v k
    have sel : ∀ v, ∃ l, reach v → Optimal G s v l := by
      intro v
      by_cases h : reach v
      · obtain ⟨k,w⟩ := h
        obtain ⟨a,b⟩ := choose_path w
        exact ⟨a,fun _ => b⟩
      · exact ⟨[],fun he => (h he).elim⟩
    choose r opt using sel
    let T := (univ : Finset V).image (fun v => val (r v))
    have ne : T.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ s)⟩
    let M := T.max' ne
    let f := fun v => if reach v then val (r v) else M
    have good : ∀ {v k}, Optimal G s v k → f v = val k := by
      intro v k h
      have rv : reach v := ⟨_,h.1⟩
      unfold f
      rw [ite_eq_left rv,unique_walk (opt v rv) h]
    have ub (v : V) : f v ≤ M := by
      unfold f
      split
      · exact le_max' T _ (mem_image_of_mem _ (mem_univ v))
      · exact le_rfl
    refine ⟨f,?_⟩
    intro e
    by_cases he : e ∈ paths i
    · have o := chosen_nonempty (ch i) he
      obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp he
      rw [eq] at o
      obtain ⟨a,b⟩ := split_arc o.1
      have x : Optimal G s (G.tail e) u :=
        subpath (a := []) (b := e::v) o (.nil _) a (.cons e b)
      have y : Optimal G s (G.head e) (u ++ [e]) :=
        subpath (a := []) (b := v) (by simpa using o) (.nil _)
          (append_walk a (.cons _ (.nil _))) b
      rw [good x,good y,(ap u e).2.mpr he,add_sub_cancel_left]
      simp [he]
    have lt : f (G.head e) - f (G.tail e) < cost e := by
      by_cases rs : reach (G.tail e)
      · have w := opt _ rs
        have extended := append_walk w.1 (Walk.cons e (.nil _))
        have endp := opt (G.head e) ⟨_,extended⟩
        have len : (r (G.tail e) ++ [e]).length ≤ Fintype.card V + 1 := by
          simpa using short w
        have val_le := best _ _ _ endp _ extended len
        have lt := lt_of_le_of_ne (ap (r (G.tail e)) e).1
          (mt (ap (r (G.tail e)) e).2.mp he)
        rw [good endp,good w]
        linarith
      · have hh : f (G.tail e) = M := ite_eq_right rs
        rw [hh]
        linarith only [ub (G.head e),pos e]
    exact ⟨lt.le,iff_of_false lt.ne he⟩
  choose F h using one
  exact ⟨F,cost,pos,h⟩

end DP
