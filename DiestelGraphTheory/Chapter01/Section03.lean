import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ENat.Lattice

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The inner vertices of a walk/path `p` (all vertices in `p.support` except the endpoints).
Note: For a path (`p.IsPath`) of length ≥ 1, this coincides with `p.support \ {u, v}`. -/
def Walk.innerVerts {u v : V} (p : G.Walk u v) : List V :=
  p.support.tail.dropLast

/-- **Diestel Section 1.3 — `A`-`B` path**:
A path `p` from `u` to `v` with `u ∈ A`, `v ∈ B`, and all inner vertices outside `A ∪ B`. -/
def Walk.IsABPath (A B : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ∈ A ∧ v ∈ B ∧ ∀ x ∈ p.innerVerts, x ∉ A ∧ x ∉ B

/-- **Diestel Section 1.3 — Independent paths**:
Two paths `p₁` and `p₂` are independent if they share no inner vertices.
(Usually applied when `p₁` and `p₂` share the same endpoints `u` and `v`.) -/
def Walk.AreIndependent {u₁ v₁ u₂ v₂ : V} (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂) : Prop :=
  p₁.IsPath ∧ p₂.IsPath ∧ List.Disjoint p₁.innerVerts p₂.innerVerts

/-- **Diestel Section 1.3 — `H`-path**:
For a subgraph `H : G.Subgraph`, a nontrivial path `p` (length ≥ 1) whose endpoints lie
in `H.verts` and whose inner vertices are all outside `H.verts`. -/
def Walk.IsHPath (H : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ u ∈ H.verts ∧ v ∈ H.verts ∧
  (∀ x ∈ p.innerVerts, x ∉ H.verts) ∧ ∀ e ∈ p.edges, e ∉ H.edgeSet

/-- **Diestel Section 1.3 — Circumference**:
The supremum of the lengths of all cycles in `G` (returns `0` in `ℕ∞` if `G` is acyclic,
matching `sSup` on `ℕ∞`, and `⊤` if `G` contains arbitrarily long cycles). -/
noncomputable def circumference (G : SimpleGraph V) : ENat :=
  sSup {n : ENat | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.length : ENat) = n}

lemma exists_path_neighborFinset_subset_support
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      G.neighborFinset v ⊆ p.support.toFinset.erase v := by
  classical

  -- Define L, the set of path lengths, and show it is not empty
  let L : Finset ℕ := (Finset.Iic (Fintype.card V)).filter fun k =>
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k
  have hL_nonempty : L.Nonempty := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), ?_⟩⟩
    exact ⟨u₀, u₀, Walk.nil, Walk.IsPath.nil, rfl⟩

  -- Extract a maximum-length path p
  have hmax_mem : L.max' hL_nonempty ∈ L := Finset.max'_mem L hL_nonempty
  obtain ⟨_, u, v, p, hp, hlen⟩ := Finset.mem_filter.mp hmax_mem
  refine ⟨u, v, p, hp, ?_⟩

  -- Every neighbor of v is in p
  intro w hw
  rw [mem_neighborFinset] at hw
  rw [Finset.mem_erase, List.mem_toFinset]
  refine ⟨hw.ne', ?_⟩
  by_contra hw_not_mem

  -- Extend p by w and contradict maximality
  have hp' : (p.concat hw).IsPath := hp.concat hw_not_mem hw
  have hlen'_le : (p.concat hw).length ≤ Fintype.card V := by
    have hcard := List.toFinset_card_of_nodup hp'.support_nodup
    rw [Walk.length_support] at hcard
    have hle : (p.concat hw).support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hmemL : (p.concat hw).length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hlen'_le, u, w, p.concat hw, hp', rfl⟩
  have hle_max : (p.concat hw).length ≤ L.max' hL_nonempty := Finset.le_max' L _ hmemL
  have hlen_concat : (p.concat hw).length = p.length + 1 := Walk.length_concat p hw
  omega

/-- **Diestel Proposition 1.3.1 (Part 1)**:
Every non-empty finite graph `G` contains a path of length `δ(G)`. -/
theorem exists_path_length_eq_minDegree
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = G.minDegree := by
  classical
  obtain ⟨u, v, p, hp, hsub⟩ := exists_path_neighborFinset_subset_support G
  have hdeg_le : G.minDegree ≤ p.length := by
    calc
      G.minDegree ≤ G.degree v := G.minDegree_le_degree v
      _ = (G.neighborFinset v).card := rfl
      _ ≤ (p.support.toFinset.erase v).card := Finset.card_le_card hsub
      _ = p.support.toFinset.card - 1 :=
          Finset.card_erase_of_mem (List.mem_toFinset.mpr p.end_mem_support)
      _ = p.length := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
        omega
  refine ⟨u, p.getVert G.minDegree, p.take G.minDegree, hp.take G.minDegree, ?_⟩
  rw [Walk.take_length, Nat.min_eq_left hdeg_le]

/-- Closing a path `p : G.Walk u v` of length at least `2` with an edge `G.Adj v u`
produces a cycle. -/
theorem Walk.IsPath.cons_isCycle_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v u) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h₁ p' =>
    rw [Walk.edges_cons, List.mem_cons]
    rintro (heq | hmem)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h.ne rfl
      · cases p' with
        | nil => simp at hlen
        | cons _ _ =>
          have hnd := hp.of_cons.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support _)
    · have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' (Sym2.eq_swap ▸ hmem))

/-- **Diestel Proposition 1.3.1 (Part 2)**:
Every finite graph `G` with `δ(G) ≥ 2` contains a cycle of length at least `δ(G) + 1`. -/
theorem exists_cycle_length_ge_minDegree_add_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 2 ≤ G.minDegree) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.minDegree + 1 ≤ c.length := by
  classical

  -- Extract the maximal path
  have : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [minDegree_of_subsingleton] at hdeg
  obtain ⟨u, v, p, hp, hsub⟩ := exists_path_neighborFinset_subset_support G

  -- Find the earliest neighbor vi
  let S : Finset ℕ := (Finset.range p.length).filter fun j => G.Adj v (p.getVert j)
  have hS : S.Nonempty := by
    have hpos : 0 < (G.neighborFinset v).card := by
      have := G.minDegree_le_degree v; rw [SimpleGraph.degree] at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hw_adj : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hsub hw)))
    have hj_lt : j < p.length := lt_of_le_of_ne hj fun h => by
      subst h; rw [Walk.getVert_length] at hw_adj; exact hw_adj.ne rfl
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hw_adj⟩⟩
  let i := S.min' hS
  have hi_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hadj : G.Adj v (p.getVert i) := hi_mem.2

  -- Bounding mindegree <- length of path - i
  have hsub_Ico : G.neighborFinset v ⊆ (Finset.Ico i p.length).image p.getVert := by
    intro w hw
    have hw_adj : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hsub hw)))
    have hj_lt : j < p.length := lt_of_le_of_ne hj fun h => by
      subst h; rw [Walk.getVert_length] at hw_adj; exact hw_adj.ne rfl
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hw_adj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨Finset.min'_le S j hjS, hj_lt⟩, rfl⟩
  have hdeg_le : G.minDegree ≤ p.length - i := by
    calc
      G.minDegree ≤ G.degree v := G.minDegree_le_degree v
      _ = (G.neighborFinset v).card := rfl
      _ ≤ ((Finset.Ico i p.length).image p.getVert).card := Finset.card_le_card hsub_Ico
      _ ≤ (Finset.Ico i p.length).card := Finset.card_image_le
      _ = p.length - i := Nat.card_Ico i p.length

  -- Close the cycle and check its length
  refine ⟨v, Walk.cons hadj (p.drop i), ?_, ?_⟩
  · exact (hp.drop i).cons_isCycle_of_two_le_length hadj (by rw [Walk.drop_length]; omega)
  · rw [Walk.length_cons, Walk.drop_length]
    omega

/-- For any vertex `y ≠ u` on a cycle `c : G.Walk u u`, the suffix `c.dropUntil y hy`
is a path. (When `y = u`, `c.dropUntil u hu = c` is the full cycle.) -/
theorem Walk.IsCycle.isPath_dropUntil [DecidableEq V] {u y : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hy : y ∈ c.support) (hyu : y ≠ u) :
    (c.dropUntil y hy).IsPath := by
  rw [Walk.isPath_def]
  have h1 : c.support = (c.takeUntil y hy).support ++ (c.dropUntil y hy).support.tail := by
    conv_lhs => rw [← Walk.take_spec c hy]
    exact Walk.support_append _ _
  have hne1 : (c.takeUntil y hy).support ≠ [] := Walk.support_ne_nil _
  have hlast : (c.takeUntil y hy).support.getLast hne1 = y := Walk.getLast_support _
  have hne2 : (c.dropUntil y hy).support ≠ [] := Walk.support_ne_nil _
  have hhead : (c.dropUntil y hy).support.head hne2 = y := Walk.head_support _
  have hcons : y :: (c.dropUntil y hy).support.tail = (c.dropUntil y hy).support :=
    (congrArg (· :: (c.dropUntil y hy).support.tail) hhead.symm).trans
      (List.cons_head_tail hne2)
  have h2 : (c.takeUntil y hy).support ++ (c.dropUntil y hy).support.tail =
      (c.takeUntil y hy).support.dropLast ++ (c.dropUntil y hy).support := by
    calc
      (c.takeUntil y hy).support ++ (c.dropUntil y hy).support.tail
        = ((c.takeUntil y hy).support.dropLast ++ [(c.takeUntil y hy).support.getLast hne1]) ++
            (c.dropUntil y hy).support.tail := by rw [List.dropLast_append_getLast hne1]
      _ = (c.takeUntil y hy).support.dropLast ++ (y :: (c.dropUntil y hy).support.tail) := by
            rw [hlast, List.append_assoc, List.singleton_append]
      _ = (c.takeUntil y hy).support.dropLast ++ (c.dropUntil y hy).support := by
            rw [hcons]
  have hsupp : c.support =
      (c.takeUntil y hy).support.dropLast ++ (c.dropUntil y hy).support := h1.trans h2
  have hlen_ge : 2 ≤ (c.takeUntil y hy).support.length := by
    rw [Walk.length_support]
    suffices 1 ≤ (c.takeUntil y hy).length by omega
    by_contra h0
    have hlen0 : (c.takeUntil y hy).length = 0 := by omega
    have hu_eq : u = y := by
      have : (c.takeUntil y hy).getVert (c.takeUntil y hy).length = y := Walk.getVert_length _
      rwa [hlen0, Walk.getVert_zero] at this
    exact hyu hu_eq.symm
  have hsuff : List.IsSuffix (c.dropUntil y hy).support c.support.tail := by
    cases hL : (c.takeUntil y hy).support.dropLast with
    | nil =>
      have : ([] : List V).length = (c.takeUntil y hy).support.dropLast.length :=
        congrArg List.length hL.symm
      simp only [List.length_nil, List.length_dropLast] at this
      omega
    | cons a l =>
      rw [hsupp, hL, List.cons_append, List.tail_cons]
      exact List.suffix_append l _
  exact hc.support_nodup.sublist hsuff.sublist

/-- Given two vertices `x, y` in the support of a cycle `c : G.Walk u u`, there exists a
path `q : G.Walk x y` whose support and edges lie inside `c` and `2 * q.length ≤ c.length`. -/
theorem Walk.IsCycle.exists_path_le_half_length [DecidableEq V] {u x y : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.support ⊆ c.support ∧ q.edges ⊆ c.edges ∧
      2 * q.length ≤ c.length := by

  -- handle the case x=y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp [hx], by simp, by simp⟩

  -- Rotate `c` so it starts and ends at `x`.
  let c' : G.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hlen_c' : c'.length = c.length := Walk.length_rotate c x hx
  have hmem_tail : ∀ {w : V} (d : G.Walk w w), d.IsCycle → ∀ z,
       z ∈ d.support ↔ z ∈ d.support.tail := by
    intro w d hd z
    cases d with
    | nil => exact absurd hd Walk.not_isCycle_nil
    | @cons _ w' _ h₁ d' =>
      rw [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun h => h.elim (fun hzw => hzw ▸ Walk.end_mem_support d') id, Or.inr⟩
  have hsupp_c' : ∀ z, z ∈ c'.support ↔ z ∈ c.support := fun z => by
    rw [hmem_tail c' hc' z, hmem_tail c hc z]
    exact (Walk.support_rotate c x hx).mem_iff
  have hedges_c' : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := by
    intro e
    have h1 := Walk.take_spec c hx
    have heq1 : c.edges = (c.takeUntil x hx).edges ++ (c.dropUntil x hx).edges := by
      rw [← Walk.edges_append, h1]
    have heq2 : c'.edges = (c.dropUntil x hx).edges ++ (c.takeUntil x hx).edges :=
      Walk.edges_append _ _
    rw [heq1, heq2, List.mem_append, List.mem_append, or_comm]
  have hy' : y ∈ c'.support := (hsupp_c' y).mpr hy

  -- Take the two `x`-`y` arcs: `p₁ = c'.takeUntil y hy'` and
  --   `p₂ = (c'.dropUntil y hy').reverse`.
  let p₁ : G.Walk x y := c'.takeUntil y hy'
  let p₂ : G.Walk x y := (c'.dropUntil y hy').reverse
  have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hy'
  have hp₂ : p₂.IsPath := (hc'.isPath_dropUntil hy' (Ne.symm hxy)).reverse
  have hsum : p₁.length + p₂.length = c'.length := by
    rw [Walk.length_reverse, ← Walk.length_append, Walk.take_spec c' hy']

  -- pick the shorter of `p₁` and `p₂`
  by_cases hle : p₁.length ≤ p₂.length
  · refine ⟨p₁, hp₁, ?_, ?_, by omega⟩
    · intro z hz
      exact (hsupp_c' z).mp (Walk.support_takeUntil_subset_support c' hy' hz)
    · intro e he
      exact (hedges_c' e).mp (Walk.edges_takeUntil_subset_edges c' hy' he)
  · refine ⟨p₂, hp₂, ?_, ?_, by omega⟩
    · intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact (hsupp_c' z).mp (Walk.support_dropUntil_subset_support c' hy' hz)
    · intro e he
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact (hedges_c' e).mp (Walk.edges_dropUntil_subset_edges c' hy' he)

/-- Two distinct vertices `x, y` on a cycle `c` are joined by two internally disjoint,
edge-disjoint paths `p₁, p₂` contained in `c` whose lengths sum to `c.length`. -/
theorem Walk.IsCycle.exists_two_paths [DecidableEq V] {u x y : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ (p₁ p₂ : G.Walk x y), p₁.IsPath ∧ p₂.IsPath ∧
      p₁.support ⊆ c.support ∧ p₂.support ⊆ c.support ∧
      p₁.edges ⊆ c.edges ∧ p₂.edges ⊆ c.edges ∧
      List.Disjoint p₁.innerVerts p₂.innerVerts ∧
      List.Disjoint p₁.edges p₂.edges ∧
      p₁.length + p₂.length = c.length := by

  -- Rotate `c` to start at `x`, then cut it at `y` into two arcs.
  let d := c.rotate x hx
  have hd : d.IsCycle := hc.rotate hx
  have hy' : y ∈ d.support := (c.mem_support_rotate_iff x hx).mpr hy

  -- Neither vertices (after the start) nor edges repeat between the arcs.
  have hverts : (d.takeUntil y hy').support.tail.Disjoint (d.dropUntil y hy').support.tail :=
    List.disjoint_of_nodup_append <| by
      rw [← Walk.tail_support_append, Walk.take_spec]
      exact hd.support_nodup
  have hedges : (d.takeUntil y hy').edges.Disjoint (d.dropUntil y hy').edges :=
    List.disjoint_of_nodup_append <| by
      rw [← Walk.edges_append, Walk.take_spec]
      exact ((Walk.isCycle_def _).mp hd).1.edges_nodup
  refine ⟨d.takeUntil y hy', (d.dropUntil y hy').reverse, hd.isPath_takeUntil hy',
    (hd.isPath_dropUntil hy' hxy.symm).reverse, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz ↦ (c.mem_support_rotate_iff x hx).mp
      (d.support_takeUntil_subset_support hy' hz)
  · exact fun z hz ↦ (c.mem_support_rotate_iff x hx).mp
      (d.support_dropUntil_subset_support hy' (by simpa using hz))
  · exact fun e he ↦ (c.rotate_edges x hx).mem_iff.mp (d.edges_takeUntil_subset_edges hy' he)
  · exact fun e he ↦ (c.rotate_edges x hx).mem_iff.mp
      (d.edges_dropUntil_subset_edges hy' (by simpa using he))
  · intro z hz₁ hz₂
    simp only [Walk.innerVerts, Walk.support_reverse, List.tail_reverse,
      List.dropLast_reverse, List.mem_reverse] at hz₂
    exact hverts (List.mem_of_mem_dropLast hz₁) ((List.dropLast_sublist _).tail.subset hz₂)
  · exact fun e he₁ he₂ ↦ hedges he₁ (by simpa using he₂)
  · rw [Walk.length_reverse, ← Walk.length_append, Walk.take_spec, Walk.length_rotate]
 
/-- Two indices up to the length of a cycle give the same vertex only if they are equal
or are the two ends of the cycle. -/
theorem Walk.IsCycle.eq_or_ends_of_getVert_eq {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {i j : ℕ} (hi : i ≤ c.length) (hj : j ≤ c.length) (hij : c.getVert i = c.getVert j) :
    i = j ∨ (i = 0 ∧ j = c.length) ∨ (i = c.length ∧ j = 0) := by
  rcases hi.lt_or_eq with hi' | rfl <;> rcases hj.lt_or_eq with hj' | rfl
  · exact Or.inl (hc.getVert_injOn' (show i ≤ c.length - 1 by omega)
      (show j ≤ c.length - 1 by omega) hij)
  · have : i = 0 := hc.getVert_injOn' (show i ≤ c.length - 1 by omega) (Nat.zero_le _)
      (by simpa using hij)
    exact Or.inr (Or.inl ⟨this, rfl⟩)
  · have : j = 0 := hc.getVert_injOn' (show j ≤ c.length - 1 by omega) (Nat.zero_le _)
      (by simpa using hij.symm)
    exact Or.inr (Or.inr ⟨rfl, this⟩)
  · exact Or.inl rfl
 
/-- A walk from `u` to `c.getVert d` using only edges of the cycle `c` has length at least
`min d (c.length - d)`. -/
theorem Walk.IsCycle.min_le_length_of_edges_subset {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {d : ℕ} (hd : d ≤ c.length) (q : G.Walk u (c.getVert d))
    (hq : q.edges ⊆ c.edges) : min d (c.length - d) ≤ q.length := by
  -- A walk along edges of `c` ending at `u` starts within distance `r.length` of `u`.
  have hwalk : ∀ {x w : V} (r : G.Walk x w), w = u → r.edges ⊆ c.edges →
      ∃ i ≤ c.length, c.getVert i = x ∧ min i (c.length - i) ≤ r.length := by
    intro x w r
    induction r with
    | nil =>
      intro hw _
      exact ⟨0, Nat.zero_le _, by simp [hw], by simp⟩
    | cons _ r ih =>
      intro hw hr
      rw [Walk.edges_cons, List.cons_subset] at hr
      obtain ⟨j, hj, hjv, hjr⟩ := ih hw hr.2
      obtain ⟨k, hk, he⟩ := c.mk_mem_edges_iff_exists.mp hr.1
      rw [Walk.length_cons]
      rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · have := hc.eq_or_ends_of_getVert_eq hk hj (hy.trans hjv.symm)
        exact ⟨k, hk.le, hx, by omega⟩
      · have := hc.eq_or_ends_of_getVert_eq hk.le hj (hy.trans hjv.symm)
        exact ⟨k + 1, hk, hx, by omega⟩
  obtain ⟨i, hi, hiv, hiq⟩ := hwalk q.reverse rfl (by simpa using hq)
  have := hc.eq_or_ends_of_getVert_eq hi hd hiv
  rw [Walk.length_reverse] at hiq
  omega

/-- A walk ending in `S` can be split at the first vertex where it meets `S`. -/
theorem Walk.exists_append_of_end_mem (S : Set V) {u v : V} (p : G.Walk u v) (hv : v ∈ S) :
    ∃ y ∈ S, ∃ (q : G.Walk u y) (r : G.Walk y v), q.append r = p ∧
      ∀ z ∈ q.support, z ∈ S → z = y := by
  induction p with
  | nil => exact ⟨_, hv, .nil, .nil, rfl, fun z hz _ ↦ by simpa using hz⟩
  | @cons a b c h p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, .cons h p, rfl, fun z hz _ ↦ by simpa using hz⟩
    obtain ⟨y, hy, q, r, rfl, hq⟩ := ih hv
    refine ⟨y, hy, .cons h q, r, rfl, fun z hz hzS ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd hzS ha
    · exact hq z hz hzS

/-- Any walk `p` with endpoints in `H.verts` that uses at least one edge outside `H.edgeSet`
contains an `H`-path `q` (`Walk.IsHPath H`) with `q.length ≤ p.length`. -/
theorem Walk.exists_isHPath_of_not_subset (H : G.Subgraph) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (hnot : ¬ ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    ∃ (x y : V) (q : G.Walk x y), Walk.IsHPath H q ∧ q.length ≤ p.length := by
  induction p with
  | nil => simp at hnot
  | @cons u w v h p ih =>
    by_cases he : s(u, w) ∈ H.edgeSet
    -- If the first edge is in `H`, drop it.
    · have hw : w ∈ H.verts := H.edge_vert (Subgraph.mem_edgeSet.mp he).symm
      obtain ⟨x, y, q, hq, hlen⟩ := ih (Walk.cons_isPath_iff h p |>.mp hp).1 hw hv
        fun hall ↦ hnot (List.forall_mem_cons.mpr ⟨he, hall⟩)
      exact ⟨x, y, q, hq, hlen.trans (Nat.le_succ _)⟩
    -- Otherwise, follow `p` from this edge until it first returns to `H`.
    obtain ⟨y, hy, q, r, rfl, hfirst⟩ := p.exists_append_of_end_mem H.verts hv
    have hpath : (Walk.cons h q).IsPath :=
      (show ((Walk.cons h q).append r).IsPath from hp).of_append_left
    have hq : q.IsPath := (Walk.cons_isPath_iff h q |>.mp hpath).1
    refine ⟨u, y, .cons h q, ⟨hpath, by simp, hu, hy, fun z hz hzH ↦ ?_, fun e hmem heH ↦ ?_⟩,
      by simp only [Walk.length_cons, Walk.length_append]; omega⟩
    · -- An inner vertex in `H` would be `y`, which occurs only at the end of `q`.
      replace hz : z ∈ q.support.dropLast := hz
      obtain rfl := hfirst z (List.mem_of_mem_dropLast hz) hzH
      have hnd := hq.support_nodup
      rw [← List.dropLast_append_getLast q.support_ne_nil, Walk.getLast_support] at hnd
      exact List.disjoint_of_nodup_append hnd hz (List.mem_singleton_self _)
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact he heH
      -- A later edge in `H` would have both ends equal to `y`.
      induction e using Sym2.ind with
      | h a b =>
        have hab : H.Adj a b := heH
        have ha := hfirst a (q.fst_mem_support_of_mem_edges hmem) (H.edge_vert hab)
        have hb := hfirst b (q.snd_mem_support_of_mem_edges hmem) (H.edge_vert hab.symm)
        exact hab.ne (ha.trans hb.symm)

/-- Appending two internally disjoint paths `q₁ : G.Walk x y` and `q₂ : G.Walk y x`
between distinct vertices, whose edges are disjoint, produces a cycle. -/
theorem Walk.IsPath.append_isCycle {x y : V} {q₁ : G.Walk x y} {q₂ : G.Walk y x}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hxy : x ≠ y)
    (hverts : ∀ z ∈ q₁.innerVerts, z ∉ q₂.innerVerts)
    (hedges : List.Disjoint q₁.edges q₂.edges) :
    (q₁.append q₂).IsCycle := by
  -- After its start, a path visits only inner vertices and its end.
  have key : ∀ {a b : V} {q : G.Walk a b}, q.IsPath → ∀ z ∈ q.support.tail,
      z ≠ a ∧ (z ≠ b → z ∈ q.innerVerts) := by
    intro a b q hq z hz
    refine ⟨?_, fun hzb ↦ ?_⟩
    · rintro rfl
      have hnd := hq.support_nodup
      rw [← q.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1 hz
    · rw [← List.dropLast_append_getLast (List.ne_nil_of_mem hz), List.mem_append,
        List.mem_singleton] at hz
      exact hz.resolve_right fun h ↦
        hzb (h.trans (by rw [List.getLast_tail, Walk.getLast_support]))
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append, Walk.tail_support_append]
  refine ⟨hq₁.isTrail.edges_nodup.append hq₂.isTrail.edges_nodup hedges, fun h ↦ ?_,
    hq₁.support_nodup.tail.append hq₂.support_nodup.tail fun z hz₁ hz₂ ↦ ?_⟩
  · have hlen := congrArg Walk.length h
    rw [Walk.length_append, Walk.length_nil] at hlen
    exact hxy (Walk.eq_of_length_eq_zero (p := q₁) (by omega))
  · obtain ⟨hzx, h₁⟩ := key hq₁ z hz₁
    obtain ⟨hzy, h₂⟩ := key hq₂ z hz₂
    exact hverts z (h₁ hzy) (h₂ hzx)

/-- Diestel Proposition 1.3.2:
Every graph G containing a cycle satisfies g(G) <= 2 diam(G) + 1 -/
theorem egirth_le_two_mul_ediam_add_one
    {V : Type*} (G : SimpleGraph V) (h : ¬ G.IsAcyclic) :
    G.egirth ≤ 2 * G.ediam + 1 := by
  classical

  -- If `ediam = ⊤`, the RHS is `⊤` and the bound is trivial.
  cases hd : G.ediam with
  | top => simp
  | coe d =>

  -- Since `¬ G.IsAcyclic`, `egirth < ⊤`, so `egirth = g` for a shortest cycle `c`.
  have hg_ne_top : G.egirth ≠ ⊤ := by
    rwa [ne_eq, SimpleGraph.egirth_eq_top]
  cases hg : G.egirth with
  | top => exact absurd hg hg_ne_top
  | coe g =>

  -- Unpack a cycle `c : G.Walk w w` of length `g = G.egirth`.
  have hex_cyc : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = g := by
    by_contra hno
    push Not at hno
    have hge : ((g + 1 : ℕ) : ENat) ≤ G.egirth := by
      rw [SimpleGraph.egirth]
      refine le_iInf fun w => le_iInf fun c => le_iInf fun hc => ?_
      have hne : c.length ≠ g := hno w c hc
      have hle : (g : ENat) ≤ c.length := by
        rw [← hg, SimpleGraph.egirth]
        exact iInf_le_of_le w (iInf_le_of_le c (iInf_le _ hc))
      norm_cast at hle ⊢
      omega
    rw [hg] at hge
    norm_cast at hge
    omega
  obtain ⟨w, c, hc, hclen⟩ := hex_cyc

  -- Assume for contradiction that `2 * d + 2 ≤ g`, i.e., `2 * (d + 1) ≤ c.length`.
  norm_cast
  by_contra hlt
  push Not at hlt
  have hlen2 : 2 * (d + 1) ≤ c.length := by omega

  -- Let `v` be the vertex `d + 1` steps along `c`.
  let v := c.getVert (d + 1)
  have hv : v ∈ c.support := c.getVert_mem_support _
 
  -- Since `edist w v ≤ ediam = d`, `G` has a walk `p : G.Walk w v` of length `≤ d`.
  have hedist : G.edist w v ≤ d := by
    rw [← hd]
    exact G.edist_le_ediam
  have hreach : G.Reachable w v := SimpleGraph.edist_ne_top_iff_reachable.mp
    (ne_of_lt (lt_of_le_of_lt hedist (WithTop.coe_lt_top d)))
  obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_edist
  have hp_le_d : p.length ≤ d := by
    have : (p.length : ENat) ≤ d := hp_len ▸ hedist
    exact_mod_cast this

  -- A shortest walk is a path.
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist (by simp [SimpleGraph.dist, ← hp_len])

  -- `p` cannot lie inside `c`, so there is a `c`-path `q₁ : G.Walk x y`.
  have hnot_sub : ¬ ∀ e ∈ p.edges, e ∈ c.toSubgraph.edgeSet := by
    intro hsub
    have h1 := hc.min_le_length_of_edges_subset (by omega : d + 1 ≤ c.length) p fun e he => by
      have he' := hsub e he
      induction e using Sym2.ind with
      | h a b => simpa [Walk.toSubgraph] using he'
    omega
  obtain ⟨x, y, q₁, hq₁_path, hq₁_len⟩ :=
    p.exists_isHPath_of_not_subset c.toSubgraph hp_path   -- added hp_path
      (by simp)
      (by simpa using hv)
      hnot_sub
  obtain ⟨hq₁, hq₁_pos, hx_mem, hy_mem, hinner, hq₁_edges⟩ := hq₁_path
  have hxy : x ≠ y := by
    rintro rfl
    cases Walk.isPath_iff_nil.mp hq₁
    simp at hq₁_pos

  -- `c` contains a path `q₂ : G.Walk y x` of length `≤ c.length / 2`.
  obtain ⟨q₂, hq₂, hq₂_supp, hq₂_edges, hq₂_half⟩ :=
    hc.exists_path_le_half_length (by simpa using hy_mem) (by simpa using hx_mem)

  -- Gluing `q₁` and `q₂` yields a cycle shorter than `g = G.egirth`.
  have hcyc' : (q₁.append q₂).IsCycle := by
    refine hq₁.append_isCycle hq₂ hxy ?_ ?_
    · intro z hz hz₂
      exact hinner z hz (by
        simpa using hq₂_supp (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz₂)))
    · intro e he₁ he₂
      apply hq₁_edges e he₁
      have he₂' := hq₂_edges he₂
      induction e using Sym2.ind with
      | h a b => simpa [Walk.toSubgraph] using he₂'
  have hlt_g : (q₁.append q₂).length < g := by
    rw [Walk.length_append]
    omega
  have hg_le : (g : ENat) ≤ (q₁.append q₂).length := by
    rw [← hg, SimpleGraph.egirth]
    exact iInf_le_of_le x (iInf_le_of_le (q₁.append q₂) (iInf_le _ hcyc'))
  norm_cast at hg_le
  omega

/-- A vertex at distance `n + 1` from `u` has a neighbour at distance `n` from `u`. -/
theorem exists_adj_of_dist_eq_add_one {u v : V} {n : ℕ} (h : G.dist u v = n + 1) :
    ∃ w, G.Adj w v ∧ G.dist u w = n := by
  have huv : G.Reachable u v := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  have hne : v ≠ u := by
    rintro rfl
    simp at h
  -- Walking backwards from `v`, the first step leads to the required vertex.
  obtain ⟨w, hadj, q, hq⟩ := Walk.exists_eq_cons_of_ne hne p.reverse
  have hlen := congrArg Walk.length hq
  rw [Walk.length_reverse, Walk.length_cons] at hlen
  have hle : G.dist u w ≤ q.reverse.length := dist_le q.reverse
  rw [Walk.length_reverse] at hle
  obtain ⟨r, hr⟩ := q.reverse.reachable.exists_walk_length_eq_dist
  have hge := dist_le (r.concat hadj.symm)
  rw [Walk.length_concat] at hge
  exact ⟨w, hadj.symm, by omega⟩
 
/-- **Moore bound**: a graph of radius at most `k` and maximum degree at most `d`
has at most `1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i` vertices. -/
theorem card_le_moore_bound_of_radius_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k d : ℕ) (hr : G.radius ≤ k) (hd : G.maxDegree ≤ d) :
    Fintype.card V ≤ 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp

  -- Every vertex is within distance `k` of a central vertex `c`.
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  have hck : ∀ v, G.edist c v ≤ k := fun v ↦ edist_le_eccent.trans (hc.le.trans hr)
  have hreach : ∀ v, G.Reachable c v := fun v ↦
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hck v))
  have hdist : ∀ v, G.dist c v ≤ k := fun v ↦ by
    obtain ⟨p, hp⟩ := (hreach v).exists_walk_length_eq_edist
    have := hck v
    rw [← hp] at this
    exact (dist_le p).trans (by exact_mod_cast this)

  -- Partition the vertices into layers by their distance from `c`.
  let S : ℕ → Finset V := fun i ↦ Finset.univ.filter fun v ↦ G.dist c v = i
  have mem : ∀ i v, v ∈ S i ↔ G.dist c v = i := fun i v ↦ by simp [S]
  have hcard : Fintype.card V = ∑ i ∈ Finset.range (k + 1), (S i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun v _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hdist v))
  have hdeg : ∀ v, (G.neighborFinset v).card ≤ d := fun v ↦ by
    rw [card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree v).trans hd
  have h0 : S 0 = {c} := by
    ext v
    rw [mem, (hreach v).dist_eq_zero_iff, Finset.mem_singleton, eq_comm]
  have h1 : (S 1).card ≤ d := by
    refine (Finset.card_le_card fun v hv ↦ ?_).trans (hdeg c)
    rw [mem, dist_eq_one_iff_adj] at hv
    simpa using hv

  -- After the first layer, each vertex has at most `d - 1` neighbours in the next one.
  have hgrow : ∀ i, (S (i + 2)).card ≤ (d - 1) * (S (i + 1)).card := fun i ↦ by
    have hcover : S (i + 2) ⊆ (S (i + 1)).biUnion fun u ↦ G.neighborFinset u ∩ S (i + 2) := by
      intro v hv
      obtain ⟨w, hwv, hw⟩ := exists_adj_of_dist_eq_add_one ((mem _ _).mp hv)
      exact Finset.mem_biUnion.mpr
        ⟨w, (mem _ _).mpr hw, Finset.mem_inter.mpr ⟨by simpa using hwv, hv⟩⟩
    have hfib : ∀ u ∈ S (i + 1), (G.neighborFinset u ∩ S (i + 2)).card ≤ d - 1 := by
      intro u hu
      obtain ⟨w, hwu, hw⟩ := exists_adj_of_dist_eq_add_one ((mem _ _).mp hu)
      have hsub : G.neighborFinset u ∩ S (i + 2) ⊆ (G.neighborFinset u).erase w := by
        intro v hv
        rw [Finset.mem_inter, mem] at hv
        obtain ⟨hvu, hv⟩ := hv
        refine Finset.mem_erase.mpr ⟨?_, hvu⟩
        rintro rfl
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem (by simpa using hwu.symm)]
      exact Nat.sub_le_sub_right (hdeg u) 1
    rw [mul_comm]
    exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ hfib)
  have hlayer : ∀ i, (S (i + 1)).card ≤ d * (d - 1) ^ i := fun i ↦ by
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      calc (S (i + 2)).card ≤ (d - 1) * (S (i + 1)).card := hgrow i
        _ ≤ (d - 1) * (d * (d - 1) ^ i) := Nat.mul_le_mul_left _ ih
        _ = d * (d - 1) ^ (i + 1) := by rw [pow_succ', mul_left_comm]
  rw [hcard, Finset.sum_range_succ', h0, Finset.card_singleton, Finset.mul_sum]
  have := Finset.sum_le_sum (s := Finset.range k) fun i _ ↦ hlayer i
  omega
 
/-- **Diestel Proposition 1.3.3**:
A graph `G` of radius at most `k` and maximum degree at most `d`
has no more than `1 + k * d ^ k` vertices. -/
theorem card_le_one_add_mul_pow_of_radius_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k d : ℕ) (hr : G.radius ≤ k) (hd : G.maxDegree ≤ d) :
    Fintype.card V ≤ 1 + k * d ^ k := by
  refine (card_le_moore_bound_of_radius_le G k d hr hd).trans (Nat.add_le_add_left ?_ 1)
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.range k, d * (d - 1) ^ i ≤ ∑ _i ∈ Finset.range k, d ^ k := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        calc d * (d - 1) ^ i ≤ d * d ^ i :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le d 1) i)
          _ = d ^ (i + 1) := (pow_succ' d i).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right hd0 (Finset.mem_range.mp hi)
    _ = k * d ^ k := by simp

end SimpleGraph

