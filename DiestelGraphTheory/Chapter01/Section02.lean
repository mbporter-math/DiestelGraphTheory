import DiestelGraphTheory.Mathlib.Combinatorics.SimpleGraph.Finite
import DiestelGraphTheory.Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Type translation: counting the edges of `G.induce s` as edges of a subgraph of `G`. -/
lemma card_edgeFinset_induce_eq_ncard (s : Set V) [Fintype (G.induce s).edgeSet] :
    (G.induce s).edgeFinset.card = ((⊤ : G.Subgraph).induce s).edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have key : ∀ K : SimpleGraph s, K = ((⊤ : G.Subgraph).induce s).coe →
      K.edgeSet.ncard = ((⊤ : G.Subgraph).induce s).edgeSet.ncard := by
    intro K hK
    subst hK
    exact Subgraph.ncard_edgeSet_coe _
  exact key _ (induce_eq_coe_induce_top s)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A graph with an edge has a vertex. -/
lemma nonempty_of_card_edgeFinset_pos (hE : 0 < G.edgeFinset.card) : Nonempty V := by
  obtain ⟨e, -⟩ := Finset.card_pos.1 hE
  induction e using Sym2.ind with
  | h a b => exact ⟨a⟩

variable [DecidableEq V]

/-- Removing an element at most the average does not lower the average
(cross-multiplied: `e/n ≤ (e-d)/(n-1)`). -/
lemma mul_pred_le_sub_mul {d e n : ℕ} (h : d * n ≤ e) :
    e * (n - 1) ≤ (e - d) * n := by
  rcases n with _ | m
  · simp
  · have hde : d ≤ e := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)) h
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hde
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    nlinarith

/-- Transitivity of `≤` for ratios, in cross-multiplied form: `a/b ≤ c/d ≤ e/f → a/b ≤ e/f`. -/
lemma mul_le_mul_trans {a b c d e f : ℕ} (h₁ : a * d ≤ c * b) (h₂ : c * f ≤ e * d)
    (hpos : 0 < d) : a * f ≤ e * b := by
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc a * f * d = (a * d) * f := by ring
    _ ≤ (c * b) * f := Nat.mul_le_mul_right f h₁
    _ = b * (c * f) := by ring
    _ ≤ b * (e * d) := Nat.mul_le_mul_left b h₂
    _ = e * b * d := by ring

/-- The induction step of Diestel 1.2.2.  If ε(G[U]) ≥ ε(G) but δ(G[U]) ≤ ε(G[U]), some
`v ∈ U` can be deleted so that `U − v` is nonempty and still has ε ≥ ε(G). -/
lemma exists_erase_density_ge (hE : 0 < G.edgeFinset.card) {U : Finset V} (hU : U.Nonempty)
    (hd : G.edgeFinset.card * U.card ≤ (G.induce (U : Set V)).edgeFinset.card * Fintype.card V)
    (hdone : ¬ (G.induce (U : Set V)).edgeFinset.card <
                (G.induce (U : Set V)).minDegree * U.card) :
    ∃ v ∈ U, (U.erase v).Nonempty ∧
      G.edgeFinset.card * (U.erase v).card ≤
        (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card * Fintype.card V := by
  have hn0 : 0 < U.card := hU.card_pos

  -- G[U] has an edge (its density is at least ε(G) > 0), so |U| ≥ 2 and U − v is nonempty.
  have hn : 2 ≤ U.card := by
    by_contra hlt
    have hlt' : U.card < 2 := not_le.1 hlt
    have hle := card_edgeFinset_le_card_choose_two (G := G.induce (U : Set V))
    have hc : (Fintype.card (U : Set V)).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by simpa using hlt')
    have he0 : (G.induce (U : Set V)).edgeFinset.card = 0 := by omega
    rw [he0, zero_mul] at hd
    exact absurd hd (not_le.2 (Nat.mul_pos hE hn0))

  -- Choose `v'` of minimum degree in `G[U]`; this is the vertex we delete.
  obtain ⟨u, hu⟩ := hU
  have : Nonempty (U : Set V) := ⟨⟨u, hu⟩⟩
  obtain ⟨v', hv'⟩ := (G.induce (U : Set V)).exists_minimal_degree_vertex
  have hvU : (v' : V) ∈ U := v'.2

  -- Bridge: restate the counts for `G[U]` and `G[U-v']` as counts for the subgraphs
  -- `H = ⊤.induce U` and `H.deleteVerts {v'}` of `G`, all inside `V`.  No math here,
  -- only a change of bookkeeping.
  set H : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V) with hH
  have he : (G.induce (U : Set V)).edgeFinset.card = H.edgeSet.ncard :=
    card_edgeFinset_induce_eq_ncard (U : Set V)
  have hdeg : (G.induce (U : Set V)).minDegree = (H.neighborSet v').ncard := by
    rw [hv', SimpleGraph.degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    refine Set.ncard_congr (fun w _ => (w : V)) ?_ ?_ ?_
    · intro w hw
      simpa [H, Subgraph.mem_neighborSet] using hw
    · intro w₁ w₂ _ _ h
      exact Subtype.ext h
    · intro x hx
      simp only [H, Subgraph.mem_neighborSet, Subgraph.induce_adj, Subgraph.top_adj,
        SetLike.mem_coe] at hx
      exact ⟨⟨x, hx.2.1⟩, by simpa using hx.2.2, rfl⟩
  have he' : (G.induce ((U.erase v' : Finset V) : Set V)).edgeFinset.card =
      (H.deleteVerts {(v' : V)}).edgeSet.ncard := by
    rw [card_edgeFinset_induce_eq_ncard]
    congr 1
    ext x
    induction x using Sym2.ind with
    | h a b =>
      simp only [Finset.coe_erase, Subgraph.mem_edgeSet, Subgraph.induce_adj, Subgraph.top_adj,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, hH]
      tauto

  -- Removal: deleting `v'` from `H` removes exactly `deg v'` edges.
  have hrem : (H.deleteVerts {(v' : V)}).edgeSet.ncard + (H.neighborSet v').ncard
      = H.edgeSet.ncard := by
    have hunion : (H.deleteVerts {(v' : V)}).edgeSet ∪ H.incidenceSet (v' : V) = H.edgeSet := by
      rw [Subgraph.edgeSet_deleteVerts]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subgraph.incidenceSet]
      by_cases hmem : (v' : V) ∈ e
      · exact ⟨fun h => h.elim And.left And.left, fun he => Or.inr ⟨he, hmem⟩⟩
      · exact ⟨fun h => h.elim And.left And.left, fun he => Or.inl
          ⟨he, fun x hx hxv => hmem (hxv ▸ hx)⟩⟩
    have hdisj : Disjoint (H.deleteVerts {(v' : V)}).edgeSet (H.incidenceSet (v' : V)) := by
      rw [Subgraph.edgeSet_deleteVerts, Set.disjoint_left]
      rintro e ⟨_, hnot⟩ ⟨_, hmem⟩
      exact hnot _ hmem rfl
    have hinc : (H.incidenceSet (v' : V)).ncard = (H.neighborSet v').ncard := by
      rw [Subgraph.incidenceSet_eq_image_neighborSet]
      refine Set.ncard_image_of_injective _ fun a b hab => ?_
      rcases Sym2.eq_iff.mp hab with h | ⟨rfl, rfl⟩
      · exact h.2
      · rfl
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hinc]

  -- Arithmetic: Since we remove a vertex with degree at most the average,
  -- the average doesn't decrease.
  have hmin : (H.neighborSet v').ncard * U.card ≤ H.edgeSet.ncard := by
    rw [← hdeg, ← he]; exact not_lt.1 hdone
  rw [he] at hd
  have hstep := mul_le_mul_trans hd (mul_pred_le_sub_mul hmin) hn0
  have hsub : H.edgeSet.ncard - (H.neighborSet v').ncard =
      (H.deleteVerts {(v' : V)}).edgeSet.ncard := by omega
  rw [hsub] at hstep

  -- Assemble the results: v' is the vertex to delete; U − v' is nonempty and
  -- satisfies the density bound.
  refine ⟨v', hvU, ?_, ?_⟩
  · apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hvU]; omega
  · rw [he', Finset.card_erase_of_mem hvU]; exact hstep

/-- Diestel 1.2.2, generalized: starting from any nonempty U with ε(G[U]) ≥ ε(G),
we can pass to a subset U' where in addition δ > ε. -/
theorem exists_subset_minDegree_gt (hE : 0 < G.edgeFinset.card)
    (U : Finset V) (hU : U.Nonempty)
    (hd : G.edgeFinset.card * U.card ≤
          (G.induce (U : Set V)).edgeFinset.card * Fintype.card V) :
    ∃ U' ⊆ U, U'.Nonempty ∧
      G.edgeFinset.card * U'.card ≤
        (G.induce (U' : Set V)).edgeFinset.card * Fintype.card V ∧
      (G.induce (U' : Set V)).edgeFinset.card <
        (G.induce (U' : Set V)).minDegree * U'.card := by
  induction h : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hdone : (G.induce (U : Set V)).edgeFinset.card <
        (G.induce (U : Set V)).minDegree * U.card
    · exact ⟨U, Finset.Subset.rfl, hU, hd, hdone⟩
    · obtain ⟨v, hvU, hne, hd'⟩ := exists_erase_density_ge G hE hU hd hdone
      have hcard : (U.erase v).card < n := by
        rw [← h]
        exact Finset.card_erase_lt_of_mem hvU
      obtain ⟨U', hsub, hrest⟩ := ih (U.erase v).card hcard (U.erase v) hne hd' rfl
      exact ⟨U', hsub.trans (Finset.erase_subset v U), hrest⟩

/-- Diestel Proposition 1.2.2 (cross-multiplied natural-number form):
Every finite graph G with at least one edge contains a non-empty induced subgraph H
such that δ(H) > ε(H) ≥ ε(G) (written as δ(H)|H| > |E(H)| and |E(H)||G| ≥ |E(G)||H|). -/
theorem exists_induced_subgraph_minDegree_gt_and_avg_degree_ge (hE : 0 < G.edgeFinset.card) :
    ∃ (U : Finset V), U.Nonempty ∧
      let H := G.induce (U : Set V)
      H.edgeFinset.card * Fintype.card V ≥ G.edgeFinset.card * U.card ∧
      H.minDegree * U.card > H.edgeFinset.card := by
  have := nonempty_of_card_edgeFinset_pos G hE
  have huniv : ∀ (s : Set V), s = Set.univ → ∀ [Fintype (G.induce s).edgeSet],
      (G.induce s).edgeFinset.card = G.edgeFinset.card := by
    intro s hs _
    subst hs
    exact (SimpleGraph.induceUnivIso G).card_edgeFinset_eq
  obtain ⟨U, -, hne, hd, hmin⟩ := exists_subset_minDegree_gt G hE Finset.univ
    Finset.univ_nonempty (by rw [huniv _ Finset.coe_univ, Finset.card_univ])
  exact ⟨U, hne, hd, hmin⟩

end SimpleGraph
