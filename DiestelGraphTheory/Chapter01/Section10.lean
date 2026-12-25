import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

namespace Diestel

/-!
# Diestel Section 1.10: Other Notions of Graphs

Organized into three sections corresponding to the three generalized graph models in
Diestel Section 1.10—**hypergraphs**, **directed graphs**, and **multigraphs**—with
explicit bridges back to Mathlib's `SimpleGraph`.
-/

/-! ## 1. Hypergraphs -/

section Hypergraphs

/-- **Diestel Section 1.10 — Hypergraph**:
A pair `(V, E)` where `E` is a family of subsets (hyperedges) of `V`. -/
structure Hypergraph (V : Type*) where
  edges : Set (Set V)

namespace Hypergraph

variable {V : Type*} (H : Hypergraph V)

/-- A hypergraph is **`k`-uniform** if every hyperedge has cardinality `k`. -/
def IsUniform (k : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.ncard = k

/-- **Graphs are special hypergraphs**: every `SimpleGraph V` embeds as a `2`-uniform
hypergraph whose hyperedges are the `2`-element sets `{u, v}` for `G.Adj u v`. -/
def ofSimpleGraph (G : SimpleGraph V) : Hypergraph V where
  edges := {s | ∃ u v : V, G.Adj u v ∧ s = {u, v}}

theorem ofSimpleGraph_isUniform (G : SimpleGraph V) :
    (ofSimpleGraph G).IsUniform 2 := by
  rintro _ ⟨u, v, hadj, rfl⟩
  exact Set.ncard_pair hadj.ne

/-- Conversely, the `2`-element hyperedges of any hypergraph form a `SimpleGraph V`. -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ H.edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Hypergraph

end Hypergraphs

/-! ## 2. Directed Graphs & Orientations -/

section Digraphs

/-- **Diestel Section 1.10 — Directed graph (digraph)**:
A vertex type `V`, an edge index type `Edge`, and incidence maps `init` (**initial vertex**)
and `term` (**terminal vertex**), allowing loops and multiple/parallel directed edges. -/
structure Digraph (V : Type*) where
  Edge : Type*
  init : Edge → V
  term : Edge → V

namespace Digraph

variable {V : Type*} (D : Digraph V)

/-- **Loop** in a digraph: an edge whose initial and terminal vertices coincide. -/
def IsLoop (e : D.Edge) : Prop :=
  D.init e = D.term e

/-- **Parallel (multiple) edges** in a digraph: two distinct edges sharing the same
initial and terminal vertices. -/
def AreParallel (e₁ e₂ : D.Edge) : Prop :=
  e₁ ≠ e₂ ∧ D.init e₁ = D.init e₂ ∧ D.term e₁ = D.term e₂

/-- **Oriented graph (as a digraph without loops or multiple edges)**:
A digraph has no loops and no parallel edges (`e ↦ (init e, term e)` is injective and
never hits the diagonal). -/
def IsOrientedDigraph : Prop :=
  (∀ e : D.Edge, ¬ D.IsLoop e) ∧
  (∀ e₁ e₂ : D.Edge, D.init e₁ = D.init e₂ → D.term e₁ = D.term e₂ → e₁ = e₂)

/-- **Orientation of a simple graph**:
An assignment of a direction `(init e, term e)` to each edge `e ∈ G.edgeSet` whose
unordered endpoints equal `e`. -/
structure Orientation (G : SimpleGraph V) where
  init : G.edgeSet → V
  term : G.edgeSet → V
  ends_eq : ∀ e : G.edgeSet, s(init e, term e) = e.1

/-- **Oriented graph (simple graph equipped with an orientation)**:
A `SimpleGraph V` paired with an orientation of its edges. -/
structure OrientedGraph (V : Type*) where
  graph : SimpleGraph V
  orientation : Orientation graph

/-- Every `OrientedGraph V` is a digraph without loops or multiple edges. -/
def OrientedGraph.toDigraph (O : OrientedGraph V) : Digraph V where
  Edge := O.graph.edgeSet
  init := O.orientation.init
  term := O.orientation.term

theorem OrientedGraph.toDigraph_isOrientedDigraph (O : OrientedGraph V) :
    O.toDigraph.IsOrientedDigraph := by
  dsimp [OrientedGraph.toDigraph, IsOrientedDigraph, IsLoop]
  refine ⟨?_, ?_⟩
  · intro e hloop
    have h1 := O.orientation.ends_eq e
    rw [hloop] at h1
    exact O.graph.not_isDiag_of_mem_edgeSet e.2 (h1 ▸ Sym2.diag_isDiag _)
  · intro e₁ e₂ hinit hterm
    apply Subtype.ext
    rw [← O.orientation.ends_eq e₁, ← O.orientation.ends_eq e₂, hinit, hterm]

end Digraph

end Digraphs

/-! ## 3. Multigraphs -/

section Multigraphs

/-- **Diestel Section 1.10 — Multigraph**:
A vertex type `V`, an edge index type `Edge`, and an endpoint map `ends : Edge → Sym2 V`
assigning each edge its unordered pair of **ends** (forgetting orientation while allowing
loops and multiple edges). -/
structure Multigraph (V : Type*) where
  Edge : Type*
  ends : Edge → Sym2 V

namespace Multigraph

variable {V : Type*} (M : Multigraph V)

/-- **Multigraph as a directed graph without orientation**: forgetting the `init`/`term`
ordering of a digraph `D` produces a multigraph with the same edges and unordered ends. -/
def ofDigraph (D : Digraph V) : Multigraph V where
  Edge := D.Edge
  ends e := s(D.init e, D.term e)

/-- **Ends of an edge** `e : M.Edge` as a set of vertices (`{u, v}` when `ends e = s(u, v)`). -/
def endVerts (e : M.Edge) : Set V :=
  {v | v ∈ M.ends e}

/-- **Loop** in a multigraph (also a **cycle of length 1**): an edge whose two ends coincide. -/
def IsLoop (e : M.Edge) : Prop :=
  (M.ends e).IsDiag

/-- **Multiple (parallel) edges** in a multigraph (forming a **cycle of length 2** when
distinct): two distinct edges with the exact same unordered ends. -/
def AreParallel (e₁ e₂ : M.Edge) : Prop :=
  e₁ ≠ e₂ ∧ M.ends e₁ = M.ends e₂

/-- A multigraph is **simple** if it has no loops and no multiple edges (`ends` is
injective and never hits the diagonal). -/
def IsSimple : Prop :=
  (∀ e : M.Edge, ¬ M.IsLoop e) ∧ Function.Injective M.ends

/-- Every `SimpleGraph V` embeds as a simple multigraph. -/
def ofSimpleGraph (G : SimpleGraph V) : Multigraph V where
  Edge := G.edgeSet
  ends e := e.1

theorem ofSimpleGraph_isSimple (G : SimpleGraph V) :
    (ofSimpleGraph G).IsSimple :=
  ⟨fun e => G.not_isDiag_of_mem_edgeSet e.2, Subtype.val_injective⟩

/-- The **underlying simple graph** of a multigraph `M` (dropping loops and identifying
parallel edges). -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : M.Edge, M.ends e = s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Cycle of length 1** in a multigraph: a single loop edge `e`. -/
def IsCycleOne (e : M.Edge) : Prop :=
  M.IsLoop e

/-- **Cycle of length 2** in a multigraph: a pair of distinct parallel edges `e₁ ≠ e₂`. -/
def IsCycleTwo (e₁ e₂ : M.Edge) : Prop :=
  M.AreParallel e₁ e₂

end Multigraph

end Multigraphs

end Diestel
