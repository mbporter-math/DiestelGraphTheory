import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.SetTheory.Cardinal.Finite

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex set `S` and edge set `F` **separate `u` and `v`** in `G` if `u, v ∉ S`
and every walk between `u` and `v` in `G` either visits `S` or traverses an edge in `F`. -/
def SeparatesVerts (S : Set V) (F : Set (Sym2 V)) (u v : V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, (∃ x ∈ p.support, x ∈ S) ∨ (∃ e ∈ p.edges, e ∈ F)

/-- A vertex set `S` and edge set `F` **separate `A` and `B`** in `G` if every
`A`-`B` walk meets `S` or `F`. (Note: Diestel allows `A` and `B` to intersect `S`,
in which case every vertex in `A ∩ B` must belong to `S`.) -/
def SeparatesSets (S : Set V) (F : Set (Sym2 V)) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, (∃ x ∈ p.support, x ∈ S) ∨ (∃ e ∈ p.edges, e ∈ F)

/-- `(S, F)` **separates `G`** (is a mixed **separating set**) if removing `S` and `F`
leaves at least two disconnected vertices in `V \ S`. -/
def IsSeparatingPair (S : Set V) (F : Set (Sym2 V)) : Prop :=
  ∃ u v : V, G.SeparatesVerts S F u v

/-- **Vertex separating set** (the special case `F = ∅`):
`S : Set V` separates `G` if `G - S` is not preconnected with at least two vertices. -/
def IsSeparatingSet (S : Set V) : Prop :=
  G.IsSeparatingPair S ∅

/-- A graph `G` is `k`-vertex-connected (`k`-connected) if `|V| > k` and removing
fewer than `k` vertices leaves a connected graph (phrased via `Walk`-avoidance to
avoid subtype conversions). -/
def IsVertexConnected (k : ℕ) : Prop :=
  (k : ENat) < ENat.card V ∧
  ∀ (S : Finset V), S.card < k →
    ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S

/-- **Vertex connectivity `κ(G)`**:
The greatest `k : ℕ` (in `ENat`) for which `G` is `k`-vertex-connected.
(Returns `0` if `G` is not `1`-connected, and `⊤` if `G` is `k`-connected for all `k`.) -/
noncomputable def vertexConnectivity : ENat :=
  sSup {n : ENat | ∃ (k : ℕ), G.IsVertexConnected k ∧ (k : ENat) = n}

/-- **Diestel Section 1.4**: Every non-empty graph is `0`-connected.
(Note: Because `IsVertexConnected k` requires `k < ENat.card V`, `k = 0` holds iff `[Nonempty V]`.
Diestel's convention `|G| > k` also excludes the empty graph for `k = 0`.) -/
theorem isVertexConnected_zero [Nonempty V] :
    G.IsVertexConnected 0 := by
  sorry

/-- **Diestel Section 1.4**: Every nontrivial connected graph is `1`-connected. -/
theorem Connected.isVertexConnected_one [Nontrivial V] (hconn : G.Connected) :
    G.IsVertexConnected 1 := by
  sorry

/-- **Diestel Section 1.4**: For a non-empty graph `G`, `κ(G) = 0` if and only if
`G` is disconnected or has only a single vertex (`Subsingleton V`). -/
theorem vertexConnectivity_eq_zero_iff [Nonempty V] :
    G.vertexConnectivity = 0 ↔ ¬ G.Connected ∨ Subsingleton V := by
  sorry

/-- **Diestel Section 1.4**: `κ(K^n) = n - 1` for all `n ≥ 1`. -/
theorem vertexConnectivity_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).vertexConnectivity = ((n - 1 : ℕ) : ENat) := by
  sorry

/-- **Edge connectivity `λ(G)`**:
The greatest `ℓ : ℕ` (in `ENat`) for which `G` is non-empty and `ℓ`-edge-connected.
(Evaluates to `0` when `V` is empty or `G` is disconnected, and `⊤` when `G` is
`ℓ`-edge-connected for all `ℓ`.) -/
noncomputable def edgeConnectivity : ENat :=
  sSup {n : ENat | ∃ (l : ℕ), Nonempty V ∧ G.IsEdgeConnected l ∧ (l : ENat) = n}

/-- **Diestel Section 1.4**: `λ(G) = 0` if `G` is disconnected. -/
theorem edgeConnectivity_eq_zero_of_not_connected (h : ¬ G.Connected) :
    G.edgeConnectivity = 0 := by
  sorry

/-- **Diestel Section 1.4 (Part 1)**: `κ(G) ≤ λ(G)` for every graph `G`. -/
theorem vertexConnectivity_le_edgeConnectivity :
    G.vertexConnectivity ≤ G.edgeConnectivity := by
  sorry

/-- **Diestel Section 1.4 (Part 2)**: `λ(G) ≤ δ(G)` for every finite graph `G`. -/
theorem edgeConnectivity_le_minDegree [Fintype V] [DecidableRel G.Adj] :
    G.edgeConnectivity ≤ (G.minDegree : ENat) := by
  sorry

/-- **Diestel Proposition 1.4.1**:
The vertices of a finite connected graph `G` can be enumerated as `v₀, v₁, ..., v_{n-1}`
such that for every `i < n`, the prefix `{v₀, ..., vᵢ}` induces a connected subgraph. -/
theorem exists_connected_vertex_ordering [Fintype V] (hconn : G.Connected) :
    ∃ (v : Fin (Fintype.card V) ≃ V), ∀ (i : Fin (Fintype.card V)),
      (G.induce {x : V | ∃ j ≤ i, v j = x}).Connected := by
  sorry

/-- **Diestel Theorem 1.4.2 (Mader 1972)**:
Every finite graph `G` of average degree at least `4k` (`2 * |E(G)| ≥ 4 * k * |V|`)
has a `k`-connected subgraph (equivalently, a non-empty subset `U` whose induced
subgraph `G[U]` is `k`-connected). -/
theorem exists_induced_subgraph_isVertexConnected [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (havg : 4 * k * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ (U : Finset V), (G.induce (U : Set V)).IsVertexConnected k := by
  sorry

end SimpleGraph

