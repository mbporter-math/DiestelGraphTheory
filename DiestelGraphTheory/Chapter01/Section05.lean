import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- In a tree `T` rooted at `r`, vertex `x` is an **ancestor** of `y` (`x ≤_T y` in
Diestel's tree-order) if `x` lies on the unique path in `T` from `r` to `y`. -/
def TreeLe (T : SimpleGraph V) (r x y : V) : Prop :=
  ∃ p : T.Walk r y, p.IsPath ∧ x ∈ p.support

/-- Two vertices `x, y` are **comparable in the tree-order** of `(T, r)`. -/
def TreeComparable (T : SimpleGraph V) (r x y : V) : Prop :=
  TreeLe T r x y ∨ TreeLe T r y x

/-- A `T`-path in `G` (for `T` on vertex set `U : Set V`) is a nontrivial path in `G`
whose endpoints lie in `U` and whose internal vertices lie outside `U`. -/
def IsSubgraphPath (U : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ¬ p.Nil ∧ u ∈ U ∧ v ∈ U ∧
  ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ U

/-- **Diestel Section 1.5 (Definition of Normal Tree)**:
A rooted tree `(T, r)` on `U : Set V` contained in `G` is **normal in `G`** if the
ends of every `T`-path in `G` are comparable in the tree-order of `(T, r)`. -/
def IsNormalTree {U : Set V} (T : SimpleGraph U) (r : U) : Prop :=
  T.IsTree ∧
  (∀ a b : U, T.Adj a b → G.Adj a b) ∧
  ∀ {u v : V} (p : G.Walk u v), G.IsSubgraphPath U p →
    ∃ (hu : u ∈ U) (hv : v ∈ U), TreeComparable T r ⟨u, hu⟩ ⟨v, hv⟩

/-- A spanning rooted tree `(T, r)` (`T ≤ G` on all of `V`) is **normal in `G`**
if the ends of every `T`-path in `G` are comparable in the tree-order of `(T, r)`. -/
def IsNormalSpanningTree (T : SimpleGraph V) (r : V) : Prop :=
  T.IsTree ∧ T ≤ G ∧
  ∀ {u v : V} (p : G.Walk u v), G.IsSubgraphPath Set.univ p → TreeComparable T r u v

/-- **Diestel Section 1.5 (Spanning Normal Tree Characterization)**:
When `T` is a **spanning** rooted tree of `G` (`T ≤ G` on all of `V`), `T` is normal
in `G` if and only if any two vertices adjacent in `G` are comparable in the
tree-order of `(T, r)`. -/
theorem isNormalSpanningTree_iff {T : SimpleGraph V} (r : V) (htree : T.IsTree) (hle : T ≤ G) :
    G.IsNormalSpanningTree T r ↔
    (∀ u v : V, G.Adj u v → TreeComparable T r u v) := by
  sorry

/-- **Diestel Corollary 1.5.2**:
The vertices of a tree can always be enumerated, say as v_1, ..., v_n, so that every
v_i with i >= 2 has a unique neighbor in {v_1, ..., v_i-1}. -/
theorem IsTree.exists_leaf_ordering [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (v : Fin (Fintype.card V) ≃ V), ∀ (i : Fin (Fintype.card V)), 0 < i.1 →
      ∃! (j : Fin (Fintype.card V)), j < i ∧ T.Adj (v j) (v i) := by
  sorry

/-- **Diestel Corollary 1.5.4**:
If T is a tree and G is any graph with delta(G) >= |T| - 1, then G has a subgraph
isomorphic to T. -/
theorem IsTree.exists_hom_of_le_minDegree {W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : Fintype.card V - 1 ≤ H.minDegree) :
    ∃ (f : T →g H), Function.Injective f := by
  sorry

/-- **Diestel Proposition 1.5.5**:
Every connected graph contains a normal spanning tree, with any specified vertex as
its root. -/
theorem Connected.exists_normalSpanningTree [Fintype V]
    (hconn : G.Connected) (r : V) :
    ∃ (T : SimpleGraph V), G.IsNormalSpanningTree T r := by
  sorry

end SimpleGraph

