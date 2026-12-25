import DiestelGraphTheory.Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace SimpleGraph

namespace Subgraph

variable {V : Type*} {G : SimpleGraph V}

/-- The number of neighbors of `v` equals the degree of `v` -/
lemma degree_eq_ncard_neighborSet (H : G.Subgraph) (v : V) [Fintype (H.neighborSet v)] :
    H.degree v = (H.neighborSet v).ncard := by
  rw [degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Edge-count analogue of `Subgraph.coe_degree`. -/
lemma card_edgeFinset_coe (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← ncard_edgeSet_coe, Set.ncard_eq_toFinset_card']
  rfl

end Subgraph

end SimpleGraph

