import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Set.Card

namespace SimpleGraph

namespace Subgraph

variable {V : Type*} {G : SimpleGraph V}

/-- The edges that survive deleting the vertex set `s` are those with no endpoint in `s`. -/
lemma edgeSet_deleteVerts (H : G.Subgraph) (s : Set V) :
    (H.deleteVerts s).edgeSet = {e ∈ H.edgeSet | ∀ x ∈ e, x ∉ s} := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Subgraph.mem_edgeSet, Subgraph.deleteVerts_adj, Set.mem_ofPred_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨_, ha, _, hb, hab⟩
      refine ⟨hab, ?_⟩
      rintro x (rfl | rfl) <;> assumption
    · rintro ⟨hab, hnot⟩
      exact ⟨H.edge_vert hab, hnot a (Or.inl rfl), H.edge_vert hab.symm, hnot b (Or.inr rfl), hab⟩

/-- The edges at `v` correspond to the neighbors of `v`. -/
lemma incidenceSet_eq_image_neighborSet (H : G.Subgraph) (v : V) :
    H.incidenceSet v = (fun w => s(v, w)) '' H.neighborSet v := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Subgraph.incidenceSet, Subgraph.mem_edgeSet, Set.mem_ofPred_eq, Sym2.mem_iff,
      Set.mem_image, Subgraph.mem_neighborSet, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, hvw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩

/-- The coerced graph `H.coe` on `↥H.verts` has the same number of edges (`ncard`) as the
subgraph `H`. -/
lemma ncard_edgeSet_coe (H : G.Subgraph) : H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← image_coe_edgeSet_coe H,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

end Subgraph

end SimpleGraph

