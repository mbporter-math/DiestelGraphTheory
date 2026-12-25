import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Trails

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V]

/-- **Diestel Section 1.8 — Eulerian graph (Diestel's convention)**:
A connected graph `G` that admits an Euler tour.
(Note: This includes the 1-vertex graph `K₁`, which is connected and admits `Walk.nil`,
while excluding graphs with extra isolated vertices.) -/
def IsEulerian : Prop :=
  G.Connected ∧ ∃ (u : V) (c : G.Walk u u), c.IsEulerian

/-- **Alternate convention 1 (allowing isolated vertices)**:
`G` admits a closed Eulerian trail, without requiring `G` to be connected
(so isolated vertices outside the tour's component are permitted, though `V` must still
be nonempty to supply a basepoint `u`). -/
def HasClosedEulerianTrail : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsEulerian

/-- **Alternate convention 2 (nonempty edge set)**:
Some authors require an Eulerian graph to be connected, admit an Euler tour, and contain
at least one edge (excluding `K₁`). -/
def IsNontrivialEulerian : Prop :=
  G.IsEulerian ∧ G.edgeSet.Nonempty

/-- Diestel's `IsEulerian` is equivalent to having a closed Eulerian trail together with
connectedness. -/
theorem isEulerian_iff_connected_and_hasClosedEulerianTrail :
    G.IsEulerian ↔ G.Connected ∧ G.HasClosedEulerianTrail :=
  Iff.rfl

/-- On a connected graph, Diestel's `IsEulerian` coincides with `HasClosedEulerianTrail`. -/
theorem Connected.isEulerian_iff_hasClosedEulerianTrail (hconn : G.Connected) :
    G.IsEulerian ↔ G.HasClosedEulerianTrail :=
  ⟨fun h => h.2, fun h => ⟨hconn, h⟩⟩

/-- When `G` has at least one edge, `HasClosedEulerianTrail` forces every non-isolated
vertex to lie in the tour's component, so `IsEulerian` is `HasClosedEulerianTrail` plus
no isolated vertices (`∀ v, (G.neighborSet v).Nonempty`). -/
theorem isEulerian_iff_hasClosedEulerianTrail_of_edgeSet_nonempty
    (hedge : G.edgeSet.Nonempty) :
    G.IsEulerian ↔ G.HasClosedEulerianTrail ∧ ∀ v : V, (G.neighborSet v).Nonempty := by
  sorry

end SimpleGraph

