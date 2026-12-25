import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **Diestel Section 1.6 — Odd and even cycles**:
A closed walk `c : G.Walk u u` is an odd (resp. even) cycle if `c.IsCycle` and `Odd c.length`
(resp. `Even c.length`). -/
def Walk.IsOddCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ Odd c.length

def Walk.IsEvenCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ Even c.length

end SimpleGraph

