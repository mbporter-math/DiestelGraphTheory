import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Minimal

/-!
Diestel's *Graph Theory* — Formalization Correspondence

Chapter 1: The Basics

Section 1.1 Graphs
Graph: (G : SimpleGraph V)
Vertex, Vertex Set: V is the set of vertices
Edge: Sym2 V (s(u, v))
Edge Set: G.edgeSet : Set (Sym2 V)
Finite edge finset: G.edgeFinset : Finset (Sym2 V)
Order: Fintype.card V or Nat.card V
Edgeless graph on V: ⊥ : SimpleGraph V
Empty order [IsEmpty V]
Trivial graph: [Subsingleton V] or Nat.card V = 1
Incident: e ∈ G.incidenceSet v
End: endpoints of e are u ∈ e
Adjacent Vertices: G.Adj u v
Adjacent Edges: (e₁ ∩ e₂).Nonempty
E(v) (edges incident to v): G.incidenceSet v, G.incidenceFinset v
X-Y edges: G.edgeSetBetween X Y, Rel.interedges G.Adj X Y
Complete Graph K^n:
  generally: ⊤ : SimpleGraph V, completeGraph V
  on specified vertices: ⊤ : SimpleGraph (Fin n)
Independent Set of Vertices: G.IsIndepSet s
Independent Set of Edges (Matching): M : G.Subgraph with M.IsMatching
Isomorphic: Nonempty (G ≃g H)
Isomorphism: G ≃g H, SimpleGraph.Iso G H
Automorphism: G ≃g G
Graph Invariant: any function f : ∀ {V : Type*}, SimpleGraph V → α
  accompanied by a lemma G ≃g H → f G = f H.
Union: G ⊔ H
Intersection: G ⊓ H
Difference: G \ H
Complement: Gᶜ
Disjoint Graphs: Disjoint G H
Subgraph and Supergraph: H : G.Subgraph
Induced Subgraph: G.induce U
Deleting Vertices: G.induce Uᶜ, G.deleteVerts U
Removing Edges: G.deleteEdges s
Adding Edges: G ⊔ SimpleGraph.fromEdgeSet s
Join Operation: SimpleGraph.join G₁ G₂
Line Graph: G.lineGraph : SimpleGraph G.edgeSet
Edge Maximal (relative to property P): Maximal P H
Spanning Subgraph: H ≤ G
Subgraph Maximal (relative to property P): Maximal (fun H : G.Subgraph => P H) H
Maximal Edge Set: Maximal P F (F is the edge set and P is the property)
Maximal Vertex Set: Maximal P S (S is the vertex set and P is the property)

Section 1.2 The degree of a vertex
Neighbor: G.Adj v u or u ∈ G.neighborSet v
Neighborhood: G.neighborSet v / G.neighborFinset v
Neighborhood of a set: 	G.neighborSet '' U
Degree: G.degree v
Isolated vertex: G.degree v = 0 or G.neighborSet v = ∅ or G.IsIsolated v
Minimum degree: G.minDegree
Maximum degree: G.maxDegree
k-regular: G.IsRegularOfDegree k
Cubic (3-regular): G.IsRegularOfDegree 3
average degree: use sum of degrees, ∑ v, G.degree v
epsilon = |E| / |V|: use number of edges, G.edgeFinset.card
min degree <= degree(v): G.minDegree_le_degree
degree(v) <= maxdegree: G.degree_le_maxDegree
Handshaking Lemma: SimpleGraph.sum_degrees_eq_twice_card_edges
min degree * num vertices <= sum of degrees: use G.minDegree_le_degree
sum of degrees <= max degree * num vertices: use G.degree_le_maxDegree
Proposition 1.2.1: SimpleGraph.even_card_odd_degree_vertices

Section 1.3 Paths and cycles

Walk: G.Walk u v
Ends of a walk/path: u and v in G.Walk u v
Length of a walk/path (number of edges): p.length
Closed walk: G.Walk u u
Path: p.IsPath
Vertex list of walk: p.support : List V
Inner vertices: p.support.tail.dropLast
Linked vertices: G.Reachable u v
Distinct vertices implies path: SimpleGraph.Walk.IsPath.mk'
Every walk contains a path: p.bypass : G.Walk u v
  p.bypass_isPath proves p.bypass.IsPath
  p.bypass_support_subset proves its vertices are a subset of p.support
Px_i: p.takeUntil x hx
x_iP: p.dropUntil x hx.
x_iPx_j: p.subwalk, IsSubwalk
Open-end subpaths: use .tail or .dropLast
Cycle: p.IsCycle
k-cycle: p.IsCycle ∧ p.length = k
Girth: G.girth
Induced cycle: p.IsChordless or G.IsInducedCycle
Eccentricity: G.eccent
Distance: G.dist x y
Diameter: G.diam
Radius: G.radius
Center (central vertex): G.center
Length of a cycle: p.length
Open ball: G.ball v r
Chord: p.Ischord
rad(G) <= diam(G): G.rad_le_diam
diam(G) <= 2rad(G): G.diam_le_two_mul_rad

Section 1.4 Connectivity
Connected: G.Connected
Component: G.ConnectedComponent
Number of components: Nat.card G.ConnectedComponent
Bridge: G.IsBridge e
Bridges are precisely edges that do not lie on any
  cycle: G.isBridge_iff_mem_and_forall_cycle_notMem
Cutvertex: G.IsCutVertex v
l-edge-connected: G.IsEdgeConnected l

Section 1.5 Trees and forests
acyclic, forest: G.IsAcyclic
tree: G.IsTree
leaf: G.IsLeaf v
every nontrivial tree has at least two leaves: IsTree.exists_ne_and_degree_eq_one
if we remove a leaf from a tree, what remains is still a tree: IsTree.induce_compl_singleton
Theorem 1.5.1
  T is a tree iff any two vertices of T are linked by a unique path
    in T: G.isTree_iff_connected_and_unique_path
  T is a tree iff T is minimally connected, i.e. T is connected but T-e is
    disconnected for every edge e in T: G.isTree_iff_connected_and_forall_not_isBridge
  T is a tree iff T is maximally acyclic, i.e. T contains no cycle
    but T+xy does for any two non-adjacent vertices x,y in T:
    G.isTree_iff_isAcyclic_and_forall_not_adj_not_isAcyclic
every connected graph contains a spanning tree: G.Connected.exists_isTree_le
a minimal connected spanning subgraph is a tree: follows directly from second part
  of Theorem 1.5.1
Corollary 1.5.3. A connected graph with n vertices is a tree if and only if it has
  n-1 edges root: IsTree.card_edgeFinset and isTree_iff_connected_and_card
rooted tree: just a tree and a vertex r

Section 1.6 Bipartite graphs
r-partite, bipartite: SimpleGraph.Colorable r, SimpleGraph.Colorable 2
complete bipartite: completeBipartiteGraph
complete multipartite: completeMultipartiteGraph
star: starGraph
Proposition 1.6.1. A graph is bipartite if and only if it contains no odd cycles.
  SimpleGraph.colorable_two_iff_forall_not_odd_cycle

Section 1.7 Contraction and minors
nothing in this section is in Mathlib

Section 1.8 Euler tours
Euler tour: p.IsEulerian
Theorem 1.8.1 A connected graph is Eulerian if and only if every vertex has even degree.
  SimpleGraph.exists_isEulerian_iff

Section 1.9 Some linear algebra
incidence matrix: G.incMatrix α : Matrix V G.edgeSet α
adjacency matrix: G.adjMatrix α : Matrix V V α

Section 1.10 Other notions of graphs
nothing in this section is in Mathlib

-/

