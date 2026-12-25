import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic

-- Direct proof
--example {V : Type*} (G : SimpleGraph V) (u v : V) (h : G.Adj u v) :
--    u ≠ v ∧ G.Adj v u := by
--  have h1 : u ≠ v := G.ne_of_adj h
--  have h2 : G.Adj v u := G.symm h
--  exact ⟨h1, h2⟩

-- Proof by contradiction
--example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
--    (v : V) (hd : 0 < G.degree v) : G ≠ ⊥ := by
--  by_contra hbot
--  subst hbot
--  simp at hd

-- Proof by mathematical induction
--example (P : ℕ → Prop) (hstep : ∀ n, (∀ m < n, P m) → P n) (n : ℕ) : P n := by
--  induction n using Nat.strong_induction_on with
--  | h n ih => exact hstep n ih

-- Extremal principle
--example {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ) :
--    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
--  exact Finset.exists_max_image S f hS

-- Iterative improvement
-- example: Given a linearly independent set, we can find
--   a basis using vectors from the set
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]

lemma exists_erase_span_eq_top {S : Finset V}
    (hS : Submodule.span K (S : Set V) = ⊤)
    (hli : ¬ LinearIndependent K (fun x : S => (x : V))) :
    ∃ v ∈ S, Submodule.span K ((S.erase v : Finset V) : Set V) = ⊤ := by
  rw [linearIndependent_iff_notMem_span, not_forall] at hli
  obtain ⟨⟨v, hvS⟩, hmem⟩ := hli
  rw [not_not] at hmem
  refine ⟨v, hvS, ?_⟩
  have h_eq :
      ((fun x : S => (x : V)) '' (Set.univ \ {⟨v, hvS⟩})) =
        ((S.erase v : Finset V) : Set V) := by
    ext x
    simp [and_comm]
  rw [h_eq] at hmem
  have h_span : Submodule.span K ((S.erase v : Finset V) : Set V) = Submodule.span K (S : Set V) := by
    conv_rhs => rw [← Finset.insert_erase hvS, Finset.coe_insert]
    exact (Submodule.span_insert_eq_span hmem).symm
  rw [h_span, hS]

theorem exists_basis_subset_of_span_eq_top
    (S : Finset V) (hS : Submodule.span K (S : Set V) = ⊤) :
    ∃ B ⊆ S, Nonempty (Module.Basis B K V) := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hli : LinearIndependent K (fun x : S => (x : V))
    · refine ⟨S, Finset.Subset.rfl, ⟨Module.Basis.mk hli ?_⟩⟩
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hS]
    · obtain ⟨v, hvS, hS'⟩ := exists_erase_span_eq_top hS hli
      have hcard : (S.erase v).card < n := by
        rw [← h]
        exact Finset.card_erase_lt_of_mem hvS
      obtain ⟨B, hB_sub, hB_basis⟩ := ih (S.erase v).card hcard (S.erase v) hS' rfl
      exact ⟨B, hB_sub.trans (Finset.erase_subset v S), hB_basis⟩

-- Double counting
--example {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
--    [DecidableRel R] :
--    ∑ a ∈ A, (B.filter (R a ·)).card = ∑ b ∈ B, (A.filter (R · b)).card := by
--  simp_rw [Finset.card_filter]
--  exact Finset.sum_comm

-- Pigeonhole Principle
--example {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β)
--    (hmaps : ∀ a ∈ A, f a ∈ B) (hcard : B.card < A.card) :
--    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f y := by
--  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps

-- Invariants
--example {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
--    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
--    H.degree (φ v) = G.degree v := by
--  exact φ.degree_eq v

-- Planar dual graphs
--example {α : Type*} (M : Matroid α) : M✶✶ = M := by
--  exact M.dual_dual

-- Averaging Method
-- If the sum of f over a nonempty set S is ≥ |S| * c, some x ∈ S has f(x) ≥ c
--example {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ) (c : ℕ)
--    (hsum : S.card * c ≤ ∑ x ∈ S, f x) :
--    ∃ x ∈ S, c ≤ f x := by
--  by_contra! hlt
--  have : ∑ x ∈ S, f x < ∑ _x ∈ S, c := Finset.sum_lt_sum_of_nonempty hS hlt
--  simp at this
--  omega

-- Graph Modification / Edge Switching
-- Replace two edges `s(a, b)` and `s(c, d)` with `s(a, c)` and `s(b, d)`
--def twoSwitch {V : Type*} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
--  (G.deleteEdges {s(a, b), s(c, d)}) ⊔ SimpleGraph.fromEdgeSet {s(a, c), s(b, d)}

-- Verify that `a` and `c` become adjacent when `a ≠ c`
--example {V : Type*} (G : SimpleGraph V) (a b c d : V) (hac : a ≠ c) :
--    (twoSwitch G a b c d).Adj a c := by
--  simp [twoSwitch, hac]

-- Splitting / Decomposition (Cut-vertices & Minimal Separators)
--example {V : Type*} (G : SimpleGraph V) (v : V) (A B : Set V)
--    (hcover : A ∪ B ∪ {v} = Set.univ)
--    (hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
--    (x y : V) (hadj : G.Adj x y) :
--    (x ∈ A ∪ {v} ∧ y ∈ A ∪ {v}) ∨ (x ∈ B ∪ {v} ∧ y ∈ B ∪ {v}) := by
--  have hx : x ∈ A ∪ B ∪ {v} := by simp [hcover]
--  have hy : y ∈ A ∪ B ∪ {v} := by simp [hcover]
--  grind

-- Tactics or Automation Engines
--   simp - use simple rules like x + 0 = x to finish
--   grind - congruence and case-splitting
--   omega - linear arithmetic (integer)
--   linearith  - linear arithmetic (rational/real)
--   ring - polynomials
--   norm_num - computes numerical expressions
--   aesop - logic and sets
--   decide - computable propositions
--   tauto - propositional logic

