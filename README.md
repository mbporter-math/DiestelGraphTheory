# Diestel Graph Theory in Lean 4

A formalization of Reinhard Diestel's textbook *Graph Theory* in Lean 4 and Mathlib.

## Goals

1. Formalize definitions, propositions, lemmas, and theorems from Diestel's *Graph Theory*, cross-referenced against existing Mathlib results.
2. Identify general-purpose graph theory API missing from Mathlib and upstream it via pull requests.

## Repository Structure

* `DiestelGraphTheory/Correspondence.lean` — Section-by-section cross-reference mapping Diestel's terminology and results to their Mathlib equivalents (and noting gaps).
* `DiestelGraphTheory/Chapter01/` — Formalizations of Chapter 1 (*The Basics*), organized by section (`Section02.lean` through `Section10.lean`).
* `DiestelGraphTheory/Mathlib/` — General-purpose `SimpleGraph` lemmas staged in a directory hierarchy mirroring `mathlib4` for upstream pull requests.

## Current Progress

* **Chapter 1 (*The Basics*)**:
  * **Section 1.1**: Mapped to existing Mathlib definitions (`Correspondence.lean`).
  * **Section 1.2**: Complete (including Proposition 1.2.2 on subgraphs of high minimum degree).
  * **Section 1.3**: Complete (including Propositions 1.3.1–1.3.3 on paths/cycles of minimum degree, girth/diameter, and the Moore bound).
  * **Sections 1.4–1.9**: Definitions and theorem statements formalized (`sorry` placeholders queued for proofs).
  * **Section 1.10**: Complete (foundational structures and `SimpleGraph` bridges for hypergraphs, directed graphs, and multigraphs).

## Building

This project targets Lean / Mathlib `v4.33.1`. To build locally:

```bash
lake exe cache get
lake build
```

