# Functional Data Structures and Algorithms — Isabelle/HOL

A collection of formalizations, proofs, and exercise solutions in **Isabelle/HOL**, following the book *Functional Data Structures and Algorithms: A Proof Assistant Approach* (Tobias Nipkow et al.).

## Repository Structure

Each topic follows a two-stage workflow:

* **Draft files (`*_draft.thy`)** — Working scratchpads containing initial definitions, proof experiments, debugging notes, and work-in-progress exercises.
* **Refined folders (e.g., `sorting/`)** — Cleaned, modular theories refactored from the corresponding draft files with clear import hierarchies and self-contained proofs.

### Example: `sorting/`

```text
sorting/
├── Sorting.thy            # Shared definitions (sorted), locales, and uniqueness theorems
├── Insertion_Sort.thy     # Insertion sort correctness, time bounds, and stable keyed variant
├── Quick_Sort.thy         # Functional quicksort correctness
├── Merge_Sort.thy         # Top-down, bottom-up, and natural merge sort (correctness & bounds)
└── Sorting_Exercises.thy  # Chapter 2 exercises (2.1–2.7)
```

## Usage

1. Install [Isabelle/HOL](https://isabelle.in.tum.de/).
2. Keep all `.thy` files for a given topic inside the same folder so local imports resolve automatically.
3. Open any theory file (such as `sorting/Sorting_Exercises.thy`) in **Isabelle/jEdit** to check the proofs interactively.
