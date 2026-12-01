# Necessary conditions for Erdős Problem 835

These results constrain a hypothetical proper coloring of the `k`-subsets of a `2k`-set with `k + 1` colors. The existence question remains open. [Erdős Problem 835](https://www.erdosproblems.com/835)

- When `k + 1` is prime and `k ≥ 2`, the minimum total degree of any polynomial representing the coloring on indicator vectors is exactly `k`. The proof uses the up and down maps on the Boolean lattice. [Degree argument](Erdos835Degree.md)
- A point permutation that preserves each color has all cycles of the same length, equal to its order, and that length divides `k`. Each prime `p` dividing the order also satisfies `p ∣ k / p + 1` and `p² ∤ k`. In particular, every such permutation is the identity at `k = 16`. [Symmetry argument](Erdos835Symmetry.md)

Use the pinned Lean toolchain and run `lake exe cache get` followed by `lake build`. The proved results are in `Erdos835Degree.lean` and `Erdos835SymmetryResults.lean`, and their axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`.

The `exact` directory contains separately checked adapters for the registered Formal Conjectures statement, at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. These import the Formal Conjectures module and the compiled modules from this project. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/835.lean)
