# Integer-log counterexamples for OEIS A391118 and A084162

## A391118 divisor gaps

The registered integer-log subgoal `oeis-a391118.R1.H2` is false. At `n = 3` the allowed divisors are `4` and `5`, so `B(3) = {4, 5, 8}`. The gap from `5` to `8` is three, whereas the integer bound is `(Nat.log 3 3)^C = 1` for every natural exponent `C`. The declaration `OMA.disproof` proves the negation of the exact subgoal. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/5adda270ce9b8a94683d9de2b3ce4d33a0988a8e/reductions/oeis-a391118.R1.lean)

The original conjecture uses natural logarithms and remains open here. The theorem `OMA.A391118.corrected_iff_original` proves that replacing the integer base with `Nat.log 3 n + 1` gives a formulation equivalent to the original statement. For `n ≥ 3` the two logarithmic bases bound each other by fixed positive powers, so changing the exponent absorbs the rounding and base change. [OEIS A391118](https://oeis.org/A391118)

## A084162 record prime gaps

The registered integer-log subgoal `oeis-a084162.R1.H2` is false. The first record gap goes from `2` to `5` and has size `3`. Its integer bound is `2 * (Nat.log 3 5)^2 = 2`. The declaration `OMA.A084162.integer_core_false` proves the negation of the exact subgoal. The original conjecture has a fixed constant and a natural logarithm. Its first record satisfies that bound, and the full conjecture remains open here. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/5adda270ce9b8a94683d9de2b3ce4d33a0988a8e/reductions/oeis-a084162.R1.lean) · [OEIS A084162](https://oeis.org/A084162)

## Verify

Build with the pinned Lean toolchain from Elan.

```sh
lake exe cache get
lake build
```

The audit checks three declarations against the unchanged registered types and reports their Lean axiom dependencies. The vendored files preserve the original sources, including their two placeholders for the original conjectures. All three audited declarations depend only on Lean's standard axioms.
