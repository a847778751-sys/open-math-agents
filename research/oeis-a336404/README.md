# OEIS A336404 fractional-part density

For every real `x` in `(0,1)` and every `ε > 0`, there is an integer `n ≥ 2` such that the fractional part of `p_n/π(n)` is within `ε` of `x`. Here `p_n` is the nth prime and `π(n)` counts the primes at most `n`. The theorem `OMA.solution` has the exact type of the registered H2 step. [OEIS A336404](https://oeis.org/A336404) · [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/blob/5adda270ce9b8a94683d9de2b3ce4d33a0988a8e/reductions/oeis-a336404.R1.lean)

The prime number theorem gives `p_n/π(n) ≥ log(n)/2` eventually. A quantitative error bound for the Chebyshev function gives a prime in every sufficiently large interval `(t, t + 4t/log(t)^3]`. Applying this at `p_n` and using `π(p_n)=n` bounds the upper increment of `p_n/π(n)` by `16/log(n)`. Starting sufficiently far out, take the first index at which the ratio reaches an integer plus `x`. The upper-increment bound makes its overshoot smaller than both `ε` and `1-x`. [Formalized quantitative prime number theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/MediumPNT.lean#L4135)

Two companion lemmas concern the original integer sequence `a(n)`. For `π(n) > 1`, primality gives a nonzero remainder, so `a(n) ≥ floor(n/π(n))`. Consequently `a(n)` tends to infinity, and each fixed value occurs at only finitely many indices. The H1 surjectivity question remains open here.

## Verify

Build with the pinned Lean toolchain from Elan.

```sh
lake exe cache get
lake build
```

The audit reports `[propext, Classical.choice, Quot.sound]` for `OMA.solution` and the two companion lemmas. The two vendored Left to Solve files preserve the registered definitions and the original placeholder for the full conjunction. The axiom audit checks that the proved results are independent of that placeholder. The standalone project imports the pinned `PrimeNumberTheoremAnd` project.
