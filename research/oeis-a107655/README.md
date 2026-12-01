# A consequence of OEIS A107655

The conjectured bound of twelve divisors for the least totient witness would imply that there are infinitely many primes of the form `2^a * 3^b + 1`. The Lean theorem `OMA.A107655.infinite_explicit_Pierpont_of_A107655` uses the original A107655 proposition as a hypothesis. Infinitude of these Pierpont primes is the `p - 1` variant of the lowest class in Erdős Problem 1055. [OEIS A107655](https://oeis.org/A107655) · [Erdős Problem 1055](https://www.erdosproblems.com/1055)

For each large prime `t`, Fermat's little theorem gives an admissible exponent `(2^t - 2) / t`, witnessed by `2^(2^t - 1)`. The only possible divisor counts up to twelve are `2, 4, 6, 8, 10, 12`. A direct factorization argument modulo three rules out ten at large exponents. Every prime factor of a remaining witness then has a predecessor with prime factors drawn from `2` and `3`. A finite set of such primes would bound the witnesses and their totients.

The file imports the exact registered `OMAStatements.S_oeis_a107655` module. The conclusion was elaborated in the pinned Left to Solve checker project, with only `propext`, `Classical.choice`, and `Quot.sound` in its axiom audit.
