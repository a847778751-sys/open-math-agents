import PrimeRemainderAsymptotic
import PrimePairUniformSieve
import PrimeSieveCutoff

/-!
# An asymptotic for the prime remainder descents of MathOverflow 392985

The uniform prime-pair estimate comes from a Selberg upper-bound sieve.
The remaining modules prove the padded-digit variance and use it to
control the contribution from small gaps. Bertrand's postulate bounds
the endpoints and the contribution from large gaps.

https://mathoverflow.net/questions/392985
-/

namespace PrimeRemainderDescents

open Filter Finset
open scoped Topology

/-- The unconditional uniform prime-pair upper bound. -/
theorem uniformPrimePairBound : UniformPrimePairBound := by
  apply uniformPrimePairBound_of_even
  simpa only [UniformEvenPrimePairBound, even_iff_two_dvd, primePairMultiplicity,
    totientWeight, PrimeRemainderSieve.primePairMultiplicity, PrimeRemainderSieve.totientWeight] using
    PrimeRemainderSieve.uniformEvenPrimePairBound_of_cutoff chooseSieveCutoff

/-- A quantitative asymptotic at natural cutoffs for every fixed base q ≥ 2. -/
theorem primeDescents_quantitative_unconditional {q : ℕ} (hq : 1 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℕ in atTop,
      |(primeDescents q x : ℝ) - Nat.primeCounting x * Real.logb q (Real.log x) / 2| ≤
        B * Nat.primeCounting x * (√(√(Real.logb q (Real.log x))))^3 :=
  primeDescents_quantitative hq uniformPrimePairBound

/-- As x grows, the normalized sum of fractional-part descents in
MathOverflow 392985 tends to one half. The primes are indexed from zero. -/
theorem fractional_prime_descents_tendsto {q : ℕ} (hq : 1 < q) :
    Tendsto (fun x : ℝ ↦
      ((∑' j : ℕ, ((range (Nat.primeCounting ⌊x⌋₊)).filter (fun i ↦
        Int.fract ((primeMinusOne (i + 1) : ℝ) / (q : ℝ)^(j + 1)) <
          Int.fract ((primeMinusOne i : ℝ) / (q : ℝ)^(j + 1)))).card : ℕ) : ℝ) /
        (Nat.primeCounting ⌊x⌋₊ * Real.logb q (Real.log x)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  apply (primeDescents_tendsto_real hq uniformPrimePairBound).congr
  intro x
  rw [← primeDescents_eq_fractional_sum hq x]

end PrimeRemainderDescents
