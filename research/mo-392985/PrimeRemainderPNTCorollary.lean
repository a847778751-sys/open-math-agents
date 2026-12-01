import PrimeRemainderSolution
import PrimeNumberTheoremAnd.Consequences
/-!
# Normalization by the prime number theorem

This optional source rewrites the estimate in terms of natural logarithms.
Build the main project in this directory, then build
`PrimeNumberTheoremAnd.Consequences` from commit
`55270df807213fc3584523d09e0311d7dc073ff5` of the repository below.
From that build, add this project's `.lake/build/lib/lean` to `LEAN_PATH`
and run `lake env lean` on this file.

https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
-/

open Filter Finset Asymptotics
open scoped Topology

namespace PrimeRemainderDescents

/-- The prime number theorem converts the denominator from the prime-counting
function to the traditional logarithmic main term. -/
theorem primeDescents_pnt_asymptotic {q : ℕ} (hq : 1 < q) :
    (fun x : ℝ => (primeDescents q ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x => x * Real.log (Real.log x) / (2 * Real.log (q : ℝ) * Real.log x)) := by
  let p : ℝ → ℝ := fun x => Nat.primeCounting ⌊x⌋₊
  let s : ℝ → ℝ := fun x => Real.logb (q : ℝ) (Real.log x) / 2
  have ht := primeDescents_tendsto_real hq uniformPrimePairBound
  have ht2 : Tendsto (fun x : ℝ => 2 * ((primeDescents q ⌊x⌋₊ : ℝ) /
      (p x * Real.logb (q : ℝ) (Real.log x)))) atTop (𝓝 (1 : ℝ)) := by
    simpa only [p, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using Filter.Tendsto.const_mul (2 : ℝ) ht
  have hq' : (fun x : ℝ => (primeDescents q ⌊x⌋₊ : ℝ)) ~[atTop] (p * s) := by
    apply isEquivalent_of_tendsto_one
    apply ht2.congr
    intro x
    simp only [Pi.div_apply, Pi.mul_apply, s, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hp' : p ~[atTop] (fun x : ℝ => x / Real.log x) := pi_alt'
  have h := hq'.trans (hp'.mul (show s ~[atTop] s from IsEquivalent.refl))
  apply h.congr_right
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply, s, Real.logb, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The asymptotic for the original fractional-part sum in MathOverflow 392985. -/
theorem fractional_prime_descents_pnt_asymptotic {q : ℕ} (hq : 1 < q) :
    (fun x : ℝ ↦
      ((∑' j : ℕ, ((range (Nat.primeCounting ⌊x⌋₊)).filter (fun i ↦
        Int.fract ((primeMinusOne (i + 1) : ℝ) / (q : ℝ) ^ (j + 1)) <
          Int.fract ((primeMinusOne i : ℝ) / (q : ℝ) ^ (j + 1)))).card : ℕ) : ℝ)) ~[atTop]
      (fun x => x * Real.log (Real.log x) / (2 * Real.log (q : ℝ) * Real.log x)) := by
  apply (primeDescents_pnt_asymptotic hq).congr_left
  exact Eventually.of_forall fun x =>
    congrArg (fun k : ℕ => (k : ℝ)) (primeDescents_eq_fractional_sum hq x)

end PrimeRemainderDescents
