import Mathlib

/-!
# Bounded search for consecutive cube-full integers

There is no consecutive cube-full pair starting between `1` and `100000`, inclusive.
The even member must be a multiple of eight, so the search checks those multiples
and their immediate neighbors. This certifies the finite range only.
-/

namespace Erdos366Bounded

/-- A natural number is cube-full if each of its prime factors divides it to the third power. -/
def CubeFull (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 3 ∣ n

private def checkFull (n : ℕ) : Bool :=
  n.primeFactorsList.all fun p => decide (p ^ 3 ∣ n)

private theorem checkFull_of_full {n : ℕ} (h : CubeFull n) : checkFull n = true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact decide_eq_true (h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))

private def checkEven (x : ℕ) : Bool :=
  !(checkFull x && (checkFull (x - 1) || checkFull (x + 1)))

-- A cube-full even integer is a multiple of eight. Only those integers need testing.
private def clearBlock (block : ℕ) : Bool :=
  (List.range 125).all fun i => checkEven (8 * (125 * block + i + 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem clearBlocks (block : ℕ) (h : block < 100) : clearBlock block = true := by
  interval_cases block <;> decide +kernel

private theorem noNeighbor (x : ℕ) (hx : 0 < x) (hlim : x ≤ 100000) (hx8 : 8 ∣ x) :
    ¬ (CubeFull x ∧ (CubeFull (x - 1) ∨ CubeFull (x + 1))) := by
  let index := x / 8 - 1
  have hdiv := Nat.mod_eq_zero_of_dvd hx8
  have hblock : index / 125 < 100 := by omega
  have hindex : index % 125 ∈ List.range 125 := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp (clearBlocks (index / 125) hblock) _ hindex
  have heq : 8 * (125 * (index / 125) + index % 125 + 1) = x := by omega
  change checkEven (8 * (125 * (index / 125) + index % 125 + 1)) = true at hcheck
  rw [heq] at hcheck
  rintro ⟨hfull, hnext⟩
  rcases hnext with hnext | hnext <;>
    simp [checkEven, checkFull_of_full hfull, checkFull_of_full hnext] at hcheck

private theorem eightDvd (x : ℕ) (hx : x ≠ 0) (heven : 2 ∣ x) (hfull : CubeFull x) :
    8 ∣ x :=
  hfull 2 (Nat.prime_two.mem_primeFactors heven hx)

/-- The first member of any consecutive positive cube-full pair exceeds 100,000. -/
theorem noPairWithin100000 :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ CubeFull n ∧ CubeFull (n + 1) := by
  rintro ⟨n, hn, hlim, hfull, hnext⟩
  by_cases heven : 2 ∣ n
  · exact noNeighbor n hn hlim (eightDvd n (by omega) heven hfull) ⟨hfull, Or.inr hnext⟩
  · have hevenNext : 2 ∣ n + 1 := by omega
    have h8 := eightDvd (n + 1) (by omega) hevenNext hnext
    have hdiv := Nat.mod_eq_zero_of_dvd h8
    have hlimNext : n + 1 ≤ 100000 := by omega
    exact noNeighbor (n + 1) (by omega) hlimNext h8 ⟨hnext, Or.inl (by simpa using hfull)⟩

end Erdos366Bounded
