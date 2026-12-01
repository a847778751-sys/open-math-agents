import Mathlib

/-!
# Two equal pair sums in infinitely many odd binomial half-rows

For OEIS A397501, a multiplicity bound of two would be sharp on the rows
given below. In each of these
rows, the middle two of four consecutive entries sum to the two outer ones.
The identity follows by applying the binomial coefficient ratio three times.
-/

namespace BinomialHalfRow

/-- Odd row number, equivalently `4 * (t + 2)^2 - 3`. -/
def row (t : ℕ) : ℕ := 4 * t ^ 2 + 16 * t + 13

/-- Index of the first of the four entries. -/
def left (t : ℕ) : ℕ := 2 * t ^ 2 + 7 * t + 3

private lemma chooseStep (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) / ((k : ℚ) + 1) := by
  apply (eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0)).2
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  simpa [Nat.cast_sub hk] using h

/-- The middle two entries equal the two outer entries precisely when the square
of their distance parameter is `n + 3`. -/
theorem adjacentEqualIff (n k : ℕ) (hk : k + 3 ≤ n) :
    n.choose (k + 1) + n.choose (k + 2) = n.choose k + n.choose (k + 3) ↔
      ((n : ℚ) - 2 * k - 3) ^ 2 = (n : ℚ) + 3 := by
  have h₁ := chooseStep n k (by omega)
  have h₂ := chooseStep n (k + 1) (by omega)
  have h₃ := chooseStep n (k + 2) (by omega)
  have bridge : (n.choose (k + 1) : ℚ) + (n.choose (k + 2) : ℚ) -
      ((n.choose k : ℚ) + (n.choose (k + 3) : ℚ)) =
        (n.choose k : ℚ) * ((n : ℚ) + 1) *
          ((n : ℚ) + 3 - ((n : ℚ) - 2 * k - 3) ^ 2) /
            (((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3)) := by
    rw [show (n.choose (k + 3) : ℚ) = _ from h₃,
      show (n.choose (k + 2) : ℚ) = _ from h₂, h₁]
    push_cast
    field_simp
    ring
  have hden : ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) ≠ 0 := by positivity
  have hchoose : (0 : ℚ) < n.choose k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hscale : (n.choose k : ℚ) * ((n : ℚ) + 1) ≠ 0 := by positivity
  constructor
  · intro heq
    have hr : (n.choose (k + 1) : ℚ) + (n.choose (k + 2) : ℚ) =
        (n.choose k : ℚ) + (n.choose (k + 3) : ℚ) := by exact_mod_cast heq
    have hzero := sub_eq_zero.mpr hr
    rw [bridge, div_eq_zero_iff, mul_eq_zero] at hzero
    exact (sub_eq_zero.mp ((hzero.resolve_right hden).resolve_left hscale)).symm
  · intro hr
    have hz : (n.choose (k + 1) : ℚ) + (n.choose (k + 2) : ℚ) -
        ((n.choose k : ℚ) + (n.choose (k + 3) : ℚ)) = 0 := by
      rw [bridge, hr, sub_self, mul_zero, zero_div]
    exact_mod_cast sub_eq_zero.mp hz

/-- The equal sums occur wholly in the lower half; the four indices are distinct. -/
theorem equalPairSums (t : ℕ) :
    Odd (row t) ∧ 2 * (left t + 3) < row t ∧
      (row t).choose (left t + 1) + (row t).choose (left t + 2) =
        (row t).choose (left t) + (row t).choose (left t + 3) := by
  refine ⟨?_, ?_, (adjacentEqualIff (row t) (left t) (by unfold row left; omega)).2 ?_⟩
  · refine ⟨2 * t ^ 2 + 8 * t + 6, ?_⟩
    unfold row
    ring
  · unfold left row
    omega
  · unfold left row
    push_cast
    ring
/-- For every cutoff row there is a larger odd row whose half has two distinct
subsets of the same sum. -/
theorem arbitrarilyLargeMultiplicityTwo (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ Odd n ∧ ∃ s : ℕ,
      2 ≤ (((Finset.range ((n + 1) / 2)).powerset).filter
        (fun S => ∑ i ∈ S, n.choose i = s)).card := by
  let n := row bound
  let k := left bound
  obtain ⟨hodd, hlast, hsum⟩ := equalPairSums bound
  change 2 * (k + 3) < n at hlast
  let A : Finset ℕ := {k + 1, k + 2}
  let B : Finset ℕ := {k, k + 3}
  let s := n.choose (k + 1) + n.choose (k + 2)
  let family := ((Finset.range ((n + 1) / 2)).powerset).filter
    (fun S => ∑ i ∈ S, n.choose i = s)
  refine ⟨n, by dsimp [n, row]; omega, hodd, s, ?_⟩
  have bounds (i : ℕ) (hi : i ≤ k + 3) : i ∈ Finset.range ((n + 1) / 2) :=
    Finset.mem_range.mpr (by omega)
  have hA : A ∈ family := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      have hi' : i = k + 1 ∨ i = k + 2 := by simpa [A] using hi
      exact bounds i (by omega)
    · exact Finset.sum_pair (by omega : k + 1 ≠ k + 2)
  have hB : B ∈ family := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      have hi' : i = k ∨ i = k + 3 := by simpa [B] using hi
      exact bounds i (by omega)
    · rw [show B = {k, k + 3} by rfl, Finset.sum_pair (by omega : k ≠ k + 3)]
      exact hsum.symm
  have distinct : A ≠ B := by
    intro eq
    have has : k ∈ B := by simp [B]
    rw [← eq] at has
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at has
    omega
  have sub : ({A, B} : Finset (Finset ℕ)) ⊆ family := by
    intro X mem
    rcases Finset.mem_insert.mp mem with rfl | mem
    · exact hA
    · rw [Finset.mem_singleton] at mem
      simpa [mem] using hB
  calc
    2 = ({A, B} : Finset (Finset ℕ)).card := (Finset.card_pair distinct).symm
    _ ≤ family.card := Finset.card_le_card sub
end BinomialHalfRow
