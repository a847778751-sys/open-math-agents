import Mathlib

/-!
# Two equal pair sums in infinitely many odd binomial half-rows

For OEIS A397501, a multiplicity bound of two would be sharp on the rows
given below. The middle two of four consecutive entries sum to the two outer ones.
OEIS A397559 records the first examples. This file gives a complete criterion
for that pattern, rules out the analogous gap-three pattern, and constructs
a family of exponentially many different repeated subset sums.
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
private def gapThreePolynomial (x w : ℤ) : ℤ :=
  w ^ 2 + (3 * x ^ 2 - 9 * x - 4) * w - 3 * x ^ 3 + 12 * x

private lemma gapThreePolynomial_ne_zero {x w : ℤ} (hx : 14 ≤ x) (hw : 0 ≤ w) :
    gapThreePolynomial x w ≠ 0 := by
  have coeff : 0 ≤ 3 * x ^ 2 - 9 * x - 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ x - 14 by omega) (show 0 ≤ 3 * x + 33 by omega), hx]
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
      gapThreePolynomial x a ≤ gapThreePolynomial x b := by
    have hd := mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ a + b + (3 * x ^ 2 - 9 * x - 4) by omega)
    unfold gapThreePolynomial
    nlinarith only [hd]
  have neg : gapThreePolynomial x (x + 2) < 0 := by
    unfold gapThreePolynomial
    nlinarith only [sq_nonneg x, hx]
  have pos : 0 < gapThreePolynomial x (x + 3) := by
    unfold gapThreePolynomial
    nlinarith only [mul_nonneg (show 0 ≤ x - 14 by omega) (show 0 ≤ x + 1 by omega)]
  by_cases h : w ≤ x + 2
  · exact ne_of_lt ((mono w (x + 2) hw h).trans_lt neg)
  · exact ne_of_gt (pos.trans_le (mono (x + 3) w (by omega) (by omega)))

/-- The binomial forward differences at indices three apart are always distinct. -/
theorem gapThreeUnequal (n k : ℕ) (hk : k + 4 ≤ n) :
    n.choose (k + 1) + n.choose (k + 3) ≠ n.choose k + n.choose (k + 4) := by
  by_cases hn : 12 ≤ n
  · intro heq
    let x : ℤ := (n : ℤ) + 2
    let v : ℤ := (n : ℤ) - 2 * (k : ℤ) - 4
    have h₁ := chooseStep n k (by omega)
    have h₂ := chooseStep n (k + 1) (by omega)
    have h₃ := chooseStep n (k + 2) (by omega)
    have h₄ := chooseStep n (k + 3) (by omega)
    have bridge : (n.choose (k + 1) : ℚ) + (n.choose (k + 3) : ℚ) -
        ((n.choose k : ℚ) + (n.choose (k + 4) : ℚ)) =
      -(n.choose k : ℚ) * (gapThreePolynomial x (v ^ 2) : ℚ) /
        (4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) * ((k : ℚ) + 4)) := by
      rw [h₄, h₃, h₂, h₁]
      unfold gapThreePolynomial
      dsimp [x, v]
      push_cast
      field_simp
      ring
    have hchoose : (n.choose k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show k ≤ n by omega)).ne'
    have hleft : (n.choose (k + 1) : ℚ) + (n.choose (k + 3) : ℚ) =
        (n.choose k : ℚ) + (n.choose (k + 4) : ℚ) := by exact_mod_cast heq
    rw [hleft, sub_self, eq_comm, div_eq_zero_iff] at bridge
    have hden : 4 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) *
        ((k : ℚ) + 4) ≠ 0 := by positivity
    rcases (mul_eq_zero.mp (bridge.resolve_right hden)) with hzero | hzero
    · exact hchoose (neg_eq_zero.mp hzero)
    · have hzero' : gapThreePolynomial x (v ^ 2) = 0 := by exact_mod_cast hzero
      exact gapThreePolynomial_ne_zero (by dsimp [x]; omega) (sq_nonneg v) hzero'
  · have hnlo : 4 ≤ n := by omega
    have hnhi : n ≤ 11 := by omega
    have hkhi : k ≤ 7 := by omega
    interval_cases n <;> interval_cases k <;> first | omega | decide

private lemma choosePrefixSuperincreasing (n i : ℕ) (hi : i < (n + 1) / 3) :
    ∑ j ∈ Finset.range i, n.choose j < n.choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < (n + 1) / 3 := by omega
    have rn : 2 * (i + 1) ≤ n - i := by omega
    have hmul := Nat.mul_le_mul_right (n.choose i) rn
    have hrec := Nat.choose_succ_right_eq n i
    have hd : 2 * n.choose i ≤ n.choose (i + 1) := by
      apply Nat.le_of_mul_le_mul_right (c := i + 1) _ (by omega)
      calc
        2 * n.choose i * (i + 1) = (2 * (i + 1)) * n.choose i := by ring
        _ ≤ (n - i) * n.choose i := hmul
        _ = n.choose (i + 1) * (i + 1) := (Nat.mul_comm _ _).trans hrec.symm
    rw [Finset.sum_range_succ]
    have h := ih hi'
    omega

private lemma sum_injective_of_superincreasing (w : ℕ → ℕ) (k : ℕ)
    (inc : ∀ i < k, ∑ j ∈ Finset.range i, w j < w i) :
    Set.InjOn (fun S : Finset ℕ => ∑ i ∈ S, w i) (Finset.range k).powerset := by
  induction k with
  | zero => simp
  | succ k ih =>
    classical
    have hk := inc k (by omega)
    have prev := ih (fun i hi => inc i (by omega))
    intro S hS T hT equal
    change (∑ i ∈ S, w i) = (∑ i ∈ T, w i) at equal
    have sBound := Finset.mem_powerset.mp hS
    have tBound := Finset.mem_powerset.mp hT
    have down (A : Finset ℕ) (hb : A ⊆ Finset.range (k + 1)) (hn : k ∉ A) :
        A ⊆ Finset.range k := by
      intro i hi
      have hi' := Finset.mem_range.mp (hb hi)
      have hne : i ≠ k := by rintro rfl; exact hn hi
      exact Finset.mem_range.mpr (by omega)
    have low (A : Finset ℕ) (hb : A ⊆ Finset.range (k + 1)) (hn : k ∉ A) :
        (∑ i ∈ A, w i) < w k :=
      (Finset.sum_le_sum_of_subset (down A hb hn)).trans_lt hk
    have high (A : Finset ℕ) (hm : k ∈ A) : w k ≤ ∑ i ∈ A, w i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    by_cases hs : k ∈ S <;> by_cases ht : k ∈ T
    · have equation (A : Finset ℕ) (hm : k ∈ A) :
          ∑ i ∈ A, w i = (∑ i ∈ A.erase k, w i) + w k :=
        (Finset.sum_erase_add _ _ hm).symm
      have he : (∑ i ∈ S.erase k, w i) = ∑ i ∈ T.erase k, w i := by
        rw [equation S hs, equation T ht] at equal
        exact Nat.add_right_cancel equal
      have erases := prev
        (Finset.mem_powerset.mpr (down _ ((Finset.erase_subset _ _).trans sBound) (Finset.notMem_erase _ _)))
        (Finset.mem_powerset.mpr (down _ ((Finset.erase_subset _ _).trans tBound) (Finset.notMem_erase _ _))) he
      rw [← Finset.insert_erase hs, ← Finset.insert_erase ht, erases]
    · exact False.elim ((not_lt_of_ge (high S hs)) (by rw [equal]; exact low T tBound ht))
    · exact False.elim ((not_lt_of_ge (high T ht)) (by rw [← equal]; exact low S sBound hs))
    · exact prev (Finset.mem_powerset.mpr (down _ sBound hs))
        (Finset.mem_powerset.mpr (down _ tBound ht)) equal

/-- Extending the two equal pairs by arbitrary subsets of a superincreasing prefix
produces exponentially many distinct repeated subset sums. -/
theorem repeatedValuesLower (t : ℕ) :
    let n := row t
    let k := left t
    let weight := fun S : Finset ℕ => ∑ i ∈ S, n.choose i
    let half := (Finset.range ((n + 1) / 2)).powerset
    2 ^ min k ((n + 1) / 3) ≤ ((half.image weight).filter (fun s =>
      2 ≤ (half.filter (fun S => weight S = s)).card)).card := by
  classical
  dsimp only
  let n := row t
  let k := left t
  let p := min k ((n + 1) / 3)
  let weight := fun S : Finset ℕ => ∑ i ∈ S, n.choose i
  let half := (Finset.range ((n + 1) / 2)).powerset
  let repeated := (half.image weight).filter (fun s =>
    2 ≤ (half.filter (fun S => weight S = s)).card)
  change 2 ^ p ≤ repeated.card
  let A : Finset ℕ := {k + 1, k + 2}
  let B : Finset ℕ := {k, k + 3}
  obtain ⟨_, hlast, hsum⟩ := equalPairSums t
  change 2 * (k + 3) < n at hlast
  have hweights : weight A = weight B := by
    unfold weight A B
    rw [Finset.sum_pair (by omega : k + 1 ≠ k + 2), Finset.sum_pair (by omega : k ≠ k + 3)]
    exact hsum
  have prefix_injection := sum_injective_of_superincreasing (n.choose ·) p (fun i hi =>
    choosePrefixSuperincreasing n i (hi.trans_le (min_le_right _ _)))
  calc
    2 ^ p = (Finset.range p).powerset.card := by simp
    _ ≤ repeated.card := by
      apply Finset.card_le_card_of_injOn (fun S => weight S + weight A)
      · intro S hs
        have hs' := Finset.mem_powerset.mp hs
        have key (i : ℕ) (hi : i ∈ S) : i < k :=
          (Finset.mem_range.mp (hs' hi)).trans_le (min_le_left _ _)
        have low (i : ℕ) (hi : i ≤ k + 3) : i ∈ Finset.range ((n + 1) / 2) :=
          Finset.mem_range.mpr (by omega)
        have aBounds : A ⊆ Finset.range ((n + 1) / 2) := by
          intro i hi
          have h : i = k + 1 ∨ i = k + 2 := by simpa [A] using hi
          exact low i (by omega)
        have bBounds : B ⊆ Finset.range ((n + 1) / 2) := by
          intro i hi
          have h : i = k ∨ i = k + 3 := by simpa [B] using hi
          exact low i (by omega)
        have aDisj : Disjoint S A := by
          refine Finset.disjoint_left.mpr (fun i hi h => ?_)
          have ih := key i hi
          have h' : i = k + 1 ∨ i = k + 2 := by simpa [A] using h
          omega
        have bDisj : Disjoint S B := by
          refine Finset.disjoint_left.mpr (fun i hi h => ?_)
          have ih := key i hi
          have h' : i = k ∨ i = k + 3 := by simpa [B] using h
          omega
        have sBounds : S ⊆ Finset.range ((n + 1) / 2) := fun i hi => low i (by have := key i hi; omega)
        have eqA : weight (S ∪ A) = weight S + weight A := Finset.sum_union aDisj
        have eqB : weight (S ∪ B) = weight S + weight A := by
          rw [hweights]
          exact Finset.sum_union bDisj
        have memA : S ∪ A ∈ half.filter (fun T => weight T = weight S + weight A) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset sBounds aBounds), eqA⟩
        have memB : S ∪ B ∈ half.filter (fun T => weight T = weight S + weight A) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset sBounds bBounds), eqB⟩
        have hne : S ∪ A ≠ S ∪ B := by
          intro eq
          have hmem : k ∈ S ∪ B := Finset.mem_union_right _ (by simp [B])
          rw [← eq] at hmem
          rcases Finset.mem_union.mp hmem with hm | hm
          · exact (Nat.lt_irrefl k) (key k hm)
          · simp [A] at hm
        exact Finset.mem_filter.mpr ⟨by
          change weight S + weight A ∈ half.image weight
          rw [← eqA]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp memA).1,
          (Finset.one_lt_card_iff.mpr ⟨_, _, memA, memB, hne⟩)⟩
      · intro S hs T ht he
        exact prefix_injection hs ht (Nat.add_right_cancel he)

end BinomialHalfRow
