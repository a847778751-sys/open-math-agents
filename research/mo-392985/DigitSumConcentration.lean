import Mathlib

/-!
# Concentration of base-`q` digit sums

The sum of centered digits over all words of a fixed length has a simple
second-moment bound. Distinct digit positions have zero covariance, since
reversing the digits pairs each centered value with its negative. This is
the finite counting estimate used for atypical prime gaps in MathOverflow
392985. The application to primes additionally needs a prime-pair sieve.
-/

namespace DigitSumConcentration

open Finset

private abbrev Word (q l : ℕ) := Fin l → Fin q

private def center {q : ℕ} (d : Fin q) : ℤ := 2 * (d.val : ℤ) - (q : ℤ) + 1

private def deviation {q l : ℕ} (w : Word q l) : ℤ := ∑ i, center (w i)

private lemma sum_center (q : ℕ) : ∑ d : Fin q, center d = 0 := by
  have h := Fintype.sum_equiv (Fin.revPerm : Fin q ≃ Fin q) center (fun d => -center d) (by
    intro d
    change center d = -center d.rev
    unfold center
    rw [Fin.val_rev, Nat.cast_sub (by omega : d.val + 1 ≤ q), Nat.cast_add]
    push_cast
    ring)
  rw [sum_neg_distrib] at h
  omega

private lemma center_sq_le {q : ℕ} (d : Fin q) : center d ^ 2 ≤ (q : ℤ) ^ 2 := by
  have low : -(q : ℤ) ≤ center d := by unfold center; omega
  have high : center d ≤ (q : ℤ) := by unfold center; omega
  have h := mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ (q : ℤ) + center d by omega)
  nlinarith only [h]

private lemma sum_center_sq (q : ℕ) : ∑ d : Fin q, center d ^ 2 ≤ (q : ℤ) ^ 3 := by
  calc
    _ ≤ ∑ _ : Fin q, (q : ℤ) ^ 2 := sum_le_sum (fun d _ => center_sq_le d)
    _ = _ := by simp [pow_succ, mul_comm]

private def energy (q l : ℕ) : ℤ := ∑ w : Word q l, deviation w ^ 2

private lemma energy_succ (q l : ℕ) :
    energy q (l + 1) = (q : ℤ) * energy q l + (q : ℤ) ^ l * (∑ d : Fin q, center d ^ 2) := by
  classical
  let e : Word q l × Fin q ≃ Word q (l + 1) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Fin q))
  have he := Fintype.sum_equiv e
    (fun p : Word q l × Fin q => (deviation p.1 + center p.2) ^ 2)
    (fun w : Word q (l + 1) => deviation w ^ 2) (by
      intro p
      dsimp [e, deviation]
      rw [Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [add_comm]
      rfl)
  unfold energy
  rw [← he, Fintype.sum_prod_type]
  have inner (w : Word q l) :
      ∑ d : Fin q, (deviation w + center d) ^ 2 =
        (q : ℤ) * deviation w ^ 2 + ∑ d : Fin q, center d ^ 2 := by
    calc
      _ = ∑ d : Fin q, (deviation w ^ 2 + 2 * deviation w * center d + center d ^ 2) := by
        apply sum_congr rfl
        intro d _
        ring
      _ = _ := by simp [sum_add_distrib, ← mul_sum, sum_center]
  simp_rw [inner, sum_add_distrib, ← mul_sum]
  simp

private theorem energy_le (q l : ℕ) : energy q l ≤ (l : ℤ) * (q : ℤ) ^ (l + 2) := by
  induction l with
  | zero => simp [energy, deviation]
  | succ l ih =>
    rw [energy_succ]
    calc
      _ ≤ (q : ℤ) * ((l : ℤ) * (q : ℤ) ^ (l + 2)) + (q : ℤ) ^ l * (q : ℤ) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_left (sum_center_sq q) (by positivity))
      _ = _ := by
        push_cast
        rw [show l + 1 + 2 = l + 3 by omega, pow_add (q : ℤ) l 3, pow_add (q : ℤ) l 2]
        ring

/-- The number of length-`l` base-`q` words whose doubled digit sum differs
from `l * (q - 1)` by at least `D`, multiplied by `D²`, is at most `l * q^(l+2)`. -/
theorem word_tail_bound (q l D : ℕ) :
    ((univ.filter (fun w : Word q l =>
      (D : ℤ) ≤ |2 * ∑ i, ((w i).val : ℤ) - (l : ℤ) * ((q : ℤ) - 1)|)).card : ℤ) *
      (D : ℤ) ^ 2 ≤ (l : ℤ) * (q : ℤ) ^ (l + 2) := by
  classical
  have hdev (w : Word q l) :
      deviation w = 2 * ∑ i, ((w i).val : ℤ) - (l : ℤ) * ((q : ℤ) - 1) := by
    unfold deviation center
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
    ring
  simp_rw [← hdev]
  let bad := univ.filter (fun w : Word q l => (D : ℤ) ≤ |deviation w|)
  have hc : (bad.card : ℤ) * (D : ℤ) ^ 2 = ∑ _ ∈ bad, (D : ℤ) ^ 2 := by simp
  rw [hc]
  calc
    _ ≤ ∑ w ∈ bad, deviation w ^ 2 := by
      apply sum_le_sum
      intro w hw
      have ht := (mem_filter.mp hw).2
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℤ)) ht 2
      simpa [sq_abs] using h
    _ ≤ energy q l := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy_le q l

private def wordOfNat {q l : ℕ} (hq : 1 < q) (n : Fin (q ^ l)) : Word q l := fun i => by
  let digits := Nat.digitsAppend q l n.val
  have hi : i.val < digits.length := by
    simp [digits, Nat.length_digitsAppend hq l n.isLt]
  exact ⟨digits[i.val], Nat.lt_of_mem_digitsAppend hq l _ (List.getElem_mem hi)⟩

private lemma list_wordOfNat {q l : ℕ} (hq : 1 < q) (n : Fin (q ^ l)) :
    List.ofFn (fun i => ((wordOfNat hq n i).val)) = Nat.digitsAppend q l n.val := by
  apply List.ext_getElem
  · simp [Nat.length_digitsAppend hq l n.isLt]
  · intro i hi hj
    simp [wordOfNat]

private lemma sum_wordOfNat {q l : ℕ} (hq : 1 < q) (n : Fin (q ^ l)) :
    ∑ i, ((wordOfNat hq n i).val : ℤ) = ((q.digits n.val).sum : ℤ) := by
  exact_mod_cast (calc
    ∑ i, (wordOfNat hq n i).val = (List.ofFn (fun i => (wordOfNat hq n i).val)).sum := by
      rw [List.sum_ofFn]
    _ = (q.digits n.val).sum := by
      rw [list_wordOfNat]
      simp [Nat.digitsAppend])

private lemma wordOfNat_injective {q l : ℕ} (hq : 1 < q) :
    Function.Injective (wordOfNat (l := l) hq) := by
  intro n m hm
  have hl := congrArg (fun w : Word q l => List.ofFn (fun i => (w i).val)) hm
  rw [list_wordOfNat, list_wordOfNat] at hl
  exact Fin.ext ((Nat.bijOn_digitsAppend hq l).injOn n.isLt m.isLt hl)

/-- The sum of squared deviations of the doubled digit sum over `d < q^l`. -/
theorem nat_moment_bound (q l : ℕ) (hq : 1 < q) :
    ∑ d : Fin (q ^ l), (2 * ((q.digits d.val).sum : ℤ) - (l : ℤ) * ((q : ℤ) - 1)) ^ 2 ≤
      (l : ℤ) * (q : ℤ) ^ (l + 2) := by
  classical
  have hdev (d : Fin (q ^ l)) :
      deviation (wordOfNat hq d) = 2 * ((q.digits d.val).sum : ℤ) - (l : ℤ) * ((q : ℤ) - 1) := by
    unfold deviation center
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_wordOfNat]
    simp
    ring
  simp_rw [← hdev]
  calc
    _ = ∑ w ∈ univ.image (wordOfNat hq : Fin (q ^ l) → Word q l), deviation w ^ 2 :=
      (sum_image (wordOfNat_injective hq).injOn).symm
    _ ≤ energy q l := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy_le q l

/-- The same second-moment bound for numbers `d < q^l` using `Nat.digits`,
where padded leading zeroes leave the digit sum unchanged. -/
theorem nat_tail_bound (q l D : ℕ) (hq : 1 < q) :
    ((univ.filter (fun d : Fin (q ^ l) =>
      (D : ℤ) ≤ |2 * ((q.digits d.val).sum : ℤ) - (l : ℤ) * ((q : ℤ) - 1)|)).card : ℤ) *
      (D : ℤ) ^ 2 ≤ (l : ℤ) * (q : ℤ) ^ (l + 2) := by
  classical
  let badNums := univ.filter (fun d : Fin (q ^ l) =>
    (D : ℤ) ≤ |2 * ((q.digits d.val).sum : ℤ) - (l : ℤ) * ((q : ℤ) - 1)|)
  let badWords := univ.filter (fun w : Word q l =>
    (D : ℤ) ≤ |2 * ∑ i, ((w i).val : ℤ) - (l : ℤ) * ((q : ℤ) - 1)|)
  have hw : badNums.card ≤ badWords.card := by
    apply Finset.card_le_card_of_injOn (wordOfNat hq)
    · intro n hn
      have ht := (Finset.mem_filter.mp hn).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [sum_wordOfNat] using ht⟩
    · exact (wordOfNat_injective hq).injOn
  have hc : (badNums.card : ℤ) ≤ (badWords.card : ℤ) := by exact_mod_cast hw
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg (D : ℤ))).trans (word_tail_bound q l D)

end DigitSumConcentration
