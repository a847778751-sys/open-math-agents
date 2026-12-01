import OMAReductions.R_oeis_a037069_R2

/-!
The smallest numeral containing n eights is the n-place repdigit.
In a numeral below the (n+1)-place repdigit, peel off the units digit.
An eight reduces the problem by one position. A different digit forces
the remaining prefix to be the smallest numeral containing n eights.
-/

open OMA.S_oeis_a037069

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 10 * ones n + 1

private def eights (n : ℕ) : ℕ := 8 * ones n

private theorem pow_ten (n : ℕ) : 10 ^ n = 9 * ones n + 1 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [pow_succ, ih, ones]
    omega

private theorem eights_cutoff (n : ℕ) : eights n = 8 * (10 ^ n / 9) := by
  unfold eights
  rw [pow_ten]
  omega

private theorem eights_succ (n : ℕ) : eights (n + 1) = 10 * eights n + 8 := by
  simp only [eights, ones]
  omega

private theorem count_units {r : ℕ} (hr : r ≠ 0) :
    countDigit 8 r = countDigit 8 (r / 10) + (if r % 10 = 8 then 1 else 0) := by
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hr
  by_cases h : r % 10 = 8 <;> simp [countDigit, hd, h]

private theorem minimum_eights (r : ℕ) : eights (countDigit 8 r) ≤ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · subst r
      decide +kernel
    have small : r / 10 < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr) (by decide)
    have lower := ih (r / 10) small
    have split := Nat.mod_add_div r 10
    by_cases last : r % 10 = 8
    · rw [count_units hr, if_pos last, eights_succ]
      omega
    · rw [count_units hr, if_neg last, add_zero]
      omega

private theorem one_lower_digit (n : ℕ) :
    ∀ r : ℕ, countDigit 8 r = n → r ≤ eights (n + 1) →
      ∃ i c : ℕ, i ≤ n ∧ c < 8 ∧ r + (8 - c) * 10 ^ i = eights (n + 1) := by
  induction n with
  | zero =>
    intro r count upper
    simp [eights, ones] at upper
    have neq : r ≠ 8 := by
      rintro rfl
      exact (by decide : countDigit 8 8 ≠ 0) count
    exact ⟨0, r, le_rfl, by omega, by simp [eights, ones]; omega⟩
  | succ n ih =>
    intro r count upper
    have hr : r ≠ 0 := by
      rintro rfl
      have zero : countDigit 8 0 = 0 := by decide
      omega
    have split := Nat.mod_add_div r 10
    have quotient_le : r / 10 ≤ eights (n + 1) := by
      rw [eights_succ] at upper
      omega
    by_cases last : r % 10 = 8
    · have inner_count : countDigit 8 (r / 10) = n := by
        rw [count_units hr, if_pos last] at count
        omega
      obtain ⟨i, c, hi, hc, eq⟩ := ih (r / 10) inner_count quotient_le
      refine ⟨i + 1, c, by omega, hc, ?_⟩
      calc
        r + (8 - c) * 10 ^ (i + 1) =
            (r % 10 + 10 * (r / 10)) + (8 - c) * 10 ^ (i + 1) := by rw [split]
        _ = 10 * (r / 10 + (8 - c) * 10 ^ i) + 8 := by rw [last, pow_succ]; ring
        _ = eights (n + 1 + 1) := by rw [eq, eights_succ (n + 1)]
    · have inner_count : countDigit 8 (r / 10) = n + 1 := by
        simpa only [count_units hr, if_neg last, add_zero] using count
      have least := minimum_eights (r / 10)
      rw [inner_count] at least
      have q_eq := le_antisymm quotient_le least
      have digit_lt : r % 10 < 8 := by
        rw [eights_succ] at upper
        omega
      refine ⟨0, r % 10, Nat.zero_le _, digit_lt, ?_⟩
      rw [pow_zero, mul_one, eights_succ]
      omega

theorem OMA.solution : OMA.R_oeis_a037069_R2.H2 := by
  intro n r hr bound
  rw [← eights_cutoff] at bound ⊢
  exact one_lower_digit n r hr bound
