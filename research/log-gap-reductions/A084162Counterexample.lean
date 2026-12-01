import OMAReductions.R_oeis_a084162_R1

open OMA.S_oeis_a084162

namespace OMA.A084162

private lemma q_zero : q 0 = 2 := by
  rw [q, Nat.nth_zero]
  apply IsLeast.csInf_eq
  exact ⟨by decide, fun _ hp => hp.1.two_le⟩

private lemma q_one : q 1 = 5 := by
  rw [q, Nat.nth_eq_sInf]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    change q 0 < 5
    rw [q_zero]
    decide
  · intro t ht
    have hprime : t.Prime ∧ (t = 2 ∨ t % 4 = 1) := ht.1
    have hgt : q 0 < t := ht.2 0 (by decide)
    rw [q_zero] at hgt
    by_contra! hlt
    have ht' : t = 3 ∨ t = 4 := by omega
    rcases ht' with rfl | rfl <;> norm_num at hprime

private lemma idx_zero : idx 0 = 0 :=
  Nat.nth_zero_of_zero (by intro j hj; omega)

theorem first_record : a 0 = 3 ∧ endPrime 0 = 5 := by
  simp [a, endPrime, idx_zero, g, q_zero, q_one]

/-- The first recorded gap already exceeds the integer-log bound. -/
theorem integer_core_false : ¬ OMA.R_oeis_a084162_R1.H2 := by
  intro h
  have hzero := h.1 0
  rw [first_record.1, first_record.2] at hzero
  exact (by decide : ¬ (3 < 2 * Nat.log 3 5 ^ 2)) hzero

end OMA.A084162
