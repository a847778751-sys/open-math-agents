import OMAStatements.S_oeis_a181901

/-!
# The four exceptional values of OEIS A181901

The alternating sums through index nine have values
`0, 2, 1, 4, 3, 8, 5, 12, 7, 16`, including the index-zero entry.
For n = 1, 2, 4, and 9, finite modular checks prove that 1, 4, 9, and 25
respectively separate the required squares, and that every smaller positive
modulus fails. These are the exceptional cases listed in OEIS A181901.
-/

namespace A181901Exceptions

open OMA.S_oeis_a181901

private def primes (i : ℕ) : ℕ := [0, 2, 3, 5, 7, 11, 13, 17, 19, 23].getD i 0
private def sums (i : ℕ) : ℤ := [0, 2, 1, 4, 3, 8, 5, 12, 7, 16].getD i 0
private def squares (i : ℕ) : ℤ := 2 * sums i ^ 2

private lemma nthPrime {i q : ℕ} (hq : q.Prime) (hi : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hi]
  exact Nat.nth_count hq

private lemma primeTable (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ 9) : p i = primes i := by
  interval_cases i <;> unfold p <;> apply nthPrime <;> decide

private lemma sumSuccessor (k : ℕ) : s (k + 1) = (p (k + 1) : ℤ) - s k := by
  have hterms : ∀ j ∈ Finset.Icc 1 k,
      (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ) = -((-1 : ℤ) ^ (k - j) * (p j : ℤ)) := by
    intro j hj
    have hjk := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  unfold s
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k + 1)]
  rw [Finset.sum_insert (by simp), Finset.sum_congr rfl hterms, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg]

private lemma sumTable (k : ℕ) (hk : k ≤ 9) : s k = sums k := by
  induction k with
  | zero => simp [s, sums]
  | succ k ih =>
    rw [sumSuccessor, primeTable _ (by omega) hk, ih (by omega)]
    have hprev : k ≤ 8 := by omega
    interval_cases k <;> decide

private lemma least (n M : ℕ) (hn : n ≤ 9) (hM : 0 < M)
    (valid : ∀ i k : Fin (n + 1), 1 ≤ i.val → i.val < k.val →
      ¬ (squares i.val ≡ squares k.val [ZMOD (M : ℤ)]))
    (minimal : ∀ m : Fin M, 0 < m.val → ∃ i k : Fin (n + 1),
      1 ≤ i.val ∧ i.val < k.val ∧ (squares i.val ≡ squares k.val [ZMOD (m.val : ℤ)])) :
    a n = M := by
  have hMset : M ∈ {m : ℕ | 0 < m ∧ Separates n m} := by
    refine ⟨hM, ?_⟩
    intro i k hi hlt hk hc
    have iB : i < n + 1 := by omega
    have kB : k < n + 1 := by omega
    exact valid ⟨i, iB⟩ ⟨k, kB⟩ hi hlt (by
      simpa [squares, ← sumTable i (by omega), ← sumTable k (by omega)] using hc)
  unfold a
  refine le_antisymm (Nat.sInf_le hMset) (le_csInf ⟨M, hMset⟩ ?_)
  intro m hm
  by_contra! hlt
  obtain ⟨i, k, hi, hik, hc⟩ := minimal ⟨m, hlt⟩ hm.1
  have hk : k.val ≤ n := by omega
  have hi9 : i.val ≤ 9 := by omega
  have hk9 : k.val ≤ 9 := by omega
  apply hm.2 i.val k.val hi hik hk
  simpa [squares, ← sumTable _ hi9, ← sumTable _ hk9] using hc

/-- All four exceptional moduli are exactly as listed in OEIS A181901. -/
theorem exceptionalValues : a 1 = 1 ∧ a 2 = 4 ∧ a 4 = 9 ∧ a 9 = 25 := by
  exact ⟨least 1 1 (by decide) (by decide) (by decide) (by decide),
    least 2 4 (by decide) (by decide) (by decide) (by decide),
    least 4 9 (by decide) (by decide) (by decide) (by decide),
    least 9 25 (by decide) (by decide) (by decide) (by decide)⟩

end A181901Exceptions
