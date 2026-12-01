import OMAReductions.R_oeis_a380483_R1

/-!
The value 30 is missing from the count of positive integers up to 6p
whose prime factors divide 6p. The 31 fixed 3-smooth witnesses handle
every prime p at least 64. The smaller primes form a finite check.
-/

open Finset OMA.S_oeis_a380483

private def smoothWitnesses : Finset ℕ :=
  {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54,
    64, 72, 81, 96, 108, 128, 144, 162, 192, 216, 243, 256, 288, 324, 384}

private theorem smoothWitnesses_card : smoothWitnesses.card = 31 := by decide +kernel

private theorem smoothWitnesses_valid :
    smoothWitnesses ⊆ (Icc 1 384).filter (fun j => j.primeFactors ⊆ ({2, 3} : Finset ℕ)) := by
  decide +kernel

private theorem large_count (p : ℕ) (hp : 64 ≤ p) : 31 ≤ A010846 (6 * p) := by
  have factors : ({2, 3} : Finset ℕ) ⊆ (6 * p).primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide : 2 ∣ 6) p, by omega⟩
    · exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by decide : 3 ∣ 6) p, by omega⟩
  rw [← smoothWitnesses_card, A010846]
  apply card_le_card
  intro j hj
  obtain ⟨jBound, jFactors⟩ := mem_filter.mp (smoothWitnesses_valid hj)
  obtain ⟨jPos, jSmall⟩ := mem_Icc.mp jBound
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨jPos, by omega⟩, jFactors.trans factors⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem small_count :
    ∀ p : Fin 64, p.val.Prime → A010846 (6 * p.val) ≠ 30 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a380483_R1.H1 := by
  change a 30 = -1
  unfold a
  rw [dif_neg]
  rintro ⟨k, _, value⟩
  have hp : (prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  by_cases large : 64 ≤ prime k
  · have count := large_count (prime k) large
    omega
  · exact small_count ⟨prime k, Nat.lt_of_not_ge large⟩ hp value
