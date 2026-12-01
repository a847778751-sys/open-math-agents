import OMAReductions.R_oeis_a181901_R1

-- Upper bound due to Zhi-Wei Sun, recorded in OEIS A181901.
-- Credit: @a847778751-sys

/-!
# An upper bound for the separating modulus

Zhi-Wei Sun's upper bound for A181901 follows by separating the alternating prime
sums into the even and odd index classes. The sums increase within each class,
and two sums in opposite classes add to at most the later prime.
-/

open OMA.S_oeis_a181901

private theorem p_one : p 1 = 2 := by
  simp [p, Nat.nth_prime_zero_eq_two]

private theorem p_prime (j : ℕ) : (p j).Prime := Nat.prime_nth_prime _

private theorem p_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : p i < p j := by
  unfold p
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem p_odd {j : ℕ} (hj : 2 ≤ j) : (p j : ℤ) % 2 = 1 := by
  have hlt := p_lt (show 1 ≤ 1 by decide) (show 1 < j by omega)
  rw [p_one] at hlt
  rcases (p_prime j).eq_two_or_odd with heq | hodd
  · omega
  · exact_mod_cast hodd

private theorem s_one : s 1 = 2 := by simp [s, p_one]

private theorem s_succ (k : ℕ) : s (k + 1) = (p (k + 1) : ℤ) - s k := by
  have hterms : ∀ j ∈ Finset.Icc 1 k,
      (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ) = -((-1 : ℤ) ^ (k - j) * (p j : ℤ)) := by
    intro j hj
    have hjk := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  unfold s
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 1 ≤ k + 1 by omega)]
  rw [Finset.sum_insert (by simp), Finset.sum_congr rfl hterms, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg]

private theorem s_bounds (k : ℕ) (hk : 1 ≤ k) : 0 < s k ∧ s k ≤ (p k : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      norm_num [s_one, p_one]
    · obtain ⟨hpos, hle⟩ := ih (by omega)
      have hp : (p k : ℤ) < (p (k + 1) : ℤ) := by
        exact_mod_cast p_lt (show 1 ≤ k by omega) (Nat.lt_succ_self k)
      rw [s_succ]
      omega

private theorem s_parity (k : ℕ) (hk : 1 ≤ k) : s k % 2 = 1 - (k : ℤ) % 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      norm_num [s_one]
    · have hs := ih (by omega)
      have hp := p_odd (show 2 ≤ k + 1 by omega)
      rw [s_succ]
      omega

private theorem s_two_step (i : ℕ) : s i < s (i + 2) := by
  have hp : (p (i + 1) : ℤ) < (p ((i + 1) + 1) : ℤ) := by
    exact_mod_cast p_lt (show 1 ≤ i + 1 by omega) (Nat.lt_succ_self (i + 1))
  rw [show i + 2 = (i + 1) + 1 by omega, s_succ, s_succ]
  omega

private theorem s_same_parity_le {i j : ℕ} (hle : i ≤ j) (hpar : i % 2 = j % 2) : s i ≤ s j := by
  have hj : j = i + 2 * ((j - i) / 2) := by omega
  have hsteps : ∀ q : ℕ, s i ≤ s (i + 2 * q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      exact ih.trans (le_of_lt (by simpa [Nat.mul_succ, Nat.add_assoc] using s_two_step (i + 2 * q)))
  conv_rhs => rw [hj]
  exact hsteps _

private theorem not_dvd_in_gap {P x : ℤ} (hx : 0 < x) (hxP : x < P) : ¬ P ∣ x :=
  fun h => (not_le_of_gt hxP) (Int.le_of_dvd hx h)

private theorem separates_next (n : ℕ) (hn : 1 ≤ n) : Separates n (p (n + 1)) := by
  intro i k hi hik hkn hcong
  let P : ℤ := p (n + 1)
  have hP : 2 < P := by
    dsimp [P]
    exact_mod_cast (p_one ▸ p_lt (show 1 ≤ 1 by decide) (show 1 < n + 1 by omega))
  have hPodd : P % 2 = 1 := p_odd (show 2 ≤ n + 1 by omega)
  have hprime : Prime P := Nat.prime_iff_prime_int.mp (p_prime (n + 1))
  have hk : 1 ≤ k := by omega
  have hpk : (p k : ℤ) < P := by
    dsimp [P]
    exact_mod_cast p_lt hk (show k < n + 1 by omega)
  have hpi : (p i : ℤ) < (p k : ℤ) := by exact_mod_cast p_lt hi hik
  obtain ⟨hsi, his⟩ := s_bounds i hi
  obtain ⟨hsk, hks⟩ := s_bounds k hk
  have hpari := s_parity i hi
  have hpark := s_parity k hk
  have hdifferent : s i ≠ s k := by
    by_cases hpar : i % 2 = k % 2
    · have hle : s (i + 2) ≤ s k := s_same_parity_le (by omega) (by omega)
      exact ne_of_lt ((s_two_step i).trans_le hle)
    · omega
  have hprod : P ∣ 2 * ((s k - s i) * (s k + s i)) := by
    have h := Int.ModEq.dvd hcong
    change P ∣ 2 * s k ^ 2 - 2 * s i ^ 2 at h
    convert h using 1
    ring
  have hnot2 : ¬ P ∣ 2 := not_dvd_in_gap (by decide) hP
  rcases hprime.dvd_mul.mp ((hprime.dvd_mul.mp hprod).resolve_left hnot2) with hdiff | hsum
  · rcases lt_or_gt_of_ne hdifferent with hl | hl
    · exact not_dvd_in_gap (by omega) (by omega) hdiff
    · have hrev : P ∣ s i - s k := by simpa only [neg_sub] using Int.dvd_neg.mpr hdiff
      exact not_dvd_in_gap (by omega) (by omega) hrev
  · by_cases hpar : i % 2 = k % 2
    · obtain ⟨j, hj⟩ := hsum
      have hjpos : 0 < j := by
        by_contra! hnpos
        have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ P by omega) hnpos
        omega
      have hjlt : j < 2 := by
        by_contra! hge
        have hbig := mul_le_mul_of_nonneg_left hge (show 0 ≤ P by omega)
        omega
      have hj1 : j = 1 := by omega
      simp only [hj1, mul_one] at hj
      omega
    · have hle : s i ≤ s (k - 1) := s_same_parity_le (by omega) (by omega)
      have hrec : s k = (p k : ℤ) - s (k - 1) := by
        conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk]
        rw [s_succ, Nat.sub_add_cancel hk]
      exact not_dvd_in_gap (by omega) (by omega) hsum

theorem OMA.solution : OMA.R_oeis_a181901_R1.H1 := by
  intro n hn
  exact Nat.sInf_le ⟨(p_prime _).pos, separates_next n hn⟩
