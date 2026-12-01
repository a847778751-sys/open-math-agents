import OMAStatements.S_oeis_a391118

open OMA.S_oeis_a391118

namespace OMA.A391118

/-- Raising the integer base by one avoids the forced unit gap at small inputs. -/
def CorrectedCore : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ b ∈ B n, (∃ b'' ∈ B n, b < b'') →
    ∃ b' ∈ B n, b < b' ∧ b' - b ≤ (Nat.log 3 n + 1) ^ C

private def base (n : ℕ) : ℕ := Nat.log 3 n + 1

private lemma one_lt_log_three : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three

private lemma base_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ (base n : ℝ) ∧ (base n : ℝ) ≤ Real.log n + 1 ∧
      Real.log n ≤ (base n : ℝ) ^ 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlognat : 1 ≤ Nat.log 3 n :=
    Nat.le_log_of_pow_le (by decide) (by simpa only [pow_one] using hn)
  have hbase : 2 ≤ (base n : ℝ) := by
    have h : 2 ≤ base n := by dsimp [base]; omega
    exact_mod_cast h
  have hlo : (3 : ℝ) ^ Nat.log 3 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 3 (show n ≠ 0 by omega)
  have hloglo := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ Nat.log 3 n) hlo
  rw [Real.log_pow] at hloglo
  have hlognat' : (Nat.log 3 n : ℝ) ≤ Real.log n := by
    calc
      (Nat.log 3 n : ℝ) ≤ (Nat.log 3 n : ℝ) * Real.log 3 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left one_lt_log_three.le (Nat.cast_nonneg _))
      _ ≤ _ := hloglo
  have hhi : (n : ℝ) < (3 : ℝ) ^ base n := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 3) (by decide) n
  have hloghi := Real.log_lt_log (by linarith : (0 : ℝ) < n) hhi
  rw [Real.log_pow] at hloghi
  have hlog3 : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3))
  refine ⟨hbase, ?_, ?_⟩
  · simpa only [base, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hlognat' 1
  · calc
      Real.log n ≤ (base n : ℝ) * Real.log 3 := hloghi.le
      _ ≤ (base n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
      _ ≤ (base n : ℝ) ^ 2 := by nlinarith

/-- The corrected integer formulation is equivalent to the original natural-log conjecture. -/
theorem corrected_iff_original :
    CorrectedCore ↔ (type_of% @OMA.S_oeis_a391118.main) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 : ℝ) one_lt_log_three
    refine ⟨(((K + 1) * C : ℕ) : ℝ), ?_⟩
    intro n hn b hb hmore
    obtain ⟨b', hb', hgt, hgap⟩ := hC n hn b hb hmore
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog3n := Real.log_le_log (by norm_num) hnR
    have hlog1 : 1 ≤ Real.log n := one_lt_log_three.le.trans hlog3n
    have hbase : (base n : ℝ) ≤ Real.log n ^ (K + 1) := by
      calc
        (base n : ℝ) ≤ Real.log n + 1 := (base_bounds hn).2.1
        _ ≤ 2 * Real.log n := by linarith
        _ ≤ Real.log n ^ K * Real.log n :=
          mul_le_mul_of_nonneg_right
            (hK.le.trans (pow_le_pow_left₀ (by linarith [one_lt_log_three]) hlog3n K))
            (by linarith)
        _ = _ := (pow_succ _ _).symm
    refine ⟨b', hb', hgt, ?_⟩
    rw [Real.rpow_natCast, pow_mul]
    calc
      ((b' - b : ℕ) : ℝ) ≤ (base n : ℝ) ^ C := by exact_mod_cast hgap
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase C
  · rintro ⟨C, hC⟩
    let E := max C 0
    let K := ⌈2 * E⌉₊
    refine ⟨K, ?_⟩
    intro n hn b hb hmore
    obtain ⟨b', hb', hgt, hgap⟩ := hC n hn b hb hmore
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 ≤ Real.log n := one_lt_log_three.le.trans (Real.log_le_log (by norm_num) hnR)
    have hb2 := (base_bounds hn).1
    have hE : 0 ≤ E := le_max_right _ _
    have hK : 2 * E ≤ (K : ℝ) := Nat.le_ceil _
    refine ⟨b', hb', hgt, ?_⟩
    have hr : ((b' - b : ℕ) : ℝ) ≤ ((base n ^ K : ℕ) : ℝ) := calc
      _ ≤ Real.log n ^ C := hgap
      _ ≤ Real.log n ^ E := Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
      _ ≤ ((base n : ℝ) ^ 2) ^ E :=
        Real.rpow_le_rpow (by linarith) (base_bounds hn).2.2 hE
      _ = (base n : ℝ) ^ (2 * E) := by
        rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_ofNat]
      _ ≤ (base n : ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hK
      _ = ((base n ^ K : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
    exact_mod_cast hr

end OMA.A391118
