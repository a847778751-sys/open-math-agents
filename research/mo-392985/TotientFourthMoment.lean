import Mathlib

/-!
# A fourth-moment bound for the reciprocal totient ratio

The bound follows by expanding Euler's product into sums over subsets of the
prime factors. The count of multiples of each squarefree product gives the
corresponding factor in the averaged Euler product. This is an explicit
version of the estimate used in the proof for MathOverflow 392985.
-/

namespace TotientFourthMoment

open Finset

private noncomputable def increment (p : ℕ) : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1

private lemma increment_bounds {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ increment p ∧ increment p ≤ 30 / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let z : ℝ := 1 / ((p : ℝ) - 1)
  have den : 0 < (p : ℝ) - 1 := by linarith
  have pos : 0 ≤ z := div_nonneg zero_le_one den.le
  have zle : z ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have frac : (p : ℝ) / ((p : ℝ) - 1) = 1 + z := by
    dsimp [z]
    field_simp
    ring
  have zbd : z ≤ 2 / (p : ℝ) := by
    dsimp [z]
    apply (div_le_div_iff₀ den (by linarith : (0 : ℝ) < p)).mpr
    linarith
  unfold increment
  rw [frac]
  constructor
  · have h := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (show 1 ≤ 1 + z by linarith) 4
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr zle)
      (mul_nonneg pos (show 0 ≤ z ^ 2 + 5 * z + 11 by positivity))
    calc
      _ ≤ 15 * z := by nlinarith only [h]
      _ ≤ 15 * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left zbd (by norm_num)
      _ = _ := by ring

private lemma fourthExpansion {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / (n.totient : ℝ)) ^ 4 =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, increment p := by
  rw [← prod_one_add]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [ht, ← div_div, div_self hn', one_div, ← prod_inv_distrib, ← prod_pow]
  apply prod_congr rfl
  intro p hp
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold increment
  have hi : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    have hnz : (p : ℝ) ≠ 0 := by linarith
    have hpred : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hi]
  ring

private lemma reciprocalSquares (H : ℕ) (hH : 1 ≤ H) :
    ∑ p ∈ Icc 2 H, 1 / (p : ℝ) ^ 2 ≤ 1 - 1 / (H : ℝ) := by
  induction H with
  | zero => omega
  | succ H ih =>
    by_cases hz : H = 0
    · subst H
      norm_num
    have hn : 1 ≤ H := by omega
    have hn' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hn
    have step : 1 / ((H : ℝ) + 1) ^ 2 ≤ 1 / (H : ℝ) - 1 / ((H : ℝ) + 1) := by
      have hp : (0 : ℝ) < (H : ℝ) := by linarith
      have hps : (0 : ℝ) < (H : ℝ) + 1 := by linarith
      field_simp
      nlinarith
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ H + 1), sum_insert (by simp)]
    push_cast
    linarith [ih hn]

/-- The fourth moment of `n / φ(n)` up to `H` is at most `exp 30 * H`. -/
theorem fourth_moment (H : ℕ) :
    ∑ n ∈ Ioc 0 H, ((n : ℝ) / (n.totient : ℝ)) ^ 4 ≤ (H : ℝ) * Real.exp 30 := by
  classical
  by_cases Hz : H = 0
  · simp [Hz]
  let P := (Icc 2 H).filter Nat.Prime
  let W := fun s : Finset ℕ => ∏ p ∈ s, increment p
  have pPrime : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have pTwo : ∀ p ∈ P, 2 ≤ p := fun p hp => (pPrime p hp).two_le
  have pSub (n : ℕ) (hn : n ∈ Ioc 0 H) : n.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le, (Nat.le_of_dvd (mem_Ioc.mp hn).1 dvd).trans
      (mem_Ioc.mp hn).2⟩, prime⟩
  have changeSum (n : ℕ) (hn : n ∈ Ioc 0 H) :
      ((n : ℝ) / (n.totient : ℝ)) ^ 4 = ∑ s ∈ P.powerset, if s ⊆ n.primeFactors then W s else 0 := by
    rw [fourthExpansion (mem_Ioc.mp hn).1, ← sum_filter]
    have eq : n.primeFactors.powerset = P.powerset.filter (fun s => s ⊆ n.primeFactors) := by
      ext s
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨h.trans (pSub n hn), h⟩, And.right⟩
    rw [eq]
  calc
    _ = ∑ n ∈ Ioc 0 H, ∑ s ∈ P.powerset, if s ⊆ n.primeFactors then W s else 0 :=
      sum_congr rfl changeSum
    _ = ∑ s ∈ P.powerset, ∑ n ∈ Ioc 0 H, if s ⊆ n.primeFactors then W s else 0 := sum_comm
    _ ≤ ∑ s ∈ P.powerset, (H : ℝ) * ∏ p ∈ s, increment p / (p : ℝ) := by
      apply sum_le_sum
      intro s hs
      have hsP := mem_powerset.mp hs
      let d : ℕ := ∏ p ∈ s, p
      have hd : 0 < d := Finset.prod_pos (fun p hp => (pPrime p (hsP hp)).pos)
      have hw : 0 ≤ W s := Finset.prod_nonneg (fun p hp => (increment_bounds (pTwo p (hsP hp))).1)
      have eq : (Ioc 0 H).filter (fun n => s ⊆ n.primeFactors) =
          (Ioc 0 H).filter (d ∣ ·) := by
        ext n
        simp only [mem_filter]
        refine and_congr_right (fun hn => ⟨?_, ?_⟩)
        · intro hsub
          exact (Finset.prod_dvd_prod_of_subset s n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
        · intro hdvd p hp
          exact Nat.mem_primeFactors.mpr ⟨pPrime p (hsP hp),
            (Finset.dvd_prod_of_mem _ hp).trans hdvd, (mem_Ioc.mp hn).1.ne'⟩
      have floor : ((H / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) := by
        apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
        exact_mod_cast Nat.div_mul_le_self H d
      rw [← sum_filter, eq, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, prod_div_distrib]
      have hcast : (d : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp [d]; push_cast; rfl
      rw [← hcast]
      calc
        _ ≤ ((H : ℝ) / (d : ℝ)) * W s := mul_le_mul_of_nonneg_right floor hw
        _ = _ := by unfold W; ring
    _ = (H : ℝ) * ∏ p ∈ P, (1 + increment p / (p : ℝ)) := by
      rw [prod_one_add, mul_sum]
    _ ≤ (H : ℝ) * Real.exp 30 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ub : ∏ p ∈ P, (1 + increment p / (p : ℝ)) ≤
          Real.exp (∑ p ∈ P, increment p / (p : ℝ)) := by
        rw [Real.exp_sum]
        apply Finset.prod_le_prod
        · intro p hp
          have hz : 0 ≤ increment p / (p : ℝ) :=
            div_nonneg (increment_bounds (pTwo p hp)).1 (by positivity)
          linarith
        · intro p _
          rw [add_comm]
          exact Real.add_one_le_exp (increment p / (p : ℝ))
      apply ub.trans
      apply Real.exp_le_exp.mpr
      calc
        ∑ p ∈ P, increment p / (p : ℝ) ≤ ∑ p ∈ P, 30 * (1 / (p : ℝ) ^ 2) := by
          apply sum_le_sum
          intro p hp
          have hb := (increment_bounds (pTwo p hp)).2
          have hpos : (0 : ℝ) < p := by exact_mod_cast (pPrime p hp).pos
          calc
            _ ≤ (30 / (p : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hb hpos.le
            _ = _ := by ring
        _ ≤ ∑ p ∈ Icc 2 H, 30 * (1 / (p : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ 30 := by
          rw [← mul_sum]
          have ht := reciprocalSquares H (Nat.pos_of_ne_zero Hz)
          have hi : 0 ≤ (1 : ℝ) / (H : ℝ) := by positivity
          linarith

end TotientFourthMoment
