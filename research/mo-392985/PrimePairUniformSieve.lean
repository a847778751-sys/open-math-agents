import OddHarmonicPairs
import PrimePairSetup
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.Selberg

open Filter Finset
open scoped BigOperators ArithmeticFunction.omega

namespace PrimeRemainderSieve

def primePairMultiplicity (x d : ℕ) : ℕ :=
  ((range (x + 1)).filter fun p => p.Prime ∧ (p + d).Prime).card

noncomputable def totientWeight (d : ℕ) : ℝ := ((d : ℝ) / d.totient) ^ 2

private noncomputable def pairSieve (x d z : ℕ) (hd : 0 < d) (heven : 2 ∣ d)
    (hz : 1 ≤ z) : SelbergSieve where
  toBoundingSieve := PrimePairSieve.primePairBoundingSieve (x + 1) d (primorial z)
    hd heven (squarefree_primorial z)
  level := (z : ℝ) ^ 2
  one_le_level := by
    exact one_le_pow₀ (by exact_mod_cast hz)

private lemma pair_sifted_plus_small (x d z : ℕ) (hd : 0 < d) (heven : 2 ∣ d) (hz : 1 ≤ z) :
    (primePairMultiplicity x d : ℝ) ≤ (pairSieve x d z hd heven hz).toBoundingSieve.siftedSum +
      (z : ℝ) + 1 := by
  let A := (range (x + 1)).filter fun p => p.Prime ∧ (p + d).Prime
  let B := (range (x + 1)).filter fun p => (primorial z).Coprime (p * (p + d))
  have hs : A ⊆ B ∪ range (z + 1) := by
    intro p hp
    obtain ⟨hpx, hp, hp'⟩ := mem_filter.mp hp
    by_cases hpz : p ≤ z
    · exact mem_union_right _ (mem_range.mpr (by omega))
    · refine mem_union_left _ (mem_filter.mpr ⟨hpx, ?_⟩)
      by_contra h
      obtain ⟨q, hq, hqP, hqN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hle := hq.dvd_primorial_iff.mp hqP
      rcases hq.dvd_mul.mp hqN with hq1 | hq2
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq1
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp').mp hq2
        omega
  have hsift : (pairSieve x d z hd heven hz).toBoundingSieve.siftedSum = B.card :=
    PrimePairSieve.primePair_siftedSum _ _ _ hd heven (squarefree_primorial z)
  have hc := (card_le_card hs).trans (card_union_le B (range (z + 1)))
  rw [hsift]
  simpa only [primePairMultiplicity, A, card_range, Nat.cast_add, Nat.cast_one, add_assoc] using
    (show (A.card : ℝ) ≤ ((B.card + (range (z + 1)).card : ℕ) : ℝ) from by exact_mod_cast hc)

private lemma summand_ge_baseWeight (x d z : ℕ) (hd : 0 < d) (heven : 2 ∣ d)
    (hz : 1 ≤ z) {k : ℕ} (hk : k ∈ (oddSquarefree z).filter (·.Coprime d)) :
    baseWeight k ≤ SelbergSieve.selbergTerms (pairSieve x d z hd heven hz).toBoundingSieve k := by
  let s := (pairSieve x d z hd heven hz).toBoundingSieve
  obtain ⟨hks, hcop⟩ := mem_filter.mp hk
  obtain ⟨hko, hsf⟩ := mem_filter.mp hks
  have hko' : k ∈ Icc 1 z ∧ Odd k := mem_filter.mp hko
  have hle := (mem_Icc.mp hko'.1).2
  have hdiv : k ∣ s.prodPrimes := hsf.dvd_primorial.trans (primorial_dvd_primorial hle)
  change baseWeight k ≤ SelbergSieve.selbergTerms s k
  rw [baseWeight, SelbergSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (s := s) hdiv,
    ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpk := Nat.dvd_of_mem_primeFactors hp
  have hpo : Odd p := by
    obtain ⟨b, hb⟩ := hpk
    have h := hko'.2
    rw [hb] at h
    exact (Nat.odd_mul.mp h).1
  have hp3 : 3 ≤ (p : ℝ) := by exact_mod_cast hprime.odd_iff.mp hpo
  have hpd : ¬p ∣ d := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hpk, h⟩) hcop
  change 2 / (p : ℝ) ≤ PrimePairSieve.pairDensity d p * (1 / (1 - PrimePairSieve.pairDensity d p))
  rw [PrimePairSieve.pairDensity_prime p d hprime, if_neg hpd]
  have hpos : 0 < (2 : ℝ) / p := by positivity
  have hsmall : (2 : ℝ) / p < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hone : 1 ≤ 1 / (1 - (2 : ℝ) / p) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - (2 : ℝ) / p)]
    linarith
  exact le_mul_of_one_le_right hpos.le hone

set_option maxHeartbeats 1000000 in
private lemma coprimeDenominator_le_sieve (x d z : ℕ) (hd : 0 < d) (heven : 2 ∣ d) (hz : 1 ≤ z) :
    coprimeDenominator d z ≤ (pairSieve x d z hd heven hz).selbergBoundingSum := by
  let s := pairSieve x d z hd heven hz
  let S := (oddSquarefree z).filter (·.Coprime d)
  let w (n : ℕ) := if (n : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 then
    SelbergSieve.selbergTerms s.toBoundingSieve n else 0
  have hs (k : ℕ) (hk : k ∈ S) : k ∈ (primorial z).divisors ∧ k ≤ z := by
    have hf := (mem_filter.mp hk).1
    obtain ⟨hko, hsf⟩ := mem_filter.mp hf
    have h : k ∈ Icc 1 z ∧ Odd k := mem_filter.mp hko
    have hle := (mem_Icc.mp h.1).2
    exact ⟨Nat.mem_divisors.mpr ⟨hsf.dvd_primorial.trans (primorial_dvd_primorial hle),
      primorial_ne_zero z⟩, hle⟩
  have hsub : S ⊆ (primorial z).divisors := fun n hn => (hs n hn).1
  change (∑ k ∈ S, baseWeight k) ≤ ∑ k ∈ (primorial z).divisors, w k
  calc
    _ ≤ ∑ k ∈ S, w k := by
      apply sum_le_sum
      intro k hk
      have hle : (k : ℝ) ≤ z := by exact_mod_cast (hs k hk).2
      dsimp only [w]
      rw [if_pos (pow_le_pow_left₀ (by positivity) hle 2)]
      exact summand_ge_baseWeight x d z hd heven hz hk
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro k hk _
      unfold w
      split_ifs
      · have hkP : k ∣ s.toBoundingSieve.prodPrimes := Nat.dvd_of_mem_divisors hk
        exact (SelbergSieve.selbergTerms_pos s.toBoundingSieve k hkP).le
      · exact le_rfl

private lemma sieveCoefficient_le {k : ℕ} (h : Squarefree k) :
    (3 : ℝ) ^ ω k ≤ (k : ℝ) ^ 2 := by
  change (3 : ℝ) ^ k.primeFactors.card ≤ _
  calc
    _ = ∏ _p ∈ k.primeFactors, (3 : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ k.primeFactors, (p : ℝ) ^ 2 := by
      apply prod_le_prod (fun _ _ => by norm_num)
      intro p hp
      have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      nlinarith
    _ = _ := by rw [prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

private lemma pair_sieve_error_bound (x d z : ℕ) (hd : 0 < d) (heven : 2 ∣ d) (hz : 1 ≤ z) :
    (∑ k ∈ (primorial z).divisors, if (k : ℝ) ≤ (z : ℝ) ^ 2 then
      (3 : ℝ) ^ ω k * |(pairSieve x d z hd heven hz).toBoundingSieve.rem k| else 0) ≤
      ((z : ℝ) ^ 2 + 1) ^ 4 := by
  let s := (pairSieve x d z hd heven hz).toBoundingSieve
  let M := (z : ℝ) ^ 2 + 1
  let D := (primorial z).divisors.filter fun (k : ℕ) => (k : ℝ) ≤ (z : ℝ) ^ 2
  rw [← sum_filter]
  have hsub : D ⊆ range (z ^ 2 + 1) := by
    intro k hk
    have hle : k ≤ z ^ 2 := by exact_mod_cast (mem_filter.mp hk).2
    exact mem_range.mpr (by omega)
  change (∑ k ∈ D, (3 : ℝ) ^ ω k * |s.rem k|) ≤ M ^ 4
  calc
    _ ≤ ∑ _k ∈ D, M ^ 3 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkD, hkle⟩ := mem_filter.mp hk
      have hsf := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hkD) (squarefree_primorial z)
      have hk0 : 0 < k := Nat.pos_of_mem_divisors hkD
      have hcount : (PrimePairSieve.pairResidues k d).card ≤ k := by
        simpa only [PrimePairSieve.pairResidues, card_range] using
          card_filter_le (range k) (fun r => k ∣ r * (r + d))
      have hrem : |s.rem k| ≤ k :=
        (PrimePairSieve.primePair_rem_bound _ _ _ hd heven (squarefree_primorial z) _ hk0).trans
        (by exact_mod_cast hcount)
      have hkM : (k : ℝ) ≤ M := by dsimp [M]; linarith
      calc
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) := mul_le_mul (sieveCoefficient_le hsf) hrem (abs_nonneg _) (by positivity)
        _ = (k : ℝ) ^ 3 := by ring
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hkM 3
    _ ≤ ∑ _k ∈ range (z ^ 2 + 1), M ^ 3 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      change M * M ^ 3 = M ^ 4
      ring

/-- A uniform finite upper bound for prime pairs at a positive even shift. -/
theorem primePairMultiplicity_even_finite (x d n z : ℕ) (hd : 0 < d) (heven : 2 ∣ d)
    (hn : 2 ≤ n) (hz : 1 ≤ z) (hnz : n ^ 2 ≤ z) :
    (primePairMultiplicity x d : ℝ) ≤
      (16 * ((x : ℝ) + 1) / (Real.log (((n / 2 : ℕ) : ℝ) + 1)) ^ 2) * totientWeight d +
      (((z : ℝ) ^ 2 + 1) ^ 4 + (z : ℝ) + 1) := by
  let s := pairSieve x d z hd heven hz
  let L := Real.log (((n / 2 : ℕ) : ℝ) + 1)
  let E := ((z : ℝ) ^ 2 + 1) ^ 4
  let R := ∑ k ∈ (primorial z).divisors, if (k : ℝ) ≤ (z : ℝ) ^ 2 then
    (3 : ℝ) ^ ω k * |s.toBoundingSieve.rem k| else 0
  have hL : 0 < L := by
    apply Real.log_pos
    rw [lt_add_iff_pos_left]
    exact_mod_cast (by omega : 0 < n / 2)
  have hG := s.selbergBoundingSum_pos
  have hW : 0 ≤ totientWeight d := sq_nonneg _
  have hbound : L ^ 2 / 16 ≤ totientWeight d * s.selbergBoundingSum :=
    ((unshiftedDenominator_lower n z hnz).trans (unshiftedDenominator_le_coprime d z hd)).trans
      (mul_le_mul_of_nonneg_left (coprimeDenominator_le_sieve x d z hd heven hz) hW)
  have hquot : ((x : ℝ) + 1) / s.selbergBoundingSum ≤ (16 * ((x : ℝ) + 1) / L ^ 2) * totientWeight d := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hG (pow_pos hL 2)]
    have hh : L ^ 2 ≤ 16 * (totientWeight d * s.selbergBoundingSum) := by linarith only [hbound]
    have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ (x : ℝ) + 1 by positivity)
    nlinarith only [hk]
  have hsift := s.selberg_bound_simple
  have herror : R ≤ E := pair_sieve_error_bound x d z hd heven hz
  change s.toBoundingSieve.siftedSum ≤ ((x + 1 : ℕ) : ℝ) / s.selbergBoundingSum + R at hsift
  push_cast at hsift
  have hf := pair_sifted_plus_small x d z hd heven hz
  change (primePairMultiplicity x d : ℝ) ≤ s.toBoundingSieve.siftedSum + (z : ℝ) + 1 at hf
  change (primePairMultiplicity x d : ℝ) ≤ (16 * ((x : ℝ) + 1) / L ^ 2) * totientWeight d +
    (E + (z : ℝ) + 1)
  linarith only [hf, hsift, herror, hquot]

private lemma one_le_totientWeight {d : ℕ} (hd : 0 < d) : 1 ≤ totientWeight d := by
  unfold totientWeight
  apply one_le_pow₀
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  exact (one_le_div hp).mpr (by exact_mod_cast Nat.totient_le d)

/-- A sieve cutoff with the indicated elementary growth bounds gives the uniform upper bound. -/
theorem uniformEvenPrimePairBound_of_cutoff
    (hcutoff : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∃ n z : ℕ, 2 ≤ n ∧ 1 ≤ z ∧ n ^ 2 ≤ z ∧
        16 * ((x : ℝ) + 1) / (Real.log (((n / 2 : ℕ) : ℝ) + 1)) ^ 2 +
          (((z : ℝ) ^ 2 + 1) ^ 4 + (z : ℝ) + 1) ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ x → 2 ∣ d →
      (primePairMultiplicity x d : ℝ) ≤ (C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * totientWeight d := by
  obtain ⟨C, hC, hparameter⟩ := hcutoff
  refine ⟨C, hC, ?_⟩
  filter_upwards [hparameter] with x hx
  obtain ⟨n, z, hn, hz, hnz, hineq⟩ := hx
  intro d hd _ heven
  let A := 16 * ((x : ℝ) + 1) / (Real.log (((n / 2 : ℕ) : ℝ) + 1)) ^ 2
  let E := ((z : ℝ) ^ 2 + 1) ^ 4 + (z : ℝ) + 1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW := one_le_totientWeight hd
  calc
    _ ≤ A * totientWeight d + E := primePairMultiplicity_even_finite x d n z hd heven hn hz hnz
    _ ≤ (A + E) * totientWeight d := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hE hW)
    _ ≤ _ := mul_le_mul_of_nonneg_right hineq (by linarith)

end PrimeRemainderSieve
