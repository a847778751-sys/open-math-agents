import Mathlib

open Finset
open scoped BigOperators

namespace PrimeRemainderSieve

private noncomputable abbrev recip (n : ℕ) : ℝ := (n : ℝ)⁻¹

def odds (n : ℕ) : Finset ℕ := (Icc 1 n).filter Odd

noncomputable def oddMass (n : ℕ) : ℝ := ∑ a ∈ odds n, recip a

private lemma mem_odds {a n : ℕ} : a ∈ odds n ↔ 1 ≤ a ∧ a ≤ n ∧ Odd a := by
  simp [odds, and_assoc]

private lemma oddMass_nonneg (n : ℕ) : 0 ≤ oddMass n := by
  unfold oddMass
  positivity

private lemma oddMass_mono : Monotone oddMass := by
  intro n m hnm
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨ha₁, ha₂, hao⟩ := mem_odds.mp ha
    exact mem_odds.mpr ⟨ha₁, ha₂.trans hnm, hao⟩
  · intro a _ _
    positivity

/-- Odd multiples carry at most the reciprocal fraction of the harmonic weight. -/
private lemma oddMass_multiples (n m : ℕ) (hm : Odd m) :
    (∑ a ∈ (odds n).filter (m ∣ ·), recip a) ≤ recip m * oddMass n := by
  have hm0 : 0 < m := hm.pos
  have hs : (odds n).filter (m ∣ ·) = (odds (n / m)).image (m * ·) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, k, rfl⟩ := mem_filter.mp ha
      obtain ⟨ha₁, ha₂, hao⟩ := mem_odds.mp ha
      have hk : 1 ≤ k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at ha₁
      exact mem_image.mpr ⟨k, mem_odds.mpr ⟨hk,
        (Nat.le_div_iff_mul_le hm0).2 (by simpa [Nat.mul_comm] using ha₂),
        (Nat.odd_mul.mp hao).2⟩, rfl⟩
    · intro ha
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
      obtain ⟨hk₁, hk₂, hko⟩ := mem_odds.mp hk
      refine mem_filter.mpr ⟨mem_odds.mpr ⟨?_, ?_, Nat.odd_mul.mpr ⟨hm, hko⟩⟩, dvd_mul_right _ _⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm0.ne' (by omega))
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm0).mp hk₂
  rw [hs, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hm0 hab)]
  calc
    _ = recip m * oddMass (n / m) := by
      rw [oddMass, mul_sum]
      apply sum_congr rfl
      intro k _
      change ((↑(m * k) : ℝ)⁻¹) = recip m * recip k
      simp only [Nat.cast_mul, mul_inv_rev]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (oddMass_mono (Nat.div_le_self n m)) (by positivity)

private def oddPrimes (n : ℕ) : Finset ℕ := (Icc 3 n).filter Nat.Prime

private lemma square_reciprocal_odd (k : ℕ) :
    (recip (2 * k + 3)) ^ 2 ≤
      (1 / 4 : ℝ) * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
  change ((↑(2 * k + 3) : ℝ)⁻¹) ^ 2 ≤ _
  push_cast
  calc
    ((2 * (k : ℝ) + 3)⁻¹) ^ 2 = 1 / (2 * (k : ℝ) + 3) ^ 2 := by rw [inv_pow, one_div]
    _ ≤ 1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    _ = (1 / 4 : ℝ) * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
      field_simp
      ring

private lemma oddPrime_squareRecip_le (n : ℕ) :
    (∑ p ∈ oddPrimes n, (recip p) ^ 2) ≤ 1 / 4 := by
  have hs : oddPrimes n ⊆ (range n).image (fun k => 2 * k + 3) := by
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp
    have hop := Nat.odd_iff.mp (hprime.odd_iff.mpr hp₁)
    exact mem_image.mpr ⟨(p - 3) / 2, mem_range.mpr (by omega), by omega⟩
  have telescopes (N : ℕ) :
      (∑ k ∈ range N, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹)) =
        1 - ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  calc
    _ ≤ ∑ p ∈ (range n).image (fun k => 2 * k + 3), (recip p) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = ∑ k ∈ range n, (recip (2 * k + 3)) ^ 2 := sum_image (fun a _ b _ h => by omega)
    _ ≤ ∑ k ∈ range n, (1 / 4 : ℝ) * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) :=
      sum_le_sum fun k _ => square_reciprocal_odd k
    _ ≤ 1 / 4 := by
      rw [← mul_sum, telescopes]
      have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith

private noncomputable abbrev pairWeight (a : ℕ × ℕ) : ℝ := recip a.1 * recip a.2

private noncomputable def pairMass (s : Finset (ℕ × ℕ)) : ℝ := ∑ a ∈ s, pairWeight a

private lemma pairMass_product (s t : Finset ℕ) :
    pairMass (s ×ˢ t) = (∑ a ∈ s, recip a) * (∑ b ∈ t, recip b) := by
  rw [pairMass, sum_product, sum_mul]
  simp_rw [mul_sum]

private lemma pairMass_union_le (s t : Finset (ℕ × ℕ)) : pairMass (s ∪ t) ≤ pairMass s + pairMass t := by
  have hi : 0 ≤ pairMass (s ∩ t) := by unfold pairMass; positivity
  have h := sum_union_inter (f := pairWeight) (s₁ := s) (s₂ := t)
  dsimp only [pairMass] at *
  linarith

private lemma pairMass_cover {ι : Type*} (s : Finset (ℕ × ℕ)) (t : Finset ι)
    (u : ι → Finset (ℕ × ℕ)) (hs : ∀ a ∈ s, ∃ i ∈ t, a ∈ u i) :
    pairMass s ≤ ∑ i ∈ t, pairMass (u i) := by
  classical
  unfold pairMass
  calc
    _ ≤ ∑ a ∈ s, ∑ i ∈ t, if a ∈ u i then pairWeight a else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i, hi, hau⟩ := hs a ha
      simpa only [if_pos hau] using
        (single_le_sum (f := fun j => if a ∈ u j then pairWeight a else 0)
          (fun j _ => by split_ifs <;> positivity) hi)
    _ = ∑ i ∈ t, ∑ a ∈ s.filter (· ∈ u i), pairWeight a := by
      rw [sum_comm]
      simp_rw [sum_filter]
    _ ≤ _ := sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
        (fun _ _ _ => by positivity)

private def divisibleOdds (n m : ℕ) : Finset ℕ := (odds n).filter (m ∣ ·)

private def badPairsAt (n p : ℕ) : Finset (ℕ × ℕ) :=
  ((divisibleOdds n (p ^ 2) ×ˢ odds n) ∪ (odds n ×ˢ divisibleOdds n (p ^ 2))) ∪
    (divisibleOdds n p ×ˢ divisibleOdds n p)

private lemma badPairsAt_mass (n p : ℕ) (hp : Odd p) :
    pairMass (badPairsAt n p) ≤ 3 * (recip p) ^ 2 * (oddMass n) ^ 2 := by
  have ha : 0 ≤ oddMass n := oddMass_nonneg n
  have hp₂ : Odd (p ^ 2) := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mpr hp
  have hsingle : (∑ a ∈ divisibleOdds n p, recip a) ≤ recip p * oddMass n := oddMass_multiples n p hp
  have hsq : (∑ a ∈ divisibleOdds n (p ^ 2), recip a) ≤ (recip p) ^ 2 * oddMass n := by
    simpa only [divisibleOdds, recip, Nat.cast_pow, inv_pow] using oddMass_multiples n (p ^ 2) hp₂
  have hboth :
      (∑ a ∈ divisibleOdds n p, recip a) * (∑ a ∈ divisibleOdds n p, recip a) ≤
        (recip p * oddMass n) * (recip p * oddMass n) := by
    exact mul_le_mul hsingle hsingle (by positivity) (by positivity)
  unfold badPairsAt
  refine (pairMass_union_le _ _).trans ?_
  refine (add_le_add (pairMass_union_le _ _) le_rfl).trans ?_
  simp only [pairMass_product]
  have h₁ := mul_le_mul_of_nonneg_right hsq ha
  have h₂ := mul_le_mul_of_nonneg_left hsq ha
  change _ * oddMass n + oddMass n * _ + _ ≤ _
  nlinarith only [h₁, h₂, hboth]

private def Good (a : ℕ × ℕ) : Prop := Squarefree a.1 ∧ Squarefree a.2 ∧ a.1.Coprime a.2

private instance (a : ℕ × ℕ) : Decidable (Good a) := by unfold Good; infer_instance

def goodPairs (n : ℕ) : Finset (ℕ × ℕ) := (odds n ×ˢ odds n).filter Good

private lemma oddPrime_of_dvd {n p a : ℕ} (ha : a ∈ odds n) (hp : p.Prime) (hpa : p ∣ a) :
    p ∈ oddPrimes n := by
  obtain ⟨ha₁, ha₂, hao⟩ := mem_odds.mp ha
  have hpo : Odd p := by
    obtain ⟨m, rfl⟩ := hpa
    exact (Nat.odd_mul.mp hao).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.odd_iff.mp hpo,
    (Nat.le_of_dvd (by omega : 0 < a) hpa).trans ha₂⟩, hp⟩

private lemma exists_prime_sq_of_not_squarefree {a : ℕ} (ha : ¬Squarefree a) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ a := by
  rw [Nat.squarefree_iff_prime_squarefree] at ha
  push Not at ha
  simpa only [pow_two] using ha

private lemma badPair_cover (n : ℕ) {a : ℕ × ℕ} (ha : a ∈ (odds n ×ˢ odds n).filter (¬Good ·)) :
    ∃ p ∈ oddPrimes n, a ∈ badPairsAt n p := by
  obtain ⟨hab, hng⟩ := mem_filter.mp ha
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp hab
  simp only [Good, not_and_or] at hng
  rcases hng with h | h | h
  · obtain ⟨p, hp, hpa⟩ := exists_prime_sq_of_not_squarefree h
    have hpd : p ∣ a.1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpa
    exact ⟨p, oddPrime_of_dvd ha₁ hp hpd, mem_union_left _ (mem_union_left _
      (mem_product.mpr ⟨mem_filter.mpr ⟨ha₁, hpa⟩, ha₂⟩))⟩
  · obtain ⟨p, hp, hpa⟩ := exists_prime_sq_of_not_squarefree h
    have hpd : p ∣ a.2 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpa
    exact ⟨p, oddPrime_of_dvd ha₂ hp hpd, mem_union_left _ (mem_union_right _
      (mem_product.mpr ⟨ha₁, mem_filter.mpr ⟨ha₂, hpa⟩⟩))⟩
  · obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ⟨p, oddPrime_of_dvd ha₁ hp hpa, mem_union_right _
      (mem_product.mpr ⟨mem_filter.mpr ⟨ha₁, hpa⟩, mem_filter.mpr ⟨ha₂, hpb⟩⟩)⟩

/-- The odd coprime squarefree pairs retain a fixed fraction of harmonic mass. -/
theorem goodPairs_mass_lower (n : ℕ) :
    (oddMass n) ^ 2 / 4 ≤ ∑ a ∈ goodPairs n, pairWeight a := by
  let D := odds n ×ˢ odds n
  have hsum : pairMass (goodPairs n) + pairMass (D.filter (¬Good ·)) = (oddMass n) ^ 2 := by
    calc
      _ = pairMass D := sum_filter_add_sum_filter_not D Good pairWeight
      _ = _ := by
        change pairMass (odds n ×ˢ odds n) = _
        rw [pairMass_product, oddMass, sq]
  have hbad : pairMass (D.filter (¬Good ·)) ≤ 3 / 4 * (oddMass n) ^ 2 := by
    refine (pairMass_cover _ (oddPrimes n) (badPairsAt n) (fun a => badPair_cover n)).trans ?_
    calc
      _ ≤ ∑ p ∈ oddPrimes n, 3 * (recip p) ^ 2 * (oddMass n) ^ 2 := by
        apply sum_le_sum
        intro p hp
        have ho : Odd p := (mem_filter.mp hp).2.odd_iff.mpr (mem_Icc.mp (mem_filter.mp hp).1).1
        exact badPairsAt_mass n p ho
      _ = (3 * ∑ p ∈ oddPrimes n, (recip p) ^ 2) * (oddMass n) ^ 2 := by
        simp only [sum_mul, mul_sum]
      _ ≤ _ := by gcongr; linarith [oddPrime_squareRecip_le n]
  change _ ≤ pairMass (goodPairs n)
  linarith

theorem oddMass_ge_log (n : ℕ) :
    Real.log ((n / 2 : ℕ) + 1) / 2 ≤ oddMass n := by
  let m := n / 2
  have hs : (range m).image (fun k => 2 * k + 1) ⊆ odds n := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hk' := mem_range.mp hk
    refine mem_odds.mpr ⟨by omega, ?_, ⟨k, by omega⟩⟩
    dsimp [m] at hk'
    omega
  calc
    _ ≤ (harmonic m : ℝ) / 2 := by
      exact div_le_div_of_nonneg_right (by simpa [m, Nat.cast_add] using log_add_one_le_harmonic m)
        (by norm_num)
    _ = ∑ k ∈ range m, (1 / 2 : ℝ) * recip (k + 1) := by
      rw [harmonic]
      push_cast
      rw [← mul_sum]
      simp only [recip, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ k ∈ range m, recip (2 * k + 1) := by
      apply sum_le_sum
      intro k _
      change (1 / 2 : ℝ) * ((↑(k + 1) : ℝ)⁻¹) ≤ ((↑(2 * k + 1) : ℝ)⁻¹)
      push_cast
      rw [one_div, ← mul_inv_rev]
      apply inv_anti₀ (by positivity)
      linarith
    _ = ∑ a ∈ (range m).image (fun k => 2 * k + 1), recip a :=
      (sum_image (fun a _ b _ h => by omega)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

def oddSquarefree (n : ℕ) : Finset ℕ := (odds n).filter Squarefree

theorem card_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero, ← Finset.prod_const]
  apply prod_congr rfl
  intro p hp
  have hpos : 0 < n.factorization p := by
    rw [← n.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := hn.natFactorization_le_one p
  omega

noncomputable def unshiftedDenominator (z : ℕ) : ℝ :=
  ∑ k ∈ oddSquarefree z, (2 : ℝ) ^ k.primeFactors.card * recip k

private lemma goodPairs_maps_to {n z : ℕ} (hz : n ^ 2 ≤ z) (a : ℕ × ℕ) (ha : a ∈ goodPairs n) :
    a.1 * a.2 ∈ oddSquarefree z := by
  obtain ⟨hm, hgood⟩ := mem_filter.mp ha
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp hm
  obtain ⟨ha₁pos, ha₁le, ha₁odd⟩ := mem_odds.mp ha₁
  obtain ⟨ha₂pos, ha₂le, ha₂odd⟩ := mem_odds.mp ha₂
  have hle := (Nat.mul_le_mul ha₁le ha₂le).trans (by simpa only [pow_two] using hz)
  have hb : 1 ≤ a.1 * a.2 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact mem_filter.mpr ⟨mem_odds.mpr ⟨hb, hle, Nat.odd_mul.mpr ⟨ha₁odd, ha₂odd⟩⟩,
    (Nat.squarefree_mul hgood.2.2).2 ⟨hgood.1, hgood.2.1⟩⟩

private lemma goodPairs_fiber_card (n k : ℕ) (hk : k ≠ 0) :
    ((goodPairs n).filter (fun a => a.1 * a.2 = k)).card ≤ k.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨⟨a.2, (mem_filter.mp ha).2.symm⟩, hk⟩
  · intro a ha b hb hab
    have hm := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hne : a.1 ≠ 0 := fun hz => hk (by simpa [hz] using (mem_filter.mp ha).2.symm)
    apply Prod.ext hab
    have hm' : a.1 * a.2 = a.1 * b.2 := by simpa only [← hab] using hm
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) hm'

/-- A logarithmic-square lower bound for the reference sieve denominator. -/
theorem unshiftedDenominator_lower (n z : ℕ) (hz : n ^ 2 ≤ z) :
    (Real.log ((n / 2 : ℕ) + 1)) ^ 2 / 16 ≤ unshiftedDenominator z := by
  have hlog : 0 ≤ Real.log ((n / 2 : ℕ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hob := oddMass_ge_log n
  have hsquare : (Real.log ((n / 2 : ℕ) + 1) / 2) ^ 2 ≤ (oddMass n) ^ 2 := by
    gcongr
  calc
    _ ≤ (oddMass n) ^ 2 / 4 := by nlinarith only [hsquare]
    _ ≤ ∑ a ∈ goodPairs n, pairWeight a := goodPairs_mass_lower n
    _ = ∑ k ∈ oddSquarefree z, ∑ a ∈ (goodPairs n).filter (fun a => a.1 * a.2 = k),
        pairWeight a := (sum_fiberwise_of_maps_to (goodPairs_maps_to hz) _).symm
    _ ≤ unshiftedDenominator z := by
      unfold unshiftedDenominator
      apply sum_le_sum
      intro k hk
      have hsf := (mem_filter.mp hk).2
      have hcard := goodPairs_fiber_card n k hsf.ne_zero
      rw [card_divisors_of_squarefree hsf] at hcard
      have hw : ∀ a ∈ (goodPairs n).filter (fun a => a.1 * a.2 = k), pairWeight a = recip k := by
        intro a ha
        rw [← (mem_filter.mp ha).2]
        change recip a.1 * recip a.2 = ((↑(a.1 * a.2) : ℝ)⁻¹)
        simp only [Nat.cast_mul, mul_inv_rev]
        exact mul_comm _ _
      rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard

noncomputable def baseWeight (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, 2 / (p : ℝ)

theorem baseWeight_eq {n : ℕ} (hn : Squarefree n) :
    baseWeight n = (2 : ℝ) ^ n.primeFactors.card * recip n := by
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) (Nat.prod_primeFactors_of_squarefree hn)
  push_cast at hcast
  unfold baseWeight
  simp only [recip, div_eq_mul_inv, prod_mul_distrib, prod_const,
    prod_inv_distrib, hcast]

theorem unshiftedDenominator_eq_sum (z : ℕ) :
    unshiftedDenominator z = ∑ k ∈ oddSquarefree z, baseWeight k := by
  exact sum_congr rfl fun k hk => (baseWeight_eq (mem_filter.mp hk).2).symm

noncomputable def coprimeDenominator (d z : ℕ) : ℝ :=
  ∑ k ∈ (oddSquarefree z).filter (·.Coprime d), baseWeight k

private lemma coprimeDenominator_nonneg (d z : ℕ) : 0 ≤ coprimeDenominator d z := by
  unfold coprimeDenominator baseWeight
  positivity

private lemma shift_pairFactor_le (d : ℕ) (hd : 0 < d) :
    (∏ p ∈ d.primeFactors, (1 + 2 / (p : ℝ))) ≤ ((d : ℝ) / d.totient) ^ 2 := by
  have ht := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at ht
  let f : ℕ → ℝ := fun p => 1 - (p : ℝ)⁻¹
  have hf (p : ℕ) (hp : p ∈ d.primeFactors) : 0 < f p := by
    have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hh : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
    dsimp [f]
    linarith
  have hfprod : 0 < ∏ p ∈ d.primeFactors, f p := prod_pos hf
  have ht' : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, f p := ht
  have hprod : (∏ p ∈ d.primeFactors, (f p)⁻¹) = (d : ℝ) / d.totient := by
    rw [prod_inv_distrib, ht']
    field_simp [hfprod.ne', show (d : ℝ) ≠ 0 by positivity]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, ((f p)⁻¹) ^ 2 := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hh : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (hf p hp) 2)]
      rw [div_eq_mul_inv]
      dsimp [f]
      nlinarith only [mul_nonneg (sq_nonneg ((p : ℝ)⁻¹)) (by linarith : 0 ≤ 3 - 2 * (p : ℝ)⁻¹)]
    _ = _ := by rw [prod_pow, hprod]

/-- The reference harmonic sieve loses at most the square of the Euler-factor ratio
when it is restricted to numbers coprime to a shift. -/
theorem unshiftedDenominator_le_coprime (d z : ℕ) (hd : 0 < d) :
    unshiftedDenominator z ≤ ((d : ℝ) / d.totient) ^ 2 * coprimeDenominator d z := by
  let source := oddSquarefree z
  let pieces := d.primeFactors.powerset
  let remainders := source.filter (·.Coprime d)
  let encode (k : ℕ) := ((k.gcd d).primeFactors, k / k.gcd d)
  let w (s : Finset ℕ × ℕ) := (∏ p ∈ s.1, 2 / (p : ℝ)) * baseWeight s.2
  have hfactor (k : ℕ) : k.gcd d * (k / k.gcd d) = k := by
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left k d)
  have hpieces (k : ℕ) (hk : k ∈ source) : encode k ∈ pieces ×ˢ remainders := by
    obtain ⟨hko, hks⟩ := mem_filter.mp hk
    obtain ⟨_, hkle, hko⟩ := mem_odds.mp hko
    refine mem_product.mpr ⟨mem_powerset.mpr (Nat.primeFactors_mono (Nat.gcd_dvd_right k d) hd.ne'), ?_⟩
    have hsq : Squarefree (k.gcd d * (k / k.gcd d)) := by rwa [hfactor]
    have hodd : Odd (k.gcd d * (k / k.gcd d)) := by rwa [hfactor]
    have hq := hsq.of_mul_right
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_odds.mpr ⟨Nat.one_le_iff_ne_zero.mpr hq.ne_zero,
      (Nat.div_le_self _ _).trans hkle, (Nat.odd_mul.mp hodd).2⟩, hq⟩,
      Nat.coprime_div_gcd_of_squarefree hks hd.ne'⟩
  have heq (k : ℕ) (hk : k ∈ source) : baseWeight k = w (encode k) := by
    have hsq : Squarefree (k.gcd d * (k / k.gcd d)) := by rw [hfactor]; exact (mem_filter.mp hk).2
    have hcop := Nat.coprime_of_squarefree_mul hsq
    unfold baseWeight w encode
    conv_lhs => rw [← hfactor k]
    rw [Nat.primeFactors_mul hsq.of_mul_left.ne_zero hsq.of_mul_right.ne_zero,
      prod_union hcop.disjoint_primeFactors]
    rfl
  have hinj : Set.InjOn encode (source : Set ℕ) := by
    intro a ha b hb hab
    have hfirst := congrArg Prod.fst hab
    have hsecond := congrArg Prod.snd hab
    have ha' : Squarefree (a.gcd d) := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left a d)
      (mem_filter.mp (show a ∈ source from ha)).2
    have hb' : Squarefree (b.gcd d) := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left b d)
      (mem_filter.mp (show b ∈ source from hb)).2
    have hg : a.gcd d = b.gcd d := by
      change (a.gcd d).primeFactors = (b.gcd d).primeFactors at hfirst
      rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hfirst]
    change a / a.gcd d = b / b.gcd d at hsecond
    rw [← hfactor a, ← hfactor b, hsecond, hg]
  have htarget : (∑ s ∈ pieces ×ˢ remainders, w s) =
      (∏ p ∈ d.primeFactors, (1 + 2 / (p : ℝ))) * coprimeDenominator d z := by
    rw [sum_product]
    simp_rw [w, ← mul_sum]
    rw [← sum_mul, coprimeDenominator]
    congr 1
    simpa [pieces, add_comm (1 : ℝ)] using (prod_add_one (f := fun p : ℕ => (2 : ℝ) / p) d.primeFactors).symm
  rw [unshiftedDenominator_eq_sum]
  calc
    _ = ∑ k ∈ source, w (encode k) := sum_congr rfl heq
    _ = ∑ s ∈ source.image encode, w s := (sum_image (fun a ha b hb => hinj ha hb)).symm
    _ ≤ ∑ s ∈ pieces ×ˢ remainders, w s := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
        exact hpieces k hk
      · intro s _ _
        unfold w baseWeight
        positivity
    _ = _ := htarget
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_pairFactor_le d hd) (coprimeDenominator_nonneg d z)

end PrimeRemainderSieve
