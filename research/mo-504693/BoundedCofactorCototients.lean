import Mathlib

/-!
# Consecutive even numbers avoiding cototients with a bounded cofactor

For a prime `p` coprime to an odd cofactor `c`, the cototient of
`2 ^ (a + 1) * c * p` is `2 ^ a * ((2 * c - φ(c)) * p + φ(c))`.
A finite collection of such affine prime families can be avoided by a single
arithmetic progression. The finitely many cases where `p` divides `c` are
included as constant families.
-/

namespace BoundedCofactorCototients

open Nat

/-- Assign a distinct fresh odd prime to each of the prescribed congruences. -/
private lemma congruence_block (M D : ℕ) (hM : 0 < M) (s : Finset (ℕ × ℕ)) :
    ∃ P C r : ℕ, 0 < P ∧ M ∣ P ∧ r ≡ 0 [MOD M] ∧
      ∀ x : ℕ, x ≡ r [MOD P] → C < x →
        ∀ t ∈ s, ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ D < q ∧
          2 * (x + t.1) ≡ t.2 [MOD q] ∧ (q + 1) * D < x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨M, 0, 0, hM, dvd_rfl, Nat.ModEq.refl _, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨P, C, r, hP, hMP, hr, hold⟩ := ih
    obtain ⟨q, hqbound, hq⟩ := Nat.exists_infinite_primes (P + D + 2)
    have hq₂ : q ≠ 2 := by omega
    have hco : P.Coprime q := by
      apply Nat.Coprime.symm
      apply (hq.coprime_iff_not_dvd).mpr
      intro h
      have := Nat.le_of_dvd hP h
      omega
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq₂
    let b := (u + 1) * t.2 + t.1 * (q - 1)
    have hbi : b + t.1 = (u + 1) * t.2 + t.1 * q := by
      dsimp [b]
      have hsucc : (q - 1).succ = q := by omega
      rw [Nat.add_assoc, ← Nat.mul_succ, hsucc]
    have htwo : 2 * (u + 1) = q + 1 := by omega
    have hb : 2 * (b + t.1) ≡ t.2 [MOD q] := by
      have he : 2 * (b + t.1) = q * (t.2 + 2 * t.1) + t.2 := by
        rw [hbi, Nat.mul_add, ← Nat.mul_assoc, htwo]
        ring
      rw [he]
      exact Nat.ModEq.modulus_mul_add
    let r' := Nat.chineseRemainder hco r b
    refine ⟨P * q, max C ((q + 1) * D), r', Nat.mul_pos hP hq.pos,
      hMP.trans (dvd_mul_right P q), ?_, ?_⟩
    · exact (r'.property.1.of_dvd hMP).trans hr
    intro x hx hlarge v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · have hxq : x ≡ b [MOD q] :=
        (hx.of_dvd (dvd_mul_left q P)).trans r'.property.2
      exact ⟨q, hq, hq₂, by omega, ((hxq.add_right v.1).mul_left 2).trans hb,
        lt_of_le_of_lt (le_max_right _ _) hlarge⟩
    · exact hold x ((hx.of_dvd (dvd_mul_right P q)).trans r'.property.1)
        (lt_of_le_of_lt (le_max_left _ _) hlarge) v hv

/-- Every sufficiently long interval of starting positions contains a length `k`
block of even numbers avoiding every `2 ^ a * (d * p + e)`, where `(d, e)` is in
the fixed finite set `A` and `p` is prime. The slope `d` may be zero. -/
theorem syndetic_avoid_affine_prime_families (A : Finset (ℕ × ℕ)) (k : ℕ) :
    ∃ B : ℕ, ∀ z : ℕ, ∃ x : ℕ, z ≤ x ∧ x ≤ z + B ∧
      ∀ m : ℕ, 2 * x + 2 ≤ m → m ≤ 2 * x + 2 * k → Even m →
        ∀ a : ℕ, ∀ w ∈ A, ∀ p : ℕ, p.Prime → m ≠ 2 ^ a * (w.1 * p + w.2) := by
  let S := A.sup fun w => w.1 + w.2
  let D := 2 ^ k * S
  let s : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ
    ((Finset.range (k + 1) ×ˢ A).image fun v => 2 ^ v.1 * v.2.2)
  obtain ⟨P, C, r, hP, hMP, hr, hblock⟩ := congruence_block (2 ^ k) D (by positivity) s
  refine ⟨r + P * (C + 1), ?_⟩
  intro z
  let x := r + P * (z / P + (C + 1))
  have hdiv := Nat.mod_add_div z P
  have hmod := Nat.mod_lt z hP
  have hPlo : C + 1 ≤ P * (C + 1) := Nat.le_mul_of_pos_left _ hP
  have hZ : z ≤ x := by
    dsimp [x]
    rw [Nat.mul_add]
    have hP' : P ≤ P * (C + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB : x ≤ z + (r + P * (C + 1)) := by
    dsimp [x]
    rw [Nat.mul_add]
    omega
  have hC : C < x := by
    dsimp [x]
    rw [Nat.mul_add]
    omega
  have hx : x ≡ r [MOD P] := by
    dsimp [x]
    rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add
  have hxM : 2 ^ k ∣ x := Nat.modEq_zero_iff_dvd.mp ((hx.of_dvd hMP).trans hr)
  refine ⟨x, hZ, hB, ?_⟩
  intro m hmlo hmhi hme a w hw p hp hmp
  obtain ⟨v, hv⟩ := hme
  let i := v - x
  have hi : 1 ≤ i ∧ i ≤ k := by dsimp [i]; omega
  have hmi : m = 2 * (x + i) := by dsimp [i]; omega
  have ha : a < k + 1 := by
    by_contra! hlarge
    have hd : 2 ^ (k + 1) ∣ m := (Nat.pow_dvd_pow 2 hlarge).trans
      (hmp.symm ▸ dvd_mul_right (2 ^ a) (w.1 * p + w.2))
    rw [pow_succ', hmi] at hd
    have hs := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) hd
    have hi_dvd : 2 ^ k ∣ i := (Nat.dvd_add_iff_right hxM).mpr hs
    have hle := Nat.le_of_dvd (by omega : 0 < i) hi_dvd
    have hlt := k.lt_two_pow_self
    omega
  have ht : (i, 2 ^ a * w.2) ∈ s := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr hi, Finset.mem_image.mpr
      ⟨(a, w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, hw⟩, rfl⟩⟩
  obtain ⟨q, hq, hq₂, hqD, hmodq, hqbound⟩ := hblock x hx hC (i, 2 ^ a * w.2) ht
  have hwS : w.1 + w.2 ≤ S := Finset.le_sup (f := fun w => w.1 + w.2) hw
  have hscale : 2 ^ a * (w.1 + w.2) ≤ D :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hwS
  have hqvalue : 2 ^ a * (w.1 * q + w.2) < m := by
    calc
      2 ^ a * (w.1 * q + w.2) ≤ (q + 1) * (2 ^ a * (w.1 + w.2)) := by
        rw [← Nat.mul_left_comm (2 ^ a)]
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (q * w.2), Nat.zero_le w.1]
      _ ≤ (q + 1) * D := Nat.mul_le_mul_left _ hscale
      _ < x := hqbound
      _ ≤ m := by omega
  by_cases hwzero : w.1 = 0
  · exact (lt_irrefl m) (by simpa only [hmp, hwzero, zero_mul, zero_add] using hqvalue)
  have hmodm : m ≡ 2 ^ a * w.2 [MOD q] := by simpa only [hmi] using hmodq
  have hd : q ∣ 2 ^ a * (w.1 * p) := by
    apply Nat.add_modEq_left_iff.mp
    simpa only [hmp, Nat.mul_add, Nat.add_comm] using hmodm
  have hqwp : q ∣ w.1 * p := (hq.dvd_mul.mp hd).resolve_left fun h =>
    hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hqw : ¬ q ∣ w.1 := by
    intro hqw
    have hqle := Nat.le_of_dvd (Nat.pos_of_ne_zero hwzero) hqw
    have hwD : w.1 ≤ D := (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hscale)
    omega
  have hqp : q ∣ p := (hq.dvd_mul.mp hqwp).resolve_left hqw
  have hqeq : q = p := (Nat.dvd_prime_two_le hp hq.two_le).mp hqp
  rw [hqeq, ← hmp] at hqvalue
  exact lt_irrefl _ hqvalue

/-- The cototient of `2 ^ (a + 1) * u` when the remaining factor `u` is odd. -/
lemma cototient_two_pow_mul_odd (a u : ℕ) (hu : Odd u) :
    2 ^ (a + 1) * u - (2 ^ (a + 1) * u).totient = 2 ^ a * (2 * u - u.totient) := by
  have hcop : (2 : ℕ).Coprime u := Nat.coprime_two_left.mpr hu
  rw [Nat.totient_mul (hcop.pow_left (a + 1)), Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [Nat.reduceSub, mul_one, pow_succ, mul_assoc, ← Nat.mul_sub]

/-- The cototient is affine in the odd prime `p` when the cofactor `c` is fixed
and coprime to `p`. -/
lemma cototient_two_pow_mul_cofactor_prime (a c p : ℕ) (hc : Odd c)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hcp : c.Coprime p) :
    2 ^ (a + 1) * (c * p) - (2 ^ (a + 1) * (c * p)).totient =
      2 ^ a * ((2 * c - c.totient) * p + c.totient) := by
  rw [cototient_two_pow_mul_odd a (c * p) (hc.mul (hp.odd_of_ne_two hp₂)),
    Nat.totient_mul hcp, Nat.totient_prime hp]
  congr 1
  have hcphi : c.totient ≤ 2 * c := (Nat.totient_le c).trans (by omega)
  have hcp₁ : (2 * c - c.totient) * p + c.totient * p = 2 * (c * p) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hcphi, Nat.mul_assoc]
  have hcp₂ : c.totient * (p - 1) + c.totient = c.totient * p := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by have := hp.pos; omega]
  omega

/-- Every sufficiently long interval of starting positions contains a length `k`
block whose even numbers avoid powers of two and cototients of inputs whose odd
part is `c * p` for a prime `p` and a cofactor `c` from the fixed finite set `C`.
This allows the prime `p` to divide `c`. -/
theorem syndetic_avoid_bounded_cofactor_cototients (C : Finset ℕ) (k : ℕ) :
    ∃ B : ℕ, ∀ z : ℕ, ∃ x : ℕ, z ≤ x ∧ x ≤ z + B ∧
      ∀ m : ℕ, 2 * x + 2 ≤ m → m ≤ 2 * x + 2 * k → Even m →
        (∀ a : ℕ, m ≠ 2 ^ a) ∧
        ∀ a c p : ℕ, c ∈ C → Odd c → p.Prime → p ≠ 2 →
          2 ^ (a + 1) * (c * p) - (2 ^ (a + 1) * (c * p)).totient ≠ m := by
  let V := C.sup id
  let coprimeFamilies : Finset (ℕ × ℕ) := C.image fun c => (2 * c - c.totient, c.totient)
  let divisibleFamilies : Finset (ℕ × ℕ) := (C ×ˢ Finset.range (V + 1)).image fun w =>
    (0, 2 * (w.1 * w.2) - (w.1 * w.2).totient)
  let A := insert (0, 1) (coprimeFamilies ∪ divisibleFamilies)
  obtain ⟨B, hB⟩ := syndetic_avoid_affine_prime_families A k
  refine ⟨B, ?_⟩
  intro z
  obtain ⟨x, hzx, hxB, hx⟩ := hB z
  refine ⟨x, hzx, hxB, ?_⟩
  intro m hmlo hmhi hme
  have h := hx m hmlo hmhi hme
  constructor
  · intro a
    have hw : (0, 1) ∈ A := Finset.mem_insert_self _ _
    simpa using h a (0, 1) hw 2 Nat.prime_two
  intro a c p hc hodd hp hp₂ heq
  by_cases hcp : c.Coprime p
  · have hw : (2 * c - c.totient, c.totient) ∈ A := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    have hf : m = 2 ^ a * ((2 * c - c.totient) * p + c.totient) :=
      heq.symm.trans (cototient_two_pow_mul_cofactor_prime a c p hodd hp hp₂ hcp)
    exact h a (2 * c - c.totient, c.totient) hw p hp hf
  · have hpd : p ∣ c := by
      by_contra! hn
      exact hcp ((hp.coprime_iff_not_dvd.mpr hn).symm)
    have hpV : p ≤ V := (Nat.le_of_dvd hodd.pos hpd).trans (Finset.le_sup (f := id) hc)
    have hw : (0, 2 * (c * p) - (c * p).totient) ∈ A := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(c, p),
        Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (Nat.lt_succ_of_le hpV)⟩, rfl⟩
    have hf : m = 2 ^ a * (2 * (c * p) - (c * p).totient) :=
      heq.symm.trans (cototient_two_pow_mul_odd a (c * p) (hodd.mul (hp.odd_of_ne_two hp₂)))
    exact h a (0, 2 * (c * p) - (c * p).totient) hw p hp (by simpa using hf)

end BoundedCofactorCototients
