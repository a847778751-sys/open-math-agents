import OMAStatements.S_oeis_a107655

/-!
# A107655 implies infinitely many Pierpont primes

For a prime t, Fermat's little theorem makes n = (2^t − 2)/t integral.
The number 2^(2^t − 1) then solves the totient equation at this n, so
admissible exponents are unbounded. At large exponents a witness with at
most twelve divisors has 2, 4, 6, 8, or 12 divisors. The count 10 is
excluded by its prime-power factorizations and reduction modulo three.
Consequently every prime factor of a small-divisor witness has 3-smooth
predecessor. A finite set of these primes could give only bounded witnesses.
-/

namespace OMA.A107655

open Finset Nat
open scoped BigOperators

private theorem card_divisors_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem two_le_divisor_count {m : ℕ} (hm : 1 < m) : 2 ≤ m.divisors.card := by
  have mem : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.card_le_card mem
  simpa [show 1 ≠ m by omega] using h

private theorem prime_of_two_divisors {m : ℕ} (hm : m ≠ 0) (hc : m.divisors.card = 2) :
    m.Prime := by
  have hm1 : m ≠ 1 := by
    intro h
    subst m
    simp at hc
  rw [Nat.prime_def_lt]
  refine ⟨by omega, ?_⟩
  intro r hr hdiv
  have subset : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hm
    · exact Nat.mem_divisors_self _ hm
  have hlist : {1, m} = m.divisors :=
    Finset.eq_of_subset_of_card_le subset (by simp [hc, Ne.symm hm1])
  have hrD : r ∈ m.divisors := Nat.mem_divisors.mpr ⟨hdiv, hm⟩
  rw [← hlist, Finset.mem_insert, Finset.mem_singleton] at hrD
  exact hrD.resolve_right hr.ne

private theorem ten_pow_mod_three (n : ℕ) : 10 ^ n % 3 = 1 := by
  have h := (show (10 : ℕ) ≡ 1 [MOD 3] by decide).pow n
  simpa only [Nat.ModEq, one_pow, Nat.reduceMod] using h

private theorem prime_three_of_scaled_equation {q n : ℕ} (hq : q.Prime) {a : ℕ}
    (ha : a % 3 = 2) (h : a * (q - 1) = 10 ^ n) : q = 3 := by
  have hm : (a * (q - 1)) % 3 = 1 := by
    rw [h]
    exact ten_pow_mod_three n
  rw [Nat.mul_mod, ha] at hm
  have hqmod : q % 3 = 0 := by
    have htwo := hq.two_le
    omega
  exact ((hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hqmod)).resolve_left
    (by decide)).symm

private theorem no_ten_divisors {m n : ℕ} (hm : 1 < m) (hn : 7 ≤ n)
    (hf : m.totient = m.divisors.card ^ n) (hcount : m.divisors.card = 10) : False := by
  have hm0 : m ≠ 0 := by omega
  have hprod := Nat.card_divisors hm0
  rw [hcount] at hprod hf
  have h5 : 5 ∣ ∏ q ∈ m.primeFactors, (m.factorization q + 1) := by
    rw [← hprod]
    decide
  obtain ⟨p, hpF, hpd⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp h5
  have hp := Nat.prime_of_mem_primeFactors hpF
  let e := m.factorization p
  let r := m / p ^ e
  have hrec : p ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hc : (p ^ e).Coprime r := (Nat.coprime_ordCompl hp hm0).pow_left e
  have hd : e + 1 ∣ 10 := by
    rw [hprod]
    exact Finset.dvd_prod_of_mem _ hpF
  have heBound : e + 1 ≤ 10 := Nat.le_of_dvd (by decide) hd
  have he : e = 4 ∨ e = 9 := by
    change 5 ∣ e + 1 at hpd
    omega
  have hr0 : r ≠ 0 := by
    intro hr
    rw [← hrec, hr, mul_zero] at hm0
    exact hm0 rfl
  have hτ : 10 = (e + 1) * r.divisors.card := by
    rw [← hcount, ← hrec, hc.card_divisors_mul, card_divisors_prime_power hp]
  have hφ : 10 ^ n = p ^ (e - 1) * (p - 1) * r.totient := by
    rw [← hf, ← hrec, Nat.totient_mul hc, Nat.totient_prime_pow hp (by omega)]
  have hpφ : p ∣ 10 ^ n := by
    rw [hφ]
    rcases he with he | he <;> rw [he] <;> norm_num <;>
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _) _
  have hp10 := hp.dvd_of_dvd_pow hpφ
  have hps : p = 2 ∨ p = 5 := by
    rw [show (10 : ℕ) = 2 * 5 by decide] at hp10
    rcases hp.dvd_mul.mp hp10 with h | h
    · exact Or.inl (((Nat.prime_two.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one))
    · exact Or.inr (((Nat.prime_five.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one))
  have hlarge : 10 ^ 7 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  rcases he with he | he
  · have hrCard : r.divisors.card = 2 := by rw [he] at hτ; omega
    have hrp := prime_of_two_divisors hr0 hrCard
    rw [he, Nat.totient_prime hrp] at hφ
    rcases hps with rfl | rfl
    · norm_num at hφ
      have hr := prime_three_of_scaled_equation hrp (a := 8) (by decide) hφ.symm
      rw [hr] at hφ
      omega
    · norm_num at hφ
      have hr := prime_three_of_scaled_equation hrp (a := 500) (by decide) hφ.symm
      rw [hr] at hφ
      omega
  · have hrCard : r.divisors.card = 1 := by rw [he] at hτ; omega
    have hr := (Nat.divisors_card_eq_one_iff _).mp hrCard
    rw [he, hr] at hφ
    rcases hps with rfl | rfl <;> norm_num at hφ hlarge <;> omega

/-- A prime with a 3-smooth predecessor. -/
def Pierpont (q : ℕ) : Prop :=
  q.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ q - 1 → p = 2 ∨ p = 3

private theorem divisor_count_even {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hf : m.totient = m.divisors.card ^ n) : Even m.divisors.card := by
  have hm2 : 2 < m := by
    by_contra h
    have hm' : m = 2 := by omega
    subst m
    have ht : (2 : ℕ).divisors.card = 2 := by decide
    have hpow := Nat.le_pow (a := 2) hn
    rw [ht, show (2 : ℕ).totient = 1 by decide] at hf
    omega
  apply even_iff_two_dvd.mpr
  apply Nat.prime_two.dvd_of_dvd_pow (n := n)
  rw [← hf]
  exact even_iff_two_dvd.mp (Nat.totient_even hm2)

private theorem primeFactors_Pierpont {m n q : ℕ} (hm : 1 < m) (hn : 7 ≤ n)
    (hf : m.totient = m.divisors.card ^ n) (hc : m.divisors.card ≤ 12)
    (hq : q ∈ m.primeFactors) : Pierpont q := by
  have hqP := Nat.prime_of_mem_primeFactors hq
  refine ⟨hqP, ?_⟩
  intro p hp hpd
  have hφ : q - 1 ∣ m.totient := by
    rw [← Nat.totient_prime hqP]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  have hdiv := hp.dvd_of_dvd_pow (hf ▸ hpd.trans hφ)
  have he := divisor_count_even hm (by omega) hf
  have h2 := two_le_divisor_count hm
  have hne : m.divisors.card ≠ 10 := fun h => no_ten_divisors hm hn hf h
  have hd : m.divisors.card ∣ 24 := by
    rcases he with ⟨a, ha⟩
    have cases : m.divisors.card = 2 ∨ m.divisors.card = 4 ∨ m.divisors.card = 6 ∨
        m.divisors.card = 8 ∨ m.divisors.card = 12 := by omega
    rcases cases with h | h | h | h | h <;> rw [h] <;> decide
  have hp24 := hdiv.trans hd
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide] at hp24
  rcases hp.dvd_mul.mp hp24 with h | h
  · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow h)).resolve_left
      hp.ne_one)
  · exact Or.inr ((Nat.prime_three.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one)

private theorem square_le_two_pow_sub_two {p : ℕ} (hp : 5 ≤ p) : p ^ 2 ≤ 2 ^ p - 2 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ (2 : ℕ) p]
    have hpow : 2 ≤ 2 ^ p := (Nat.le_pow (a := 2) (by omega : 0 < p))
    have step : (p + 1)^2 ≤ 2 * p^2 + 2 := by nlinarith [sq_nonneg (p - 1 : ℤ)]
    omega

/-- Every sufficiently large prime parameter gives an explicit admissible exponent. -/
theorem large_admissible_exponent {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ n m : ℕ, p ≤ n ∧ 1 < m ∧ m.totient = m.divisors.card ^ n := by
  have hpow : 2 ≤ 2 ^ p := Nat.le_pow (by omega : 0 < p)
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ 2 ^ p - 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hpow, Nat.cast_pow, ZMod.pow_card, sub_self]
  let n := (2 ^ p - 2) / p
  have hn : p * n = 2 ^ p - 2 := Nat.mul_div_cancel' hd
  have hpn : p ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := p) ?_ hp.pos
    rw [hn, ← pow_two]
    exact square_le_two_pow_sub_two hp5
  let e := 2 ^ p - 1
  let m := 2 ^ e
  refine ⟨n, m, hpn, ?_, ?_⟩
  · exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_pow (by dsimp [e]; omega))
  · change (2 ^ e).totient = (2 ^ e).divisors.card ^ n
    rw [Nat.totient_prime_pow Nat.prime_two (by dsimp [e]; omega),
      card_divisors_prime_power Nat.prime_two]
    norm_num
    have ha : e + 1 = 2 ^ p := by dsimp [e]; omega
    rw [ha, ← pow_mul, hn]
    congr 1

/-- If the exact A107655 conjecture holds, then there are infinitely many Pierpont primes. -/
theorem infinite_Pierpont_of_A107655 (h : type_of% @OMA.S_oeis_a107655.main) :
    {q : ℕ | Pierpont q}.Infinite := by
  classical
  by_contra! hfinite
  let S := hfinite.toFinset
  let B := ∏ q ∈ S, q ^ 11
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max 7 (B + 1))
  obtain ⟨n, m, hpn, hm, htest⟩ := large_admissible_exponent hprime (by omega)
  have hn : 7 ≤ n := by omega
  obtain ⟨v, hv, hphi, hbound⟩ :
      ∃ v : ℕ, 1 < v ∧ v.totient = v.divisors.card ^ n ∧ v.divisors.card ≤ 12 := by
    let hExists : ∃ k : ℕ, 1 < k ∧ k.totient = k.divisors.card ^ n := ⟨m, hm, htest⟩
    have hspec : 1 < OMA.S_oeis_a107655.a n ∧
        (OMA.S_oeis_a107655.a n).totient = (OMA.S_oeis_a107655.a n).divisors.card ^ n := by
      rw [OMA.S_oeis_a107655.a, dif_pos hExists]
      exact Nat.find_spec hExists
    exact ⟨_, hspec.1, hspec.2, h n (by omega)⟩
  have subset : v.primeFactors ⊆ S := fun q hq =>
    hfinite.mem_toFinset.mpr (primeFactors_Pierpont hv hn hphi hbound hq)
  have hle : v ≤ B := calc
    v = ∏ q ∈ v.primeFactors, q ^ v.factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ ≤ ∏ q ∈ v.primeFactors, q ^ 11 := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      have hd : v.factorization q + 1 ∣ v.divisors.card := by
        rw [Nat.card_divisors (by omega)]
        exact Finset.dvd_prod_of_mem _ hq
      have h2 := two_le_divisor_count hv
      have he := Nat.le_of_dvd (by omega : 0 < v.divisors.card) hd
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (by omega)
    _ ≤ B := Finset.prod_le_prod_of_subset_of_one_le' subset (fun q hq _ =>
      Nat.one_le_pow _ q (hfinite.mem_toFinset.mp hq).1.pos)
  have h2 : 2 ^ n ≤ v.divisors.card ^ n := Nat.pow_le_pow_left (two_le_divisor_count hv) n
  have hpow : n < 2 ^ n := Nat.lt_two_pow_self
  have htot := Nat.totient_le v
  omega

/-- The same consequence with the usual explicit form of a Pierpont prime. -/
theorem infinite_explicit_Pierpont_of_A107655 (h : type_of% @OMA.S_oeis_a107655.main) :
    {q : ℕ | q.Prime ∧ ∃ a b : ℕ, q = 2 ^ a * 3 ^ b + 1}.Infinite := by
  apply (infinite_Pierpont_of_A107655 h).mono
  intro q hq
  have hq' : Pierpont q := hq
  refine ⟨hq'.1, ?_⟩
  let d := q - 1
  have hq2 := hq'.1.two_le
  have hsub : d.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have cases := hq'.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using cases
  have hprod : (∏ p ∈ d.primeFactors, p ^ d.factorization p) =
      ∏ p ∈ ({2, 3} : Finset ℕ), p ^ d.factorization p := by
    apply Finset.prod_subset hsub
    intro p _ hp
    have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
      simpa only [Nat.support_factorization] using hp)
    simp [hz]
  refine ⟨d.factorization 2, d.factorization 3, ?_⟩
  calc
    q = d + 1 := by dsimp [d]; omega
    _ = (∏ p ∈ d.primeFactors, p ^ d.factorization p) + 1 := by
      exact congrArg (· + 1) (Nat.prod_primeFactors_pow_factorization (by dsimp [d]; omega))
    _ = _ := by rw [hprod]; simp
end OMA.A107655




