import Mathlib

/-!
# Bounds for remainder descents at consecutive primes

MathOverflow 392985 asks about decreases of `(p_i - 1) mod q^m` as `i` increases.
We count decreases at finitely many digit positions. The upper bound separates
small powers of `q` from the remaining powers, where quotient differences
telescope. The digit-sum identity gives an exact count in every base at least two.

https://mathoverflow.net/questions/392985
-/

namespace PrimeRemainderDescents

open Finset Nat
open scoped BigOperators

/-- Count strict drops in remainder modulo `q^j` for `1 ≤ j ≤ L` along the
first `n` steps of the sequence `a`. -/
def total (a : ℕ → ℕ) (q n L : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ Ico 1 (L + 1),
    if a (i + 1) % (q ^ j) < a i % (q ^ j) then 1 else 0

private lemma remainder_drop_le_quotient_difference {a b d : ℕ} (hab : a ≤ b) :
    (if b % d < a % d then 1 else 0) ≤ b / d - a / d := by
  split_ifs with h
  · have hdiv := Nat.div_le_div_right (c := d) hab
    have hne : b / d ≠ a / d := by
      intro he
      have ha := Nat.mod_add_div a d
      have hb := Nat.mod_add_div b d
      rw [he] at hb
      omega
    omega
  · simp

private lemma sum_quotient_differences {a : ℕ → ℕ} (ha : Monotone a) (d n : ℕ) :
    (∑ i ∈ range n, (a (i + 1) / d - a i / d)) + a 0 / d = a n / d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rw [Nat.add_right_comm, ih]
    exact Nat.add_sub_of_le (Nat.div_le_div_right (ha (Nat.le_succ n)))

private lemma one_exponent_bound {a : ℕ → ℕ} (ha : Monotone a) (d n : ℕ) :
    (∑ i ∈ range n, if a (i + 1) % d < a i % d then 1 else 0) ≤ a n / d := by
  calc
    _ ≤ ∑ i ∈ range n, (a (i + 1) / d - a i / d) :=
      sum_le_sum (fun i _ => remainder_drop_le_quotient_difference (ha (Nat.le_succ i)))
    _ ≤ _ := (Nat.le_add_right _ _).trans_eq (sum_quotient_differences ha d n)

private lemma one_exponent_trivial (a : ℕ → ℕ) (d n : ℕ) :
    (∑ i ∈ range n, if a (i + 1) % d < a i % d then 1 else 0) ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, (1 : ℕ) := sum_le_sum (fun i _ => by split_ifs <;> simp)
    _ = n := by simp

private lemma geometric_quotient_bound {q : ℕ} (hq : 2 ≤ q) (A r : ℕ) :
    (∑ j ∈ range r, A / q ^ (j + 1)) ≤ A := by
  induction r generalizing A with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    have heq : (∑ j ∈ range r, A / q ^ (j + 1 + 1)) =
        ∑ j ∈ range r, (A / q) / q ^ (j + 1) := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have htail : (∑ j ∈ range r, A / q ^ (j + 1 + 1)) ≤ A / q := by
      rw [heq]
      exact ih (A / q)
    simp only [zero_add, pow_one]
    calc
      (∑ j ∈ range r, A / q ^ (j + 1 + 1)) + A / q ≤ A / q + A / q :=
        Nat.add_le_add_right htail _
      _ ≤ A := by
        rw [← two_mul]
        exact (Nat.mul_le_mul_right _ hq).trans (Nat.mul_div_le _ _)

/-- Up to exponent `K`, count at most one drop per step and per exponent.
The contribution from larger exponents is at most `a n / q^K`. -/
theorem upper_bound {a : ℕ → ℕ} (ha : Monotone a) {q : ℕ} (hq : 2 ≤ q)
    (n L K : ℕ) : total a q n L ≤ n * K + a n / q ^ K := by
  classical
  let D (j : ℕ) := ∑ i ∈ range n, if a (i + 1) % q ^ (j + 1) < a i % q ^ (j + 1) then 1 else 0
  have htotal : total a q n L = ∑ j ∈ range L, D j := by
    unfold total
    rw [Finset.sum_comm, ← Finset.sum_Ico_add' _ 0 L 1, Ico_zero_eq_range]
  have hshort (u : ℕ) : (∑ j ∈ range u, D j) ≤ u * n := by
    calc
      _ ≤ ∑ _j ∈ range u, n := sum_le_sum (fun j _ => one_exponent_trivial a (q ^ (j + 1)) n)
      _ = u * n := by simp
  rw [htotal]
  rcases le_or_gt L K with h | h
  · calc
      _ ≤ L * n := hshort L
      _ ≤ K * n := Nat.mul_le_mul_right n h
      _ = n * K := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _
  let R := L - K
  have hLR : L = K + R := by dsimp [R]; omega
  rw [hLR, Finset.sum_range_add]
  have hlarge : (∑ j ∈ range R, D (K + j)) ≤ a n / q ^ K := by
    calc
      _ ≤ ∑ j ∈ range R, a n / q ^ (K + j + 1) := sum_le_sum (fun j _ => one_exponent_bound ha _ n)
      _ = ∑ j ∈ range R, (a n / q ^ K) / q ^ (j + 1) := by
        apply sum_congr rfl
        intro j _
        rw [Nat.add_assoc, pow_add, Nat.div_div_eq_div_mul]
      _ ≤ _ := geometric_quotient_bound hq _ _
  simpa only [Nat.mul_comm K n] using Nat.add_le_add (hshort K) hlarge

/-- Use the primes in increasing order, subtracting one from each prime. -/
noncomputable def primeMinusOne (i : ℕ) : ℕ := Nat.nth Nat.Prime i - 1

private lemma primeMinusOne_strictMono : StrictMono primeMinusOne := by
  intro i j hij
  have h : Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
    Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime hij
  have hp : 2 ≤ Nat.nth Nat.Prime i :=
    (Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime i).two_le
  unfold primeMinusOne
  omega

private lemma primeMinusOne_le_double {x : ℕ} (hx : 0 < x) :
    primeMinusOne (Nat.primeCounting x) ≤ 2 * x := by
  obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x hx.ne'
  have hcount : Nat.primeCounting x ≤ Nat.count Nat.Prime p :=
    Nat.count_monotone _ (by omega : x + 1 ≤ p)
  have h : Nat.nth Nat.Prime (Nat.primeCounting x) ≤ p :=
    (Nat.nth_monotone (p := Nat.Prime) Nat.infinite_setOfPred_prime hcount).trans_eq (Nat.nth_count hp)
  exact (Nat.sub_le _ _).trans (h.trans hp2)

/-- At an integer cutoff `x ≥ 2`, this is an explicit bound for the prime
remainder descents. `L` may be any cutoff on the exponents being counted. -/
theorem prime_upper_bound {q x : ℕ} (hq : 2 ≤ q) (hx : 2 ≤ x) (L : ℕ) :
    total primeMinusOne q (Nat.primeCounting x) L ≤
      Nat.primeCounting x * Nat.clog q (Nat.log 2 x) + 2 * x / Nat.log 2 x := by
  let K := Nat.clog q (Nat.log 2 x)
  have hnext := primeMinusOne_le_double (by omega : 0 < x)
  have hlogpow : Nat.log 2 x ≤ q ^ K := Nat.le_pow_clog (by omega : 1 < q) _
  have hlog0 : 0 < Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by simpa using hx)
  have hquot : primeMinusOne (Nat.primeCounting x) / q ^ K ≤ 2 * x / Nat.log 2 x :=
    Nat.div_le_div hnext hlogpow hlog0.ne'
  exact (upper_bound primeMinusOne_strictMono.monotone hq _ L K).trans (Nat.add_le_add_left hquot _)

private lemma division_carry {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    (if b % d < a % d then 1 else 0) + a / d + (b - a) / d = b / d := by
  let c := b - a
  have he : a + c = b := Nat.add_sub_of_le hab
  have hmod : b % d = (a % d + c % d) % d := by rw [← he, Nat.add_mod]
  have hrem₁ := Nat.mod_lt a hd
  have hrem₂ := Nat.mod_lt c hd
  change (if b % d < a % d then 1 else 0) + a / d + c / d = b / d
  by_cases hcarry : d ≤ a % d + c % d
  · have hrem : a % d + c % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt hrem] at hmod
    rw [if_pos (by omega)]
    have hdiv := Nat.add_div_eq_of_le_mod_add_mod hcarry hd
    rw [he] at hdiv
    omega
  · have hlt : a % d + c % d < d := by omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [if_neg (by omega)]
    have hdiv := Nat.add_div_eq_of_add_mod_lt hlt
    rw [he] at hdiv
    omega

private lemma floor_sum_digit_balance {q x L : ℕ} (hq : 2 ≤ q) (hL : Nat.log q x ≤ L) :
    (q - 1) * (∑ j ∈ Ico 1 (L + 1), x / q ^ j) + (q.digits x).sum = x := by
  have shorten (m : ℕ) (hm : Nat.log q x ≤ m) :
      (∑ i ∈ range (Nat.log q x), x / q ^ (i + 1)) = ∑ i ∈ range m, x / q ^ (i + 1) := by
    apply sum_subset (range_mono hm)
    intro i _ hi
    have hle : Nat.log q x ≤ i := by simpa only [mem_range, not_lt] using hi
    apply Nat.div_eq_of_lt
    exact (Nat.lt_pow_succ_log_self (by omega : 1 < q) x).trans_le
      (Nat.pow_le_pow_right (by omega : 0 < q) (by omega))
  have heq : (∑ j ∈ Ico 1 (L + 1), x / q ^ j) =
      ∑ i ∈ range (Nat.log q x).succ, x / q ^ i.succ := by
    rw [sum_Ico_eq_sum_range, show L + 1 - 1 = L by omega]
    simpa only [Nat.add_comm 1, Nat.succ_eq_add_one] using
      (shorten L hL).symm.trans (shorten (Nat.log q x).succ (by omega))
  rw [heq, Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits]
  have hsum := Nat.sum_le_ofDigits (q.digits x) (by omega : 1 ≤ q)
  rw [Nat.ofDigits_digits] at hsum
  exact Nat.sub_add_cancel hsum

private lemma digit_balance_step {q a b L : ℕ} (hq : 2 ≤ q) (hab : a ≤ b)
    (hcut : Nat.log q b < L + 1) :
    (q - 1) * (∑ j ∈ Ico 1 (L + 1), if b % q ^ j < a % q ^ j then 1 else 0) +
      (q.digits b).sum = (q.digits a).sum + (q.digits (b - a)).sum := by
  let sums := fun x : ℕ => ∑ j ∈ Ico 1 (L + 1), x / q ^ j
  have hbal : (∑ j ∈ Ico 1 (L + 1), if b % q ^ j < a % q ^ j then 1 else 0) +
      sums a + sums (b - a) = sums b := by
    unfold sums
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => division_carry hab (pow_pos (by omega) _))
  have hLb : Nat.log q b ≤ L := by omega
  have ha : (q - 1) * sums a + (q.digits a).sum = a :=
    floor_sum_digit_balance hq ((Nat.log_mono_right hab).trans hLb)
  have hb : (q - 1) * sums b + (q.digits b).sum = b := floor_sum_digit_balance hq hLb
  have hc : (q - 1) * sums (b - a) + (q.digits (b - a)).sum = b - a :=
    floor_sum_digit_balance hq ((Nat.log_mono_right (Nat.sub_le b a)).trans hLb)
  have hm := congrArg (fun t : ℕ => (q - 1) * t) hbal
  simp only [Nat.mul_add] at hm
  omega

/-- The cumulative descent count is determined by the digit sums of the gaps
and the digit sums of the two endpoints, in any base at least two. -/
theorem digit_sum_identity_of_two_le {a : ℕ → ℕ} (ha : Monotone a) {q : ℕ} (hq : 2 ≤ q)
    (n L : ℕ) (hcut : Nat.log q (a n) < L + 1) :
    (q - 1) * total a q n L + (q.digits (a n)).sum =
      (q.digits (a 0)).sum + ∑ i ∈ range n, (q.digits (a (i + 1) - a i)).sum := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hd := digit_balance_step hq (ha (Nat.le_succ n)) hcut
    have hprev := ih ((Nat.log_mono_right (ha (Nat.le_succ n))).trans_lt hcut)
    rw [total, sum_range_succ, Nat.mul_add, sum_range_succ]
    simp only [total, Nat.succ_eq_add_one] at *
    omega

/-- The base-prime specialization of the digit-sum identity. -/
theorem digit_sum_identity {a : ℕ → ℕ} (ha : Monotone a) {q : ℕ} (hq : q.Prime)
    (n L : ℕ) (hcut : Nat.log q (a n) < L + 1) :
    (q - 1) * total a q n L + (q.digits (a n)).sum =
      (q.digits (a 0)).sum + ∑ i ∈ range n, (q.digits (a (i + 1) - a i)).sum :=
  digit_sum_identity_of_two_le ha hq.two_le n L hcut

/-- All cutoffs large enough to include the possible carries give the same count. -/
theorem cutoff_stable_of_two_le {a : ℕ → ℕ} (ha : Monotone a) {q n L M : ℕ} (hq : 2 ≤ q)
    (hL : Nat.log q (a n) < L + 1) (hM : Nat.log q (a n) < M + 1) :
    total a q n L = total a q n M := by
  have hLsum := digit_sum_identity_of_two_le ha hq n L hL
  have hMsum := digit_sum_identity_of_two_le ha hq n M hM
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
  omega

/-- The base-prime specialization of cutoff stability. -/
theorem cutoff_stable {a : ℕ → ℕ} (ha : Monotone a) {q n L M : ℕ} (hq : q.Prime)
    (hL : Nat.log q (a n) < L + 1) (hM : Nat.log q (a n) < M + 1) :
    total a q n L = total a q n M := cutoff_stable_of_two_le ha hq.two_le hL hM

private lemma digit_sum_positive (q : ℕ) {x : ℕ} (hx : 0 < x) : 1 ≤ (q.digits x).sum := by
  let h : q.digits x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hlast := Nat.getLast_digit_ne_zero q hx.ne'
  exact (Nat.pos_of_ne_zero hlast).trans_le (List.le_sum_of_mem (List.getLast_mem h))

/-- Each prime gap contributes a positive digit sum, giving an explicit lower
bound up to the digit sum of the final prime minus one. -/
theorem prime_lower_bound {q x L : ℕ} (hq : q.Prime)
    (hcut : Nat.log q (primeMinusOne (Nat.primeCounting x)) < L + 1) :
    Nat.primeCounting x + 1 ≤ (q - 1) * total primeMinusOne q (Nat.primeCounting x) L +
      (q.digits (primeMinusOne (Nat.primeCounting x))).sum := by
  rw [digit_sum_identity primeMinusOne_strictMono.monotone hq _ L hcut]
  have hstart : (q.digits (primeMinusOne 0)).sum = 1 := by
    have hp0 : primeMinusOne 0 = 1 := by norm_num [primeMinusOne]
    rw [hp0, Nat.digits_of_lt q 1 (by decide) hq.one_lt]
    simp
  rw [hstart, Nat.add_comm (Nat.primeCounting x)]
  apply Nat.add_le_add_left
  calc
    Nat.primeCounting x = ∑ _i ∈ range (Nat.primeCounting x), (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => digit_sum_positive q
      (Nat.sub_pos_of_lt (primeMinusOne_strictMono (Nat.lt_succ_self i))))

/-- The endpoint digit sum in `prime_lower_bound` can be replaced by a bound
depending only on `q` and `x`. -/
theorem prime_lower_bound_logarithmic {q x L : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hcut : Nat.log q (primeMinusOne (Nat.primeCounting x)) < L + 1) :
    Nat.primeCounting x + 1 ≤
      (q - 1) * (total primeMinusOne q (Nat.primeCounting x) L + (Nat.log q (2 * x) + 1)) := by
  let A := primeMinusOne (Nat.primeCounting x)
  have hA : A ≤ 2 * x := primeMinusOne_le_double hx
  have hlen : (q.digits A).length ≤ Nat.log q (2 * x) + 1 := by
    by_cases hzero : A = 0
    · simp [hzero]
    · rw [Nat.length_digits q A hq.one_lt hzero]
      exact Nat.add_le_add_right (Nat.log_mono_right hA) 1
  have hdigitSum : (q.digits A).sum ≤ (q - 1) * (Nat.log q (2 * x) + 1) := by
    calc
      (q.digits A).sum ≤ (q - 1) * (q.digits A).length := by
        simpa [nsmul_eq_mul, mul_comm] using
          List.sum_le_card_nsmul (q.digits A) (q - 1)
            (fun d hd => by have := Nat.digits_lt_base hq.one_lt hd; omega)
      _ ≤ _ := Nat.mul_le_mul_left (q - 1) hlen
  rw [Nat.mul_add]
  exact (prime_lower_bound hq hcut).trans (Nat.add_le_add_left hdigitSum _)

end PrimeRemainderDescents
