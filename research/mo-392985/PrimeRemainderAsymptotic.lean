import PrimeRemainderDescents
import PrimeRemainderDigitVariance
import TotientFourthMoment

/-!
# From a uniform prime-pair upper bound to the prime remainder asymptotic

MathOverflow 392985 asks for the behavior at a fixed prime base. The prime-pair
upper bound is the classical input from the upper-bound sieve.
-/

namespace PrimeRemainderDescents

open Filter Finset
open scoped BigOperators Topology

/-- The number of prime starts at most x for a prime pair with positive difference d. -/
def primePairMultiplicity (x d : ℕ) : ℕ :=
  ((range (x + 1)).filter (fun p ↦ p.Prime ∧ (p + d).Prime)).card

/-- The weight used for the elementary upper bound on the prime-pair singular series. -/
noncomputable def totientWeight (d : ℕ) : ℝ :=
  ((d : ℝ) / Nat.totient d) ^ 2

/-- This uniform prime-pair upper bound follows from Selberg's upper-bound sieve. -/
def UniformPrimePairBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ x →
    (primePairMultiplicity x d : ℝ) ≤ (C * x / (Real.log x)^2) * totientWeight d

/-- A uniform prime-pair upper bound restricted to even differences. -/
def UniformEvenPrimePairBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ x → Even d →
    (primePairMultiplicity x d : ℝ) ≤ (C * x / (Real.log x)^2) * totientWeight d

/-- The second moment of the elementary upper bound on the singular series. -/
def TotientWeightMoment : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ H : ℕ, (∑ d ∈ range H, (totientWeight d)^2) ≤ A * H

/-- The gaps in the sequence of all primes, indexed from 0. -/
noncomputable def primeGap (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i

/-- The complete count obtained by counting every possible power of the base. -/
noncomputable def primeDescents (q x : ℕ) : ℕ :=
  total primeMinusOne q (Nat.primeCounting x)
    (Nat.log q (primeMinusOne (Nat.primeCounting x)))

private theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime

private theorem nth_prime_isPrime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime i

private theorem primeNext_le_double {x : ℕ} (hx : 0 < x) :
    Nat.nth Nat.Prime (Nat.primeCounting x) ≤ 2 * x := by
  obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x hx.ne'
  have hcount : Nat.primeCounting x ≤ Nat.count Nat.Prime p :=
    Nat.count_monotone _ (by omega : x + 1 ≤ p)
  have h : Nat.nth Nat.Prime (Nat.primeCounting x) ≤ p :=
    (nth_prime_strictMono.monotone hcount).trans_eq (Nat.nth_count hp)
  exact h.trans hp2

private theorem primeGap_pos (i : ℕ) : 0 < primeGap i :=
  Nat.sub_pos_of_lt (nth_prime_strictMono (Nat.lt_succ_self i))

private theorem prime_gap_first_moment {x : ℕ} (hx : 0 < x) :
    (∑ i ∈ range (Nat.primeCounting x), (primeGap i : ℝ)) ≤ 2 * x := by
  have htelescope (n : ℕ) :
      (∑ i ∈ range n, primeGap i) + Nat.nth Nat.Prime 0 = Nat.nth Nat.Prime n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_right_comm, ih]
      exact Nat.add_sub_of_le (nth_prime_strictMono.monotone (Nat.le_succ n))
  have h := (Nat.le_add_right _ _).trans ((htelescope (Nat.primeCounting x)).le.trans
    (primeNext_le_double hx))
  exact_mod_cast h

private theorem primeGap_le_primePairs (x d : ℕ) :
    gapMultiplicity primeGap (Nat.primeCounting x) d ≤ primePairMultiplicity x d := by
  unfold gapMultiplicity primePairMultiplicity
  refine card_le_card_of_injOn (Nat.nth Nat.Prime) ?_ nth_prime_strictMono.injective.injOn
  intro i hi
  change i ∈ (range (Nat.primeCounting x)).filter (fun i ↦ primeGap i = d) at hi
  have hi' := mem_filter.mp hi
  have hgap : Nat.nth Nat.Prime i + d = Nat.nth Nat.Prime (i + 1) := by
    rw [← hi'.2, primeGap, Nat.add_sub_of_le (nth_prime_strictMono.monotone (Nat.le_succ i))]
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (p := Nat.Prime) (mem_range.mp hi'.1)),
    nth_prime_isPrime _, hgap ▸ nth_prime_isPrime _⟩

private theorem prime_gap_multiplicity_bound {x : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ d : ℕ, 0 < d → d ≤ x →
      (primePairMultiplicity x d : ℝ) ≤ C * totientWeight d) :
    ∀ d ≤ x, (gapMultiplicity primeGap (Nat.primeCounting x) d : ℝ) ≤
      C * totientWeight d := by
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    have hz : gapMultiplicity primeGap (Nat.primeCounting x) 0 = 0 := by
      unfold gapMultiplicity
      rw [card_eq_zero]
      exact filter_eq_empty_iff.mpr (fun i _ ↦ (primeGap_pos i).ne')
    rw [hz, Nat.cast_zero]
    exact mul_nonneg hC (sq_nonneg _)
  · exact (Nat.cast_le.mpr (primeGap_le_primePairs x d)).trans (hs d (Nat.pos_of_ne_zero hd0) hd)

private theorem prime_digit_identity {q : ℕ} (hq : 1 < q) (x : ℕ) :
    ((q : ℝ) - 1) * primeDescents q x +
        ((q.digits (primeMinusOne (Nat.primeCounting x))).sum : ℝ) =
      1 + ∑ i ∈ range (Nat.primeCounting x), ((q.digits (primeGap i)).sum : ℝ) := by
  have hmono : Monotone primeMinusOne := fun _ _ hij ↦
    Nat.sub_le_sub_right (nth_prime_strictMono.monotone hij) 1
  have hident := digit_sum_identity_of_two_le hmono hq (Nat.primeCounting x)
    (Nat.log q (primeMinusOne (Nat.primeCounting x))) (Nat.lt_succ_self _)
  change (q - 1) * primeDescents q x + (q.digits (primeMinusOne (Nat.primeCounting x))).sum =
    (q.digits (primeMinusOne 0)).sum +
      ∑ i ∈ range (Nat.primeCounting x), (q.digits (primeMinusOne (i + 1) - primeMinusOne i)).sum
      at hident
  have hgap (i : ℕ) : primeMinusOne (i + 1) - primeMinusOne i = primeGap i := by
    have hleft := (nth_prime_isPrime i).two_le
    have hright := (nth_prime_isPrime (i + 1)).two_le
    unfold primeMinusOne primeGap
    omega
  simp_rw [hgap] at hident
  have hp0 : primeMinusOne 0 = 1 := by norm_num [primeMinusOne]
  rw [hp0, Nat.digits_of_lt q 1 (by decide) hq] at hident
  simp only [List.sum_singleton] at hident
  have hreal := congrArg (fun n : ℕ ↦ (n : ℝ)) hident
  push_cast [Nat.cast_sub hq.le] at hreal
  simpa only [Nat.cast_list_sum] using hreal

private theorem log_scale_bound :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / Real.log x ≤ (2 / Real.log 2) * Nat.primeCounting x := by
  have hlo := Real.log_pos one_lt_two
  have ho := Asymptotics.IsLittleO.bound Real.isLittleO_log_id_atTop (show 0 < Real.log 2 / 4 by positivity)
  have ht : Tendsto (fun x : ℕ ↦ (x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ho, eventually_ge_atTop (2 : ℕ)] with x h hx
  have hxreal : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlogx1 : 0 ≤ Real.log ((x : ℝ) + 1) := Real.log_nonneg (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hlogx1,
    abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) + 1)] at h
  have haux : Real.log ((x : ℝ) + 1) ≤ Real.log 2 / 2 * x := by
    refine h.trans ?_
    exact (show Real.log 2 / 4 * ((x : ℝ) + 1) ≤ Real.log 2 / 4 * (2 * x)
      from mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (by ring)
  have hCheb := Chebyshev.pi_ge x
  have hweak := div_le_div_of_nonneg_right
    (show Real.log 2 / 2 * x ≤ x * Real.log 2 - Real.log ((x : ℝ) + 1) by linarith) hlogx.le
  have hmul := mul_le_mul_of_nonneg_left (hweak.trans hCheb) (show 0 ≤ 2 / Real.log 2 by positivity)
  calc
    _ = 2 / Real.log 2 * (Real.log 2 / 2 * x / Real.log x) := by
      field_simp [hlo.ne']
    _ ≤ _ := hmul

private theorem clog_scale_bounds {q H : ℕ} (hq : 1 < q) (hH : 0 < H) :
    q ^ Nat.clog q H ≤ q * H ∧
      Real.logb q H ≤ (Nat.clog q H : ℝ) ∧ (Nat.clog q H : ℝ) ≤ 1 + Real.logb q H := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
  have hup : q ^ Nat.clog q H ≤ q * H := by
    cases h : Nat.clog q H with
    | zero =>
      simpa only [pow_zero] using
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hH.ne') : 1 ≤ q * H)
    | succ L =>
      have hprev : q ^ L < H := (Nat.lt_clog_iff_pow_lt hq).mp (by omega)
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hprev.le
  have hlower : (H : ℝ) ≤ (q : ℝ) ^ Nat.clog q H := by exact_mod_cast Nat.le_pow_clog hq H
  have hupper : (q : ℝ) ^ Nat.clog q H ≤ (q : ℝ) * H := by exact_mod_cast hup
  have hlo := Real.logb_le_logb_of_le hqreal hHreal hlower
  have hhi := Real.logb_le_logb_of_le hqreal (by positivity) hupper
  rw [Real.logb_pow, Real.logb_self_eq_one hqreal, mul_one] at hlo hhi
  rw [Real.logb_mul (by positivity) hHreal.ne', Real.logb_self_eq_one hqreal] at hhi
  exact ⟨hup, hlo, hhi⟩

private noncomputable def gapCutoff (K : ℝ) (x : ℕ) : ℕ :=
  ⌈K * Real.log x⌉₊

private theorem gap_cutoff_bounds {K : ℝ} {q x : ℕ} (hq : 1 < q) (hK : 1 ≤ K)
    (hx : 1 ≤ Real.log x) :
    0 < gapCutoff K x ∧
    K * Real.log x ≤ (gapCutoff K x : ℝ) ∧
    (gapCutoff K x : ℝ) ≤ (K + 1) * Real.log x ∧
    Real.logb q (Real.log x) ≤ (Nat.clog q (gapCutoff K x) : ℝ) ∧
    (Nat.clog q (gapCutoff K x) : ℝ) ≤
      Real.logb q (Real.log x) + (1 + Real.logb q (K + 1)) := by
  let H := gapCutoff K x
  have hKx : 0 < K * Real.log x := by positivity
  have hH : 0 < H := Nat.one_le_ceil_iff.mpr hKx
  have hlo : K * Real.log x ≤ (H : ℝ) := Nat.le_ceil _
  have hhi : (H : ℝ) ≤ (K + 1) * Real.log x := by
    exact (Nat.ceil_lt_add_one hKx.le).le.trans (by linarith)
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨_, hlow, hhigh⟩ := clog_scale_bounds hq hH
  have hloLog := Real.logb_le_logb_of_le hqreal (show 0 < Real.log x by linarith)
    ((show Real.log x ≤ K * Real.log x by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ Real.log x)).trans hlo)
  have hhiLog := Real.logb_le_logb_of_le hqreal hHreal hhi
  rw [Real.logb_mul (by positivity) (by positivity)] at hhiLog
  exact ⟨hH, hlo, hhi, hloLog.trans hlow, by linarith⟩

private theorem prime_descent_abs_error {q x L : ℕ} (hq : 1 < q) (U : ℝ) :
    |((q : ℝ) - 1) * primeDescents q x -
        Nat.primeCounting x * ((q - 1) / 2) * U| ≤
      (∑ i ∈ range (Nat.primeCounting x), digitDeviation q L (primeGap i)) +
      Nat.primeCounting x * ((q - 1) / 2) * |(L : ℝ) - U| +
      (1 + ((q.digits (primeMinusOne (Nat.primeCounting x))).sum : ℝ)) := by
  let N := Nat.primeCounting x
  let μ : ℝ := (q - 1) / 2
  let D (i : ℕ) : ℝ := ((q.digits (primeGap i)).sum : ℝ) - μ * L
  let B : ℝ := (q.digits (primeMinusOne N)).sum
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hrewrite : ((q : ℝ) - 1) * primeDescents q x - N * μ * U =
      (∑ i ∈ range N, D i) + N * μ * ((L : ℝ) - U) + (1 - B) := by
    have hid := prime_digit_identity hq x
    dsimp [D, B, N]
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith only [hid]
  change |((q : ℝ) - 1) * primeDescents q x - N * μ * U| ≤ _
  rw [hrewrite]
  have hsum : |∑ i ∈ range N, D i| ≤ ∑ i ∈ range N, digitDeviation q L (primeGap i) :=
    abs_sum_le_sum_abs _ _
  have hlo : |1 - B| ≤ (1 : ℝ) + B := by
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ |(∑ i ∈ range N, D i) + N * μ * ((L : ℝ) - U)| + |1 - B| := abs_add_le _ _
    _ ≤ (|(∑ i ∈ range N, D i)| + |N * μ * ((L : ℝ) - U)|) + |1 - B| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hμ)]
      exact add_le_add (add_le_add hsum le_rfl) hlo

private theorem short_gap_bound_at_scale {q n H L : ℕ} (hq : 1 < q) {U A B : ℝ}
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : (L : ℝ) ≤ 2 * U)
    (hcoverage : H ≤ q ^ L) (hlength : q ^ L ≤ q * H)
    (g : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ d < H, (gapMultiplicity g n d : ℝ) ≤ B * w d)
    (hmoment : (∑ d ∈ range H, (w d)^2) ≤ A * H) :
    (∑ i ∈ (range n).filter (fun i ↦ g i < H), digitDeviation q L (g i)) ≤
      B * H * √(A * (q : ℝ)^3) * √U := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hpow : (q : ℝ)^L ≤ (q : ℝ) * H := by exact_mod_cast hlength
  have hvar : (q : ℝ)^L * L * ((q : ℝ)^2 - 1) / 12 ≤ (q : ℝ)^3 * H * U := by
    have hcoeff : ((q : ℝ)^2 - 1) / 12 ≤ (q : ℝ)^2 / 2 := by nlinarith
    have hcoeff0 : 0 ≤ ((q : ℝ)^2 - 1) / 12 := by
      exact div_nonneg (sub_nonneg.mpr (by nlinarith)) (by norm_num)
    calc
      _ = (q : ℝ)^L * L * (((q : ℝ)^2 - 1) / 12) := by ring
      _ ≤ ((q : ℝ) * H) * (2 * U) * ((q : ℝ)^2 / 2) := by
        gcongr
      _ = _ := by ring
  refine (short_gap_digit_deviation hq hcoverage g w hB hw).trans ?_
  calc
    _ ≤ B * √(A * H) * √((q : ℝ)^3 * H * U) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul hA, Real.sqrt_mul' _ hU,
        Real.sqrt_mul' ((q : ℝ)^3) (Nat.cast_nonneg H),
        Real.sqrt_mul hA]
      calc
        _ = B * (√(H : ℝ))^2 * (√A * √((q : ℝ)^3)) * √U := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

private noncomputable def tailScale (q : ℕ) : ℝ :=
  4 * ((q : ℝ) - 1) + ((q : ℝ) - 1) / Real.log q

private theorem long_gap_bound_at_scale {q H L n : ℕ} (hq : 1 < q) (hH : 0 < H) {U : ℝ}
    (hU : 1 ≤ U) (hL : (L : ℝ) ≤ 2 * U) (hlogH : Real.logb q H ≤ 2 * U)
    (g : ℕ → ℕ) :
    (∑ i ∈ (range n).filter (fun i ↦ H ≤ g i), digitDeviation q L (g i)) ≤
      (tailScale q * U / H) * ∑ i ∈ range n, (g i : ℝ) := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogq := Real.log_pos hqreal
  have hq₀ : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr hqreal.le
  refine (long_gap_digit_deviation hq hH g n L).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ ↦ by positivity))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hCoeff : 1 + Real.logb q H + (L : ℝ) / 2 ≤ 4 * U := by linarith
  have hConst : (q - 1) / Real.log q ≤ (q - 1) / Real.log q * U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (div_nonneg hq₀ hlogq.le)
  calc
    _ ≤ (q - 1) * (4 * U) + (q - 1) / Real.log q * U :=
      add_le_add (mul_le_mul_of_nonneg_left hCoeff hq₀) hConst
    _ = _ := by unfold tailScale; ring

private noncomputable def endpointScale (q : ℕ) : ℝ :=
  1 + ((q : ℝ) - 1) * (1 + Real.logb q 2 +
    1 / Real.log q)

private theorem endpoint_bound_at_scale {q x : ℕ} (hq : 1 < q) (hx : 0 < x)
    (hlogx : 1 ≤ Real.log x) :
    1 + ((q.digits (primeMinusOne (Nat.primeCounting x))).sum : ℝ) ≤
      endpointScale q * Real.log x := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogq := Real.log_pos hqreal
  have hlog2 := Real.logb_nonneg hqreal (show (1 : ℝ) ≤ 2 by norm_num)
  have hq₀ : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr hqreal.le
  let y := primeMinusOne (Nat.primeCounting x)
  have hy : y ≤ 2 * x := (Nat.sub_le _ _).trans (primeNext_le_double hx)
  have hyPos : 0 < y := by
    have h := (nth_prime_isPrime (Nat.primeCounting x)).two_le
    unfold y primeMinusOne
    omega
  have hY : (y : ℝ) ≤ 2 * x := by exact_mod_cast hy
  have hlogY := Real.logb_le_logb_of_le hqreal (Nat.cast_pos.mpr hyPos) hY
  rw [Real.logb_mul (by norm_num) (by positivity)] at hlogY
  have dig_bound := digit_sum_le_log (d := y) hq
  calc
    _ ≤ 1 + (q - 1) * (1 + Real.logb q y) := add_le_add le_rfl dig_bound
    _ ≤ 1 + (q - 1) * (1 + Real.logb q 2 + Real.logb q x) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hq₀)
    _ = (1 + (q - 1) * (1 + Real.logb q 2)) +
        ((q - 1) / Real.log q) * Real.log x := by
      rw [show Real.logb q x = Real.log (x : ℝ) / Real.log q by rfl]
      ring
    _ ≤ _ := by
      have hcoef : 0 ≤ (1 + (q - 1) * (1 + Real.logb q 2) : ℝ) := by positivity
      have hh := mul_le_mul_of_nonneg_left hlogx hcoef
      rw [mul_one] at hh
      calc
        _ ≤ _ := add_le_add hh le_rfl
        _ = _ := by unfold endpointScale; ring

private noncomputable def roundingScale (q : ℕ) : ℝ := 1 + 1 / Real.log q

private theorem logarithmic_rounding_bound {q : ℕ} (hq : 1 < q) {K : ℝ} (hK : 1 ≤ K) :
    1 + Real.logb q (K + 1) ≤ roundingScale q * K := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog : Real.log (K + 1) ≤ K := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < K + 1)
    linarith
  have h := div_le_div_of_nonneg_right hlog (Real.log_pos hqreal).le
  calc
    _ = 1 + Real.log (K + 1) / Real.log q := rfl
    _ ≤ K + K / Real.log q := add_le_add hK h
    _ = _ := by unfold roundingScale; ring

private noncomputable def gapScale (q x : ℕ) : ℝ :=
  √(√(Real.logb q (Real.log x)))

private theorem tendsto_gapScale {q : ℕ} (hq : 1 < q) : Tendsto (gapScale q) atTop atTop := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  exact Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop hqreal).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

private theorem eventually_log_scales {q : ℕ} :
    ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log x ∧ Real.logb q (Real.log x) ≤ Real.log x ∧
      2 * (Real.log (x : ℝ))^2 ≤ x := by
  have ht : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun x : ℕ ↦ Real.log x) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hlog := (Real.isLittleO_logb_id_atTop (b := (q : ℝ))).bound (show (0 : ℝ) < 1 by norm_num)
  have hsq := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hx.eventually (eventually_ge_atTop (1 : ℝ)), hx.eventually hlog, ht.eventually hsq]
    with x h1 h2 h3
  have hX : 0 ≤ Real.log x := zero_le_one.trans h1
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hX, one_mul] at h2
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (x : ℝ))),
    abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x)] at h3
  exact ⟨h1, (le_abs_self _).trans h2, by linarith⟩

private theorem primePair_le_one_of_odd {x d : ℕ} (hd : Odd d) :
    primePairMultiplicity x d ≤ 1 := by
  have hmod : d % 2 = 1 := by obtain ⟨k, hk⟩ := hd; omega
  have hsub : (range (x + 1)).filter (fun p ↦ p.Prime ∧ (p + d).Prime) ⊆ {2} := by
    intro p hp
    obtain ⟨hp, hpd⟩ := (mem_filter.mp hp).2
    have hptwo := hp.two_le
    have hdpos : 0 < d := by omega
    have hpdneq : p + d ≠ 2 := by omega
    have hpdodd := hpd.eq_two_or_odd.resolve_left hpdneq
    exact mem_singleton.mpr (hp.eq_two_or_odd.resolve_right (by omega))
  simpa only [primePairMultiplicity, card_singleton] using card_le_card hsub

/-- The even-difference bound implies the all-difference bound since an odd
difference between two primes forces the start to be 2. -/
theorem uniformPrimePairBound_of_even (heven : UniformEvenPrimePairBound) :
    UniformPrimePairBound := by
  obtain ⟨C, hC, hs⟩ := heven
  let C' : ℝ := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨C', one_pos.trans_le hC', ?_⟩
  filter_upwards [hs, eventually_log_scales (q := 2)] with x hs hScale
  intro d hd hdx
  have hX : 0 < Real.log x := one_pos.trans_le hScale.1
  have hxnonneg : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  by_cases hEven : Even d
  · refine (hs d hd hdx hEven).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hxnonneg) (sq_nonneg _))
      (sq_nonneg _)
  · have hscale : (1 : ℝ) ≤ C' * x / (Real.log x)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hX)).2
      simp only [one_mul]
      calc
        (Real.log (x : ℝ))^2 ≤ x := by nlinarith only [hScale.2.2, sq_nonneg (Real.log (x : ℝ))]
        _ ≤ C' * x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC' hxnonneg
    have hweight : 1 ≤ totientWeight d := by
      apply one_le_pow₀
      have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast (Nat.totient_pos.mpr hd)
      exact (one_le_div₀ hφ).2 (by exact_mod_cast Nat.totient_le d)
    have hp : (primePairMultiplicity x d : ℝ) ≤ 1 := by
      exact_mod_cast primePair_le_one_of_odd (x := x) (Nat.not_even_iff_odd.mp hEven)
    exact hp.trans (by
      simpa only [one_mul] using mul_le_mul hscale hweight zero_le_one
        (zero_le_one.trans hscale))

private theorem prime_descent_weighted_error {q : ℕ} (hq : 1 < q)
    (hsieve : UniformPrimePairBound) (hweight : TotientWeightMoment) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℕ in atTop,
      |((q : ℝ) - 1) * primeDescents q x -
          Nat.primeCounting x * (((q : ℝ) - 1) / 2) * Real.logb q (Real.log x)| ≤
        B * Nat.primeCounting x * (gapScale q x)^3 := by
  rcases hsieve with ⟨C, hC, hsieve⟩
  rcases hweight with ⟨A, hA, hweight⟩
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr hqreal.le
  have hlogq := Real.log_pos hqreal
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogq2 : 0 ≤ Real.logb q 2 := Real.logb_nonneg hqreal (by norm_num)
  let μ : ℝ := (q - 1) / 2
  let D : ℝ := 2 / Real.log 2
  let B₁ : ℝ := 2 * C * √(A * (q : ℝ)^3) * D
  let B₂ : ℝ := 2 * tailScale q * D
  let B₃ : ℝ := μ * roundingScale q
  let B₄ : ℝ := endpointScale q * D
  have hD : 0 < D := by dsimp [D]; positivity
  have htScale : 0 ≤ tailScale q := by unfold tailScale; positivity
  have heScale : 0 ≤ endpointScale q := by unfold endpointScale; positivity
  have hrScale : 0 ≤ roundingScale q := by unfold roundingScale; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₃ : 0 ≤ B₃ := by dsimp [B₃, μ]; positivity
  have hB₄ : 0 ≤ B₄ := by dsimp [B₄]; positivity
  refine ⟨B₁ + B₂ + B₃ + B₄ + 1, by positivity, ?_⟩
  have hK_atTop := tendsto_gapScale hq
  have hKEventually := hK_atTop.eventually (eventually_ge_atTop (max 1 (roundingScale q)))
  filter_upwards [hsieve, log_scale_bound, eventually_log_scales (q := q), hKEventually,
    eventually_ge_atTop (2 : ℕ)] with x hS hCount hScales hKE hx
  let N := Nat.primeCounting x
  let X := Real.log (x : ℝ)
  let U := Real.logb q X
  let K := gapScale q x
  let H := gapCutoff K x
  let L := Nat.clog q H
  let B := C * (x : ℝ) / X^2
  have hK : 1 ≤ K := (le_max_left ..).trans hKE
  have hrK : roundingScale q ≤ K := (le_max_right ..).trans hKE
  have hKpos : 0 < K := one_pos.trans_le hK
  have hx0 : 0 < x := by omega
  have hX := hScales.1
  have hXpos : 0 < X := one_pos.trans_le hX
  have hU0 : 0 ≤ U := Real.logb_nonneg hqreal hX
  have hK2 : K^2 = √U := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hK4 : K^4 = U := by
    calc
      _ = (K^2)^2 := by ring
      _ = _ := by rw [hK2, Real.sq_sqrt hU0]
  have hK3 : 1 ≤ K^3 := one_le_pow₀ hK
  have hKle3 : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by decide)
  have hKle4 : K ≤ U := by
    rw [← hK4]
    simpa using pow_le_pow_right₀ hK (show 1 ≤ 4 by decide)
  have hU : 1 ≤ U := hK.trans hKle4
  have hround := logarithmic_rounding_bound hq hK
  have hroundU : 1 + Real.logb q (K + 1) ≤ U := by
    calc
      _ ≤ roundingScale q * K := hround
      _ ≤ K^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hrK hKpos.le
      _ ≤ U := hK4 ▸ pow_le_pow_right₀ hK (show 2 ≤ 4 by decide)
  obtain ⟨hH, hHlo, hHhi, hLlo, hLhi⟩ := gap_cutoff_bounds hq hK hX
  have hLtwo : (L : ℝ) ≤ 2 * U := by linarith only [hLhi, hroundU]
  obtain ⟨hpowHi, hLogH, _⟩ := clog_scale_bounds hq (H := H) hH
  have hHtwo : (H : ℝ) ≤ 2 * K * X := hHhi.trans (by
    apply mul_le_mul_of_nonneg_right _ hXpos.le
    linarith)
  have hHx : H ≤ x := by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    calc
      (H : ℝ) ≤ (K + 1) * X := hHhi
      _ ≤ (X + 1) * X := by
        apply mul_le_mul_of_nonneg_right _ hXpos.le
        linarith only [hKle4, hScales.2.1]
      _ ≤ 2 * X^2 := by
        calc
          (X + 1) * X ≤ (X + X) * X := by
            exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hX) hXpos.le
          _ = _ := by ring
      _ ≤ x := hScales.2.2
  have hSmall :
      (∑ i ∈ (range N).filter (fun i ↦ primeGap i < H), digitDeviation q L (primeGap i)) ≤
          B₁ * N * K^3 := by
    have hMult := prime_gap_multiplicity_bound (show 0 ≤ B by dsimp [B]; positivity) hS
    refine (short_gap_bound_at_scale hq hU0 hA.le (show 0 ≤ B by dsimp [B]; positivity)
      hLtwo (Nat.le_pow_clog hq H) hpowHi primeGap totientWeight
      (fun d hd ↦ hMult d (hd.le.trans hHx)) (hweight H)).trans ?_
    calc
      _ ≤ B * (2 * K * X) * √(A * (q : ℝ)^3) * K^2 := by
        rw [hK2]
        gcongr
      _ = 2 * C * √(A * (q : ℝ)^3) * (x / X) * K^3 := by
        dsimp [B]
        field_simp [hXpos.ne']
      _ ≤ 2 * C * √(A * (q : ℝ)^3) * (D * N) * K^3 := by
        gcongr
      _ = _ := by dsimp [B₁]; ring
  have hLarge :
      (∑ i ∈ (range N).filter (fun i ↦ H ≤ primeGap i), digitDeviation q L (primeGap i)) ≤
          B₂ * N * K^3 := by
    refine (long_gap_bound_at_scale hq hH hU hLtwo (hLogH.trans hLtwo) primeGap).trans ?_
    calc
      _ ≤ tailScale q * U / (K * X) * (2 * x) := by
        apply mul_le_mul _ (prime_gap_first_moment hx0)
          (sum_nonneg (fun _ _ ↦ by positivity)) (by positivity)
        exact div_le_div_of_nonneg_left (mul_nonneg htScale hU0) (mul_pos hKpos hXpos) hHlo
      _ = 2 * tailScale q * (x / X) * K^3 := by
        rw [← hK4]
        field_simp [hKpos.ne', hXpos.ne']
      _ ≤ 2 * tailScale q * (D * N) * K^3 := by
        gcongr
      _ = _ := by dsimp [B₂]; ring
  have hRound :
      (N : ℝ) * μ * |(L : ℝ) - U| ≤ B₃ * N * K^3 := by
    have hdiff : |(L : ℝ) - U| ≤ roundingScale q * K := by
      rw [abs_of_nonneg (sub_nonneg.mpr hLlo)]
      linarith only [hLhi, hround]
    calc
      _ ≤ N * μ * (roundingScale q * K) := by gcongr
      _ ≤ N * μ * (roundingScale q * K^3) := by gcongr
      _ = _ := by dsimp [B₃]; ring
  have hEnd : 1 + ((q.digits (primeMinusOne N)).sum : ℝ) ≤ B₄ * N * K^3 := by
    have hXN : X ≤ D * N := by
      have hXX : X * X ≤ x := by nlinarith only [hScales.2.2, sq_nonneg X]
      exact ((le_div_iff₀ hXpos).2 hXX).trans hCount
    calc
      _ ≤ endpointScale q * X := endpoint_bound_at_scale hq hx0 hX
      _ ≤ endpointScale q * (D * N) := by gcongr
      _ = B₄ * N := by dsimp [B₄]; ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hK3 (show 0 ≤ B₄ * N by positivity)
  have hdeviations :=
    (sum_filter_add_sum_filter_not (range N) (fun i ↦ primeGap i < H)
      (fun i ↦ digitDeviation q L (primeGap i))).symm
  simp only [not_lt] at hdeviations
  refine (prime_descent_abs_error hq (L := L) U).trans ?_
  change (∑ i ∈ range N, digitDeviation q L (primeGap i)) +
    N * μ * |(L : ℝ) - U| + _ ≤ (B₁ + B₂ + B₃ + B₄ + 1) * N * K^3
  rw [hdeviations]
  calc
    _ ≤ B₁ * N * K^3 + B₂ * N * K^3 + B₃ * N * K^3 + B₄ * N * K^3 :=
      add_le_add (add_le_add (add_le_add hSmall hLarge) hRound) hEnd
    _ = (B₁ + B₂ + B₃ + B₄) * N * K^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg N))
      (pow_nonneg hKpos.le _)

private theorem totientWeight_moment : TotientWeightMoment := by
  refine ⟨Real.exp 30, Real.exp_pos _, fun H ↦ ?_⟩
  calc
    _ = ∑ d ∈ (range H).filter (fun d : ℕ ↦ 0 < d), (totientWeight d)^2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : d = 0
      · simp [hd, totientWeight]
      · simp [Nat.pos_of_ne_zero hd]
    _ ≤ ∑ d ∈ Ioc 0 H, (totientWeight d)^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ ↦ sq_nonneg _)
      intro d hd
      exact mem_Ioc.mpr ⟨(mem_filter.mp hd).2, (mem_range.mp (mem_filter.mp hd).1).le⟩
    _ ≤ H * Real.exp 30 := by
      simpa only [totientWeight, ← pow_mul] using TotientFourthMoment.fourth_moment H
    _ = _ := mul_comm _ _

/-- An explicit error scale for the prime remainder count, assuming the
uniform prime-pair upper bound. -/
theorem primeDescents_quantitative {q : ℕ} (hq : 1 < q) (hsieve : UniformPrimePairBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℕ in atTop,
      |(primeDescents q x : ℝ) - Nat.primeCounting x * Real.logb q (Real.log x) / 2| ≤
        B * Nat.primeCounting x * (√(√(Real.logb q (Real.log x))))^3 := by
  obtain ⟨B, hB, hweight⟩ := prime_descent_weighted_error hq hsieve totientWeight_moment
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) - 1 := sub_pos.mpr hqreal
  refine ⟨B / ((q : ℝ) - 1), div_pos hB hpos, ?_⟩
  filter_upwards [hweight] with x hweight
  let N := Nat.primeCounting x
  let U := Real.logb q (Real.log x)
  let T := (primeDescents q x : ℝ)
  change |((q : ℝ) - 1) * T - N * (((q : ℝ) - 1) / 2) * U| ≤
    B * N * (gapScale q x)^3 at hweight
  have hrewrite : |((q : ℝ) - 1) * T - N * (((q : ℝ) - 1) / 2) * U| =
      ((q : ℝ) - 1) * |T - N * U / 2| := by
    rw [show ((q : ℝ) - 1) * T - N * (((q : ℝ) - 1) / 2) * U =
          ((q : ℝ) - 1) * (T - N * U / 2) by ring, abs_mul, abs_of_pos hpos]
  rw [hrewrite] at hweight
  change |T - N * U / 2| ≤ (B / ((q : ℝ) - 1)) * N * (gapScale q x)^3
  calc
    _ ≤ B * N * (gapScale q x)^3 / ((q : ℝ) - 1) :=
      (le_div_iff₀ hpos).2 (by simpa only [mul_comm |T - N * U / 2|] using hweight)
    _ = _ := by ring

/-- For a fixed integer base at least two, the descent count divided by
the prime count times the iterated logarithm in that base tends to one half. -/
theorem primeDescents_tendsto {q : ℕ} (hq : 1 < q) (hsieve : UniformPrimePairBound) :
    Tendsto (fun x : ℕ ↦ (primeDescents q x : ℝ) /
      (Nat.primeCounting x * Real.logb q (Real.log x))) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨B, hB, hestimate⟩ := primeDescents_quantitative hq hsieve
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hKTop := tendsto_gapScale hq
  have hzero : Tendsto (fun x : ℕ ↦ B * (gapScale q x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hKTop).const_mul B
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall (fun x ↦ dist_nonneg)) ?_ hzero)
  filter_upwards [hestimate, log_scale_bound, eventually_log_scales (q := q),
      hKTop.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (2 : ℕ)]
    with x he hScale hLog hK hx
  let N : ℝ := Nat.primeCounting x
  let U := Real.logb q (Real.log x)
  let K := gapScale q x
  let T := (primeDescents q x : ℝ)
  have hKpos : 0 < K := one_pos.trans_le hK
  have hXpos : 0 < Real.log x := one_pos.trans_le hLog.1
  have hU0 : 0 ≤ U := Real.logb_nonneg hqreal hLog.1
  have hK4 : K^4 = U := by
    calc
      _ = (K^2)^2 := by ring
      _ = (√U)^2 := by rw [show K^2 = √U by exact Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = _ := Real.sq_sqrt hU0
  have hUpos : 0 < U := hK4 ▸ pow_pos hKpos _
  have hNpos : 0 < N := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC := (div_pos hxpos hXpos).trans_le hScale
    exact pos_of_mul_pos_right hC (by positivity)
  have hden := mul_pos hNpos hUpos
  change dist (T / (N * U)) (1 / 2) ≤ B * K⁻¹
  rw [Real.dist_eq, show T / (N * U) - 1 / 2 = (T - N * U / 2) / (N * U) by
    field_simp [hden.ne'], abs_div, abs_of_pos hden]
  calc
    _ ≤ B * N * K^3 / (N * U) := div_le_div_of_nonneg_right he hden.le
    _ = _ := by
      rw [← hK4]
      field_simp [hKpos.ne', hNpos.ne']

private theorem eventually_floor_loglog_bounds {q : ℕ} (hq : 1 < q) :
    ∀ᶠ x : ℝ in atTop,
      0 < Real.logb q (Real.log (⌊x⌋₊ : ℕ)) ∧
        Real.logb q (Real.log (⌊x⌋₊ : ℕ)) ≤ Real.logb q (Real.log x) ∧
        Real.logb q (Real.log x) ≤ Real.logb q (Real.log (⌊x⌋₊ : ℕ)) + Real.logb q 2 := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hlogFloor : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hfloor)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hfloor.eventually (eventually_ge_atTop (2 : ℕ)),
    hlogFloor.eventually (eventually_gt_atTop (1 : ℝ))] with x hx hxFloor hLogFloor
  let n := ⌊x⌋₊
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hxFloor
  have hnpos : (0 : ℝ) < n := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
  have hxn : x ≤ 2 * n := (Nat.lt_floor_add_one x).le.trans (by linarith)
  have hlogLo := Real.log_le_log hnpos hnx
  have hlogHi := Real.log_le_log (hnpos.trans_le hnx) hxn
  rw [Real.log_mul (by norm_num) hnpos.ne'] at hlogHi
  have hLogTwo := Real.log_le_log (by norm_num) hn
  have hLogFloorPos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hLogFloor
  have hlogUpper := Real.logb_le_logb_of_le hqr (hLogFloorPos.trans_le hlogLo)
    (show Real.log x ≤ 2 * Real.log (n : ℝ) by linarith)
  rw [Real.logb_mul (by norm_num) hLogFloorPos.ne', add_comm] at hlogUpper
  exact ⟨Real.logb_pos hqr hLogFloor, Real.logb_le_logb_of_le hqr hLogFloorPos hlogLo, hlogUpper⟩

private theorem tendsto_floor_loglog_ratio {q : ℕ} (hq : 1 < q) :
    Tendsto (fun x : ℝ ↦ Real.logb q (Real.log (⌊x⌋₊ : ℕ)) / Real.logb q (Real.log x))
      atTop (𝓝 1) := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hzero : Tendsto (fun x : ℝ ↦ Real.logb q 2 * (Real.logb q (Real.log x))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      ((Real.tendsto_logb_atTop hqr).comp Real.tendsto_log_atTop)).const_mul (Real.logb q 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall (fun x ↦ dist_nonneg)) ?_ hzero)
  filter_upwards [eventually_floor_loglog_bounds hq] with x h
  let u := Real.logb q (Real.log (⌊x⌋₊ : ℕ))
  let v := Real.logb q (Real.log x)
  have hv : 0 < v := h.1.trans_le h.2.1
  have hs : u ≤ v := h.2.1
  have hb : v - u ≤ Real.logb q 2 := by linarith only [h.2.2]
  change dist (u / v) 1 ≤ Real.logb q 2 * v⁻¹
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hv).2 hs))]
  calc
    _ = (v - u) / v := by field_simp [hv.ne']; ring
    _ ≤ Real.logb q 2 / v := div_le_div_of_nonneg_right hb hv.le
    _ = _ := div_eq_mul_inv _ _

/-- The same limit at real cutoffs, with exactly the primes at most x counted
by taking the natural floor of x. -/
theorem primeDescents_tendsto_real {q : ℕ} (hq : 1 < q) (hsieve : UniformPrimePairBound) :
    Tendsto (fun x : ℝ ↦ (primeDescents q ⌊x⌋₊ : ℝ) /
      (Nat.primeCounting ⌊x⌋₊ * Real.logb q (Real.log x))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hn := (primeDescents_tendsto hq hsieve).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hp := hn.mul (tendsto_floor_loglog_ratio hq)
  simp only [mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_floor_loglog_bounds hq] with x hx
  let N := (Nat.primeCounting ⌊x⌋₊ : ℝ)
  let u := Real.logb q (Real.log (⌊x⌋₊ : ℕ))
  let v := Real.logb q (Real.log x)
  let T := (primeDescents q ⌊x⌋₊ : ℝ)
  have hu : 0 < u := hx.1
  have hv : 0 < v := hx.1.trans_le hx.2.1
  change (T / (N * u)) * (u / v) = T / (N * v)
  by_cases hN : N = 0
  · simp [hN]
  · field_simp [hu.ne', hv.ne', hN]

private theorem fract_prime_drop_iff {q : ℕ} (hq : 1 < q) (i j : ℕ) :
    Int.fract ((primeMinusOne (i + 1) : ℝ) / (q : ℝ)^(j + 1)) <
        Int.fract ((primeMinusOne i : ℝ) / (q : ℝ)^(j + 1)) ↔
      primeMinusOne (i + 1) % q^(j + 1) < primeMinusOne i % q^(j + 1) := by
  have hd : 0 < ((q^(j + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (by omega : 0 < q) _)
  rw [← Nat.cast_pow, Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
  exact (div_lt_div_iff_of_pos_right hd).trans Nat.cast_lt

/-- The canonical finite count equals the sum over all positive exponents of
the fractional-part descent counts from MathOverflow 392985. The summand
uses zero-based prime indices and exponent j + 1. -/
theorem primeDescents_eq_fractional_sum {q : ℕ} (hq : 1 < q) (x : ℝ) :
    primeDescents q ⌊x⌋₊ =
      ∑' j : ℕ, ((range (Nat.primeCounting ⌊x⌋₊)).filter (fun i ↦
        Int.fract ((primeMinusOne (i + 1) : ℝ) / (q : ℝ)^(j + 1)) <
          Int.fract ((primeMinusOne i : ℝ) / (q : ℝ)^(j + 1)))).card := by
  let N := Nat.primeCounting ⌊x⌋₊
  let L := Nat.log q (primeMinusOne N)
  let D (i j : ℕ) : ℕ :=
    if primeMinusOne (i + 1) % q^(j + 1) < primeMinusOne i % q^(j + 1) then 1 else 0
  have hD (j : ℕ) :
      ((range N).filter (fun i ↦
        Int.fract ((primeMinusOne (i + 1) : ℝ) / (q : ℝ)^(j + 1)) <
          Int.fract ((primeMinusOne i : ℝ) / (q : ℝ)^(j + 1)))).card =
        ∑ i ∈ range N, D i j := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [D, fract_prime_drop_iff hq]
  refine Eq.trans ?_ (tsum_congr (fun j ↦ (hD j).symm))
  have hmono : Monotone primeMinusOne := fun _ _ hij ↦
    Nat.sub_le_sub_right (nth_prime_strictMono.monotone hij) 1
  rw [tsum_eq_sum (s := range L)]
  · unfold primeDescents total
    rw [sum_comm, ← sum_Ico_add' _ 0 L 1, Nat.Ico_zero_eq_range]
  · intro j hj
    have hcut : Nat.log q (primeMinusOne N) < j + 1 := by
      have hj' := Nat.le_of_not_gt (mt mem_range.mpr hj)
      exact Nat.lt_succ_of_le hj'
    have hpow := Nat.lt_pow_of_log_lt hq hcut
    apply sum_eq_zero
    intro i hi
    have hiN : i + 1 ≤ N := mem_range.mp hi
    have hbi := (hmono hiN).trans_lt hpow
    have hai := (hmono (Nat.le_succ i)).trans_lt hbi
    dsimp [D]
    rw [Nat.mod_eq_of_lt hbi, Nat.mod_eq_of_lt hai, if_neg]
    exact not_lt_of_ge (hmono (Nat.le_succ i))

end PrimeRemainderDescents
