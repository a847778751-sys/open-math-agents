import Mathlib

-- Formalization: @a847778751-sys.

/-!
# Bounds for binary divisibility patterns

For MathOverflow 372973, a word `w` occurs in the divisor indicator of `n`
when `(k + i ∣ n) ↔ w i = true` along some block of positive integers.
The explicit bound below is uniform in the word and is exponential in
`O(m * (log (m + 1))²)` for a word of length `m`. It uses an elementary
estimate of the Euler product. Sulayman Bowles used the same smooth-interval
construction with a sharper asymptotic estimate in *Divisibility patterns
and the size of a witness* (2026). This file also formalizes Bowles' finite
binomial lower bound for the word consisting of `p` zeros followed by `r` ones
when `p` is prime and `p ≤ r`.

The Euler product bounds the number of `m`-smooth integers up to `X` by
`m³ X^(1 - 1/L)` for `m ≤ 2^L`. This gives a length-`m` block with no such
integers. A prime greater than `m` dividing one member of this block divides
no other member. The product over the positions marked `1` realizes the word.

https://mathoverflow.net/questions/372973
https://sulayman-bowles.dev/research/mathematics/divisibility-patterns-and-the-size-of-a-witness

Rankin's smooth-number estimate is presented in Section 3.10 of Andrew
Granville, *Smooth numbers: computational number theory and beyond* (2008).
https://library.slmath.org/books/Book44/files/09andrew.pdf
-/

namespace BinaryDivisibilityPatterns

open Finset Nat
open scoped BigOperators

/-- A word occurs in the divisor indicator of `n` at a positive starting point. -/
def Occurs {m : ℕ} (w : Fin m → Bool) (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n) ↔ w i = true

/-- The least positive integer whose divisor indicator contains the word. -/
noncomputable def leastRealization {m : ℕ} (w : Fin m → Bool) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ Occurs w n}

private lemma telescoping_product (m : ℕ) (hm : 0 < m) :
    (∏ j ∈ Icc 2 m, ((j : ℝ) / ((j : ℝ) - 1)) ^ 3) = (m : ℝ) ^ 3 := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hsplit : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, prod_insert (by simp), ih (Nat.pos_of_ne_zero hn)]
    push_cast
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [add_sub_cancel_right, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hnR)]

private lemma local_euler_factor (p L : ℕ) (hp : 2 ≤ p) (hL : 2 ≤ L) (hle : p ≤ 2 ^ L) :
    (1 - (p : ℝ) ^ (-(((L - 1 : ℕ) : ℝ) / L)))⁻¹ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
  let s : ℝ := ((L - 1 : ℕ) : ℝ) / L
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by positivity
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hs : (1 : ℝ) / 2 ≤ s := by
    dsimp [s]
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, le_div_iff₀ hL0]
    linarith
  have hLh : -s = (1 : ℝ) / L - 1 := by
    dsimp [s]
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    field_simp
    ring
  have hpow : (p : ℝ) ^ ((1 : ℝ) / L) ≤ 2 := by
    calc
      (p : ℝ) ^ ((1 : ℝ) / L) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / L) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)
      _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show (L : ℝ) * (1 / (L : ℝ)) = 1 by field_simp, Real.rpow_one]
  have htp : (p : ℝ) ^ (-s) ≤ 2 / p := by
    rw [hLh, sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hpow hp0.le
  have ht2 : ((p : ℝ) ^ (-s)) ^ 2 ≤ 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    calc
      (p : ℝ) ^ (-s * (2 : ℕ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hpR
  have ht : (p : ℝ) ^ (-s) ≤ 3 / 4 := by
    by_contra! hh
    nlinarith only [ht2, hh, sq_nonneg ((p : ℝ) ^ (-s) - 3 / 4)]
  have hdenom : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
  change (1 - (p : ℝ) ^ (-s))⁻¹ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3
  by_cases hp₂ : p = 2
  · have hb : (1 - (p : ℝ) ^ (-s))⁻¹ ≤ 4 := by
      rw [← one_div, div_le_iff₀ hdenom]
      linarith
    exact hb.trans (by norm_num [hp₂])
  have hp₃ : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  calc
    (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (1 - 2 / (p : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le
      · exact sub_pos.mpr ((div_lt_iff₀ hp0).2 (by linarith))
      · linarith
    _ = (p : ℝ) / ((p : ℝ) - 2) := by
      have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
    _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
      have h₁ : 0 < (p : ℝ) - 1 := by linarith
      have h₂ : 0 < (p : ℝ) - 2 := by linarith
      rw [div_pow, div_le_div_iff₀ h₂ (pow_pos h₁ _)]
      have hpoly : ((p : ℝ) - 1) ^ 3 ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 2) := by
        nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hp₃)]
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hpoly hp0.le

private lemma smooth_number_count (m L X : ℕ) (hm : 0 < m) (hL : 2 ≤ L)
    (hmL : m ≤ 2 ^ L) (hX : 0 < X) :
    ((smoothNumbersUpTo X (m + 1)).card : ℝ) ≤
      (m : ℝ) ^ 3 * (X : ℝ) ^ (((L - 1 : ℕ) : ℝ) / L) := by
  let s : ℝ := ((L - 1 : ℕ) : ℝ) / L
  have hs : 0 < s := by
    exact div_pos (Nat.cast_pos.mpr (by omega : 0 < L - 1)) (by positivity : 0 < (L : ℝ))
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-s)
      map_one' := by simp
      map_mul' := by intro a b; simp [Real.mul_rpow] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ) ^ (-s)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)
  obtain ⟨_, hEuler⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := f) hf (m + 1)
  have hEulerBound : (∑' x : (m + 1).smoothNumbers, f x) ≤ (m : ℝ) ^ 3 := by
    rw [hEuler.tsum_eq, ← telescoping_product m hm]
    calc
      (∏ p ∈ (m + 1).primesBelow, (1 - f p)⁻¹) ≤
          ∏ p ∈ (m + 1).primesBelow, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
        apply Finset.prod_le_prod
        · intro p hp
          exact inv_nonneg.mpr (sub_nonneg.mpr ((le_abs_self _).trans (hf (Nat.prime_of_mem_primesBelow hp)).le))
        · intro p hp
          exact local_euler_factor p L (Nat.prime_of_mem_primesBelow hp).two_le hL
            ((Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp)).trans hmL)
      _ ≤ ∏ p ∈ Icc 2 m, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesBelow hp).two_le,
            Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp)⟩
        · intro p hp
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          exact pow_nonneg (div_nonneg (by positivity) (by linarith)) _
        · intro p hp _
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
          exact one_le_pow₀ ((one_le_div₀ (by linarith)).2 (by linarith))
  let S := smoothNumbersUpTo X (m + 1)
  let e : S ↪ (m + 1).smoothNumbers :=
    ⟨fun x => ⟨x.1, (Nat.mem_smoothNumbersUpTo.mp x.2).2⟩,
      fun a b h => Subtype.ext (congrArg (fun x : (m + 1).smoothNumbers => x.val) h)⟩
  let SS : Finset (m + 1).smoothNumbers := Finset.univ.map e
  have hcard : SS.card = S.card := by simp [SS]
  have hfin : (S.card : ℝ) * (X : ℝ) ^ (-s) ≤ ∑ x ∈ SS, f x := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hle, hsmooth⟩ := Nat.mem_smoothNumbersUpTo.mp y.2
    have hy0 : (0 : ℝ) < (y.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hsmooth))
    exact Real.rpow_le_rpow_of_nonpos hy0 (by exact_mod_cast hle) (neg_nonpos.mpr hs.le)
  have hle : (S.card : ℝ) * (X : ℝ) ^ (-s) ≤ (m : ℝ) ^ 3 :=
    hfin.trans ((hEuler.summable.sum_le_tsum SS (fun x _ => Real.rpow_nonneg (by positivity) _)).trans hEulerBound)
  rwa [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hle

-- If fewer than `K` smooth numbers occur below `X`, one of the `K` disjoint
-- length-`m` blocks contains none of them.
private lemma exists_rough_block {m X K : ℕ} (hKX : K * m ≤ X)
    (hSX : (smoothNumbersUpTo X (m + 1)).card < K) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : Fin m, k + (i : ℕ) ≤ X ∧
      ∃ p : ℕ, m < p ∧ p.Prime ∧ p ∣ k + (i : ℕ) := by
  classical
  have hblockBound (j : Fin K) (i : Fin m) : j.val * m + i.val + 1 ≤ X := by
    calc
      j.val * m + i.val + 1 ≤ (j.val + 1) * m := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ K * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      _ ≤ X := hKX
  have hsome : ∃ j : Fin K, ∀ i : Fin m,
      j.val * m + i.val + 1 ∉ Nat.smoothNumbers (m + 1) := by
    by_contra! h
    choose i hi using h
    let q (j : Fin K) := j.val * m + (i j).val + 1
    have hmem (j : Fin K) : q j ∈ smoothNumbersUpTo X (m + 1) :=
      Nat.mem_smoothNumbersUpTo.mpr ⟨hblockBound j (i j), hi j⟩
    have hmono : StrictMono q := by
      intro a b hab
      calc
        q a ≤ (a.val + 1) * m := by dsimp [q]; rw [Nat.add_mul, one_mul]; omega
        _ ≤ b.val * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
        _ < q b := by dsimp [q]; omega
    have hc := Finset.card_le_card_of_injOn q (fun j _ => hmem j) hmono.injective.injOn
      (s := (Finset.univ : Finset (Fin K)))
    have hc' : K ≤ (smoothNumbersUpTo X (m + 1)).card := by simpa using hc
    omega
  obtain ⟨j, hj⟩ := hsome
  refine ⟨j.val * m + 1, by omega, fun i => ⟨by simpa [Nat.add_right_comm] using hblockBound j i, ?_⟩⟩
  by_contra! h
  apply hj i
  refine Nat.mem_smoothNumbers_iff_forall_le.mpr ⟨by omega, fun p _ hp hpd => ?_⟩
  by_contra! hpbound
  exact h p (by omega) hp (by simpa [Nat.add_right_comm] using hpd)

-- The large prime divisor of a block member cannot divide any other member.
private lemma realize_on_rough_block {m X k : ℕ} (hX : 0 < X) (hk : 0 < k)
    (hwitness : ∀ i : Fin m, k + (i : ℕ) ≤ X ∧
      ∃ p : ℕ, m < p ∧ p.Prime ∧ p ∣ k + (i : ℕ)) (w : Fin m → Bool) :
    ∃ n : ℕ, 0 < n ∧ Occurs w n ∧ n ≤ X ^ m := by
  let I := Finset.univ.filter fun i : Fin m => w i = true
  let n := I.prod (fun i : Fin m => k + i.val)
  have hn : 0 < n := Finset.prod_pos (fun i _ => by omega)
  refine ⟨n, hn, ⟨k, hk, ?_⟩, ?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨_, p, hpm, hprime, hpi⟩ := hwitness i
      have hpn : p ∣ n := hpi.trans h
      obtain ⟨j, hj, hpj⟩ :=
        ((Nat.prime_iff.mp hprime).dvd_finsetProd_iff (S := I) (fun j => k + j.val)).mp hpn
      have hmod : k + i.val ≡ k + j.val [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hpi).trans (Nat.modEq_zero_iff_dvd.mpr hpj).symm
      have hij : i = j := Fin.ext <| (Nat.ModEq.add_left_cancel' k hmod).eq_of_lt_of_lt
        (i.isLt.trans hpm) (j.isLt.trans hpm)
      simpa [hij, I] using hj
    · intro hi
      have hiI : i ∈ I := by simp [I, hi]
      exact Finset.dvd_prod_of_mem (fun j : Fin m => k + j.val) hiI
  · calc
      n ≤ X ^ I.card := Finset.prod_le_pow_card _ _ _ (fun i _ => (hwitness i).1)
      _ ≤ X ^ m := by
        apply Nat.pow_le_pow_right hX
        simpa [I] using (Finset.card_filter_le Finset.univ (fun i : Fin m => w i = true))

/-- Every binary word of length `m ≥ 1` occurs in the divisibility pattern of some
positive `n ≤ (m+1)^(4*m*(⌊log₂(m+1)⌋+1))`. -/
theorem existence_with_bound {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) :
    ∃ n : ℕ, 0 < n ∧ Occurs w n ∧ n ≤ (m + 1) ^ (4 * m * (Nat.log 2 (m + 1) + 1)) := by
  let L := Nat.log 2 (m + 1) + 1
  let A := (m + 1) ^ 4
  let X := A ^ L
  let Y := A ^ (L - 1)
  let K := m ^ 3 * Y + 1
  have hlog : 1 ≤ Nat.log 2 (m + 1) :=
    Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ m + 1 by omega))
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hmL : m ≤ 2 ^ L :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) (m + 1)).le
  have hX : 0 < X := by dsimp [X, A]; positivity
  have hY : 0 < Y := by dsimp [Y, A]; positivity
  have hA : m ^ 4 + m ≤ A := by
    dsimp [A]
    nlinarith only [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le m]
  have hXY : A * Y = X := by
    dsimp [X, Y]
    rw [← pow_succ', show (L - 1).succ = L by omega]
  have hKX : K * m ≤ X := calc
    K * m = m ^ 4 * Y + m := by dsimp [K]; ring
    _ ≤ m ^ 4 * Y + m * Y := Nat.add_le_add_left (Nat.le_mul_of_pos_right m hY) _
    _ = (m ^ 4 + m) * Y := by ring
    _ ≤ A * Y := Nat.mul_le_mul_right Y hA
    _ = X := hXY
  have hpow : (X : ℝ) ^ (((L - 1 : ℕ) : ℝ) / L) = (Y : ℝ) := by
    dsimp [X, Y]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (A : ℝ))]
    rw [show (L : ℝ) * (((L - 1 : ℕ) : ℝ) / L) = ((L - 1 : ℕ) : ℝ) by
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      field_simp]
    exact Real.rpow_natCast _ _
  have hsmall := smooth_number_count m L X hm hL hmL hX
  rw [hpow] at hsmall
  have hsmall' : (smoothNumbersUpTo X (m + 1)).card ≤ m ^ 3 * Y := by exact_mod_cast hsmall
  obtain ⟨k, hk, hwitness⟩ := exists_rough_block hKX (by dsimp [K]; omega)
  obtain ⟨n, hn, hoccurs, hbound⟩ := realize_on_rough_block hX hk hwitness w
  refine ⟨n, hn, hoccurs, hbound.trans (le_of_eq ?_)⟩
  dsimp [X, A, L]
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- The same bound applies to the least positive realization. -/
theorem leastRealization_le {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) :
    leastRealization w ≤ (m + 1) ^ (4 * m * (Nat.log 2 (m + 1) + 1)) := by
  obtain ⟨n, hn, hoccurs, hbound⟩ := existence_with_bound hm w
  exact (Nat.sInf_le (show n ∈ {n : ℕ | 0 < n ∧ Occurs w n} from ⟨hn, hoccurs⟩)).trans hbound

/-- Both the maximum and the uniform average are bounded by the same expression. -/
theorem maximum_and_average_le {m : ℕ} (hm : 0 < m) :
    let B := (m + 1) ^ (4 * m * (Nat.log 2 (m + 1) + 1))
    (Finset.univ.sup (fun w : Fin m → Bool => leastRealization w)) ≤ B ∧
      (∑ w : Fin m → Bool, (leastRealization w : ℚ)) / (2 : ℚ) ^ m ≤ (B : ℚ) := by
  intro B
  constructor
  · exact Finset.sup_le (fun w _ => leastRealization_le hm w)
  · rw [div_le_iff₀ (by positivity : 0 < (2 : ℚ) ^ m)]
    calc
      (∑ w : Fin m → Bool, (leastRealization w : ℚ)) ≤ ∑ _w : Fin m → Bool, (B : ℚ) :=
        Finset.sum_le_sum (fun w _ => by exact_mod_cast (leastRealization_le hm w))
      _ = (B : ℚ) * (2 : ℚ) ^ m := by
        simp [mul_comm]


private lemma next_multiple_in_interval (k r d : ℕ) (hd : 0 < d)
    (h : d ≤ k % d + r) : k < d * (k / d + 1) ∧ d * (k / d + 1) ≤ k + r := by
  rw [Nat.mul_add, Nat.mul_one]
  have hk := Nat.mod_add_div k d
  have hrem := Nat.mod_lt k hd
  omega

-- In the base-q carry formula for the valuation of `choose (k+r) r`, each
-- carry at exponent i supplies a multiple of `q^i` strictly above `k`.
private lemma choose_dvd_of_consecutive_dvd {k r n : ℕ} (hn : n ≠ 0)
    (h : ∀ d, k < d → d ≤ k + r → d ∣ n) : (k + r).choose r ∣ n := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero (by omega)) hn).mp
  intro p hp
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (k + r)))]
  calc
    _ ≤ (Finset.Icc 1 (n.factorization p)).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi, hcarry⟩ := Finset.mem_filter.mp hi
      let d := p ^ i
      have hd : 0 < d := pow_pos hp.pos _
      have hb := next_multiple_in_interval k r d hd (by
        change d ≤ r % d + k % d at hcarry
        have hmod := Nat.mod_le r d
        omega)
      have hdn : d ∣ n := (dvd_mul_right d (k / d + 1)).trans (h _ hb.1 hb.2)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1,
        (hp.pow_dvd_iff_le_factorization hn).mp hdn⟩
    _ = n.factorization p := by simp

private lemma small_dvd_of_consecutive_dvd {k r n d : ℕ} (hd : 0 < d) (hdr : d ≤ r)
    (h : ∀ t, k < t → t ≤ k + r → t ∣ n) : d ∣ n := by
  have hb := next_multiple_in_interval k r d hd (by omega)
  exact (dvd_mul_right d (k / d + 1)).trans (h _ hb.1 hb.2)

/-- The word consisting of `p` zeros followed by `r` ones. -/
def zeroThenOnes (p r : ℕ) (i : Fin (p + r)) : Bool := decide (p ≤ i.val)

/-- Bowles' finite lower bound for witnesses of `0^p 1^r` with `p` prime and
`p ≤ r`. The consecutive one-positions force a binomial divisor of the witness. -/
theorem prime_zero_block_choose_le {p r n : ℕ} (hp : p.Prime) (hpr : p ≤ r) (hn : 0 < n)
    (hw : Occurs (zeroThenOnes p r) n) : (p ^ 2 + r).choose r ≤ n := by
  obtain ⟨k, hk, hw⟩ := hw
  let b := k + p - 1
  have hp₂ := hp.two_le
  have honedvd (t : ℕ) (ht : b < t) (htr : t ≤ b + r) : t ∣ n := by
    let i : Fin (p + r) := ⟨t - k, by dsimp [b] at *; omega⟩
    have hi : p ≤ i.val := by dsimp [i, b] at *; omega
    have he : k + i.val = t := by dsimp [i, b] at *; omega
    rw [← he]
    exact (hw i).mpr (by simp [zeroThenOnes, hi])
  have hb : p ^ 2 ≤ b := by
    by_contra! hb
    let q := b / p
    let t := p * q
    have hsum : b % p + t = b := Nat.mod_add_div b p
    have hrem := Nat.mod_lt b hp.pos
    have htk : k ≤ t := by dsimp [b] at *; omega
    have htb : t ≤ b := by omega
    have hq : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro heq
      have ht : t = 0 := by simp [t, heq]
      exact (Nat.ne_of_gt (hk.trans_le htk)) ht
    have hqp : q < p := by
      by_contra! hqp
      have hle : p ^ 2 ≤ t := by
        simpa [t, pow_two] using Nat.mul_le_mul_left p hqp
      omega
    have hpd : p ∣ n := small_dvd_of_consecutive_dvd hp.pos hpr honedvd
    have hqd : q ∣ n := small_dvd_of_consecutive_dvd hq (hqp.le.trans hpr) honedvd
    have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)
    have htd : t ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    let i : Fin (p + r) := ⟨t - k, by dsimp [b] at htb; omega⟩
    have hi : i.val < p := by dsimp [i, b] at *; omega
    have he : k + i.val = t := by dsimp [i]; omega
    have hfalse : zeroThenOnes p r i = false := by simp [zeroThenOnes, hi.not_ge]
    have htrue := (hw i).mp (he.symm ▸ htd)
    simp [hfalse] at htrue
  calc
    (p ^ 2 + r).choose r ≤ (b + r).choose r := Nat.choose_le_choose r (by omega)
    _ ≤ n := Nat.le_of_dvd hn (choose_dvd_of_consecutive_dvd hn.ne' honedvd)

/-- The finite lower bound also holds for the least witness. -/
theorem prime_zero_block_leastRealization_lower {p r : ℕ} (hp : p.Prime) (hpr : p ≤ r) :
    (p ^ 2 + r).choose r ≤ leastRealization (zeroThenOnes p r) := by
  have hm : 0 < p + r := by have := hp.pos; omega
  obtain ⟨n, hn, hw, _⟩ := existence_with_bound hm (zeroThenOnes p r)
  have hmin := Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ Occurs (zeroThenOnes p r) n}) ⟨n, hn, hw⟩
  exact prime_zero_block_choose_le hp hpr hmin.1 hmin.2

/-- The zero-prefix witness gives lower bounds for the maximum and uniform average. -/
theorem maximum_and_average_lower {p r : ℕ} (hp : p.Prime) (hpr : p ≤ r) :
    let C := (p ^ 2 + r).choose r
    C ≤ Finset.univ.sup (fun w : Fin (p + r) → Bool => leastRealization w) ∧
      (C : ℚ) / (2 : ℚ) ^ (p + r) ≤
        (∑ w : Fin (p + r) → Bool, (leastRealization w : ℚ)) / (2 : ℚ) ^ (p + r) := by
  intro C
  let w := zeroThenOnes p r
  have h := prime_zero_block_leastRealization_lower hp hpr
  constructor
  · have hmax : leastRealization w ≤ Finset.univ.sup
          (fun word : Fin (p + r) → Bool => leastRealization word) :=
      Finset.le_sup (Finset.mem_univ w)
    exact h.trans hmax
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hC : (C : ℚ) ≤ (leastRealization w : ℚ) := by exact_mod_cast h
    exact hC.trans (Finset.single_le_sum
      (f := fun word : Fin (p + r) → Bool => (leastRealization word : ℚ))
      (fun _ _ => by positivity) (Finset.mem_univ w))

end BinaryDivisibilityPatterns
