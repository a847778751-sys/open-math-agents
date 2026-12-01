import Mathlib

/-!
# A variance identity for padded base expansions
-/

namespace PrimeRemainderDescents

open Finset
open scoped BigOperators

private theorem sum_cast_range (n : ℕ) :
    (∑ d ∈ range n, (d : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_sq_cast_range (n : ℕ) :
    (∑ d ∈ range n, (d : ℝ) ^ 2) = n * ((n : ℝ) - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_centered_word_sq {q : ℕ} (hq : 1 < q)
    (f : ℕ → ℝ) (hzero : ∑ d ∈ range q, f d = 0) (L : ℕ) :
    (q : ℝ) * (∑ w ∈ List.fixedLengthDigits hq L, (w.map f).sum ^ 2) =
      (q : ℝ) ^ L * L * ∑ d ∈ range q, (f d) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.fixedLengthDigits_succ_eq_disjiUnion, sum_disjiUnion]
    simp only [List.consFixedLengthDigits, List.cons.injEq, true_and, implies_true,
      Set.injOn_of_eq_iff_eq, sum_image, List.map_cons, List.sum_cons]
    rw [sum_comm]
    have split (v : ℝ) :
        (∑ d ∈ range q, (f d + v)^2) = (∑ d ∈ range q, (f d)^2) + q * v^2 := by
      calc
        _ = ∑ d ∈ range q, ((f d)^2 + f d * (2 * v) + v^2) := by
          apply sum_congr rfl
          intro d _
          ring
        _ = _ := by
          simp only [sum_add_distrib, ← sum_mul, hzero, zero_mul, add_zero, sum_const,
            card_range, nsmul_eq_mul]
    simp_rw [split]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, List.card_fixedLengthDigits, ← mul_sum]
    have hcombine :
        (q : ℝ) * ((q : ℝ) ^ L * (∑ d ∈ range q, (f d)^2) +
          q * (∑ w ∈ List.fixedLengthDigits hq L, (w.map f).sum^2)) =
        (q : ℝ) ^ (L + 1) * ((L : ℝ) + 1) * ∑ d ∈ range q, (f d)^2 := by
      rw [ih, pow_succ]
      ring
    exact_mod_cast hcombine

private theorem map_centered_sum (μ : ℝ) (w : List ℕ) :
    (w.map (fun d : ℕ ↦ (d : ℝ) - μ)).sum = w.sum - w.length * μ := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- The exact second central moment, summed over all numerals with L digit positions. -/
theorem digit_sum_variance {q : ℕ} (hq : 1 < q) (L : ℕ) :
    (∑ d ∈ range (q ^ L),
      (((q.digits d).sum : ℝ) - (q - 1) / 2 * L) ^ 2) =
        (q : ℝ) ^ L * L * ((q : ℝ)^2 - 1) / 12 := by
  let μ : ℝ := (q - 1) / 2
  let f (d : ℕ) : ℝ := d - μ
  have hfzero : ∑ d ∈ range q, f d = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_cast_range, μ]
    ring
  have hfsq : (∑ d ∈ range q, (f d)^2) = (q : ℝ) * ((q : ℝ)^2 - 1) / 12 := by
    calc
      _ = ∑ d ∈ range q, ((d : ℝ)^2 - (d : ℝ) * (2 * μ) + μ^2) := by
        apply sum_congr rfl
        intro d _
        dsimp [f]
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_range,
          nsmul_eq_mul, sum_sq_cast_range, sum_cast_range, μ]
        ring
  have hsum :
      (∑ w ∈ List.fixedLengthDigits hq L, (w.map f).sum ^ 2) =
        ∑ d ∈ range (q ^ L), (((q.digits d).sum : ℝ) - μ * L)^2 := by
    have hb := Nat.bijOn_ofDigits' hq L
    refine sum_nbij (Nat.ofDigits q) hb.1 hb.2.1 hb.2.2 (fun w hw ↦ ?_)
    have hw' := (List.mem_fixedLengthDigits_iff hq).1 hw
    rw [show f = fun d : ℕ ↦ (d : ℝ) - μ by rfl, map_centered_sum, hw'.1,
      Nat.sum_digits_ofDigits_eq_sum hq hw', mul_comm μ]
  have hmoment := sum_centered_word_sq hq f hfzero L
  rw [hsum, hfsq] at hmoment
  have hqreal : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  apply mul_left_cancel₀ hqreal
  rw [hmoment]
  ring

/-- The number of indices among the first n with gap d. -/
def gapMultiplicity (g : ℕ → ℕ) (n d : ℕ) : ℕ :=
  ((range n).filter (fun i ↦ g i = d)).card

/-- Absolute deviation from the mean digit sum of a uniform length-L numeral. -/
noncomputable def digitDeviation (q L d : ℕ) : ℝ :=
  |((q.digits d).sum : ℝ) - (q - 1) / 2 * L|

/-- A weighted multiplicity bound for gaps less than H controls their total digit
deviation by Cauchy--Schwarz and the exact variance of all padded numerals. -/
theorem short_gap_digit_deviation {q n H L : ℕ} (hq : 1 < q) (hH : H ≤ q ^ L)
    (g : ℕ → ℕ) (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ d < H, (gapMultiplicity g n d : ℝ) ≤ B * w d) :
    (∑ i ∈ (range n).filter (fun i ↦ g i < H), digitDeviation q L (g i)) ≤
      B * √(∑ d ∈ range H, (w d)^2) * √((q : ℝ)^L * L * ((q : ℝ)^2 - 1) / 12) := by
  let s := (range n).filter (fun i ↦ g i < H)
  have hmaps : ∀ i ∈ s, g i ∈ range H := fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2
  have hfiber (d : ℕ) (hd : d < H) :
      s.filter (fun i ↦ g i = d) = (range n).filter (fun i ↦ g i = d) := by
    ext i
    simp only [s, mem_filter, and_assoc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2 ▸ hd, h.2⟩⟩
  have hgroup :
      (∑ i ∈ s, digitDeviation q L (g i)) =
        ∑ d ∈ range H, (gapMultiplicity g n d : ℝ) * digitDeviation q L d := by
    rw [← sum_fiberwise_of_maps_to' hmaps]
    apply sum_congr rfl
    intro d hd
    rw [hfiber d (mem_range.mp hd), sum_const, nsmul_eq_mul, gapMultiplicity]
  rw [hgroup]
  have hvar :
      (∑ d ∈ range H, (digitDeviation q L d)^2) ≤
        (q : ℝ)^L * L * ((q : ℝ)^2 - 1) / 12 := by
    simp only [digitDeviation, sq_abs]
    rw [← digit_sum_variance hq L]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hH) (fun d _ _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ range H, (B * w d) * digitDeviation q L d := by
      apply sum_le_sum
      exact fun d hd ↦ mul_le_mul_of_nonneg_right (hw d (mem_range.mp hd)) (abs_nonneg _)
    _ = B * ∑ d ∈ range H, w d * digitDeviation q L d := by
      simp only [mul_assoc, mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) (Real.sqrt_nonneg _)

/-- Each digit is at most q − 1 and the digit length is controlled by the logarithm. -/
theorem digit_sum_le_log {q d : ℕ} (hq : 1 < q) :
    ((q.digits d).sum : ℝ) ≤ (q - 1) * (1 + Real.logb q d) := by
  by_cases hd : d = 0
  · subst d
    have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
    simpa using sub_nonneg.mpr hqreal
  have hsum : (q.digits d).sum ≤ (q - 1) * (q.digits d).length := by
    simpa [nsmul_eq_mul, mul_comm] using
      List.sum_le_card_nsmul (q.digits d) (q - 1)
        (fun v hv ↦ by have := Nat.digits_lt_base hq hv; omega)
  rw [Nat.length_digits q d hq hd] at hsum
  have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hsum' : ((q.digits d).sum : ℝ) ≤ (q - 1) * (Nat.log q d + 1) := by
    have ht : (↑((q.digits d).sum) : ℝ) ≤ ↑((q - 1) * (Nat.log q d + 1)) :=
      Nat.cast_le.mpr hsum
    rwa [Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_add, Nat.cast_one] at ht
  refine hsum'.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hqreal))
  have hnlog := Real.natLog_le_logb d q
  linarith

/-- A first moment of the gaps controls the total deviation beyond H. -/
theorem long_gap_digit_deviation {q H : ℕ} (hq : 1 < q) (hH : 0 < H)
    (g : ℕ → ℕ) (n L : ℕ) :
    (∑ i ∈ (range n).filter (fun i ↦ H ≤ g i), digitDeviation q L (g i)) ≤
      (((q - 1) * (1 + Real.logb q H + (L : ℝ) / 2) +
          (q - 1) / Real.log q) / H) * ∑ i ∈ range n, (g i : ℝ) := by
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
  have hlogq := Real.log_pos hqreal
  have hlogH : 0 ≤ Real.logb q H := Real.logb_nonneg hqreal (by exact_mod_cast hH)
  let A : ℝ := (q - 1) * (1 + Real.logb q H + (L : ℝ) / 2)
  let B : ℝ := (q - 1) / Real.log q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hqreal.le) hlogq.le
  have pointwise (d : ℕ) (hd : H ≤ d) : digitDeviation q L d ≤ (A + B) / H * d := by
    have hdreal : (H : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos := hHreal.trans_le hdreal
    have hdivpos := div_pos hdpos hHreal
    have hdiv1 : 1 ≤ (d : ℝ) / H := (le_div_iff₀ hHreal).2 (by simpa using hdreal)
    have hlog := (Real.log_le_sub_one_of_pos hdivpos).trans (sub_le_self _ zero_le_one)
    have hlog' : Real.logb q d - Real.logb q H ≤ ((d : ℝ) / H) / Real.log q := by
      rw [← Real.logb_div hdpos.ne' hHreal.ne', Real.logb]
      exact div_le_div_of_nonneg_right hlog hlogq.le
    have hdigits := digit_sum_le_log (d := d) hq
    have hcmp : Real.logb q d ≤ Real.logb q H + ((d : ℝ) / H) / Real.log q := by linarith
    have hcmp' := mul_le_mul_of_nonneg_left (add_le_add_left hcmp 1) (sub_nonneg.mpr hqreal.le)
    rw [add_comm (1 : ℝ)] at hdigits
    have hA' : A ≤ A * ((d : ℝ) / H) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv1 hA
    have heq : (A + B) / (H : ℝ) * d = A * (d / H) + B * (d / H) := by ring
    have htotal :
        ((q.digits d).sum : ℝ) + (q - 1) / 2 * L ≤ (A + B) / (H : ℝ) * d := by
      rw [heq]
      calc
        _ ≤ (q - 1) * (Real.logb q H + ((d : ℝ) / H) / Real.log q + 1) +
            (q - 1) / 2 * L := by
          exact add_le_add (hdigits.trans hcmp') le_rfl
        _ = A + B * (d / H) := by dsimp [A, B]; ring
        _ ≤ _ := add_le_add hA' le_rfl
    have hsum0 : (0 : ℝ) ≤ (q.digits d).sum := by positivity
    have hcenter0 : (0 : ℝ) ≤ ((q : ℝ) - 1) / 2 * L := by positivity
    rw [digitDeviation, abs_le]
    constructor <;> linarith only [htotal, hsum0, hcenter0]
  change _ ≤ (A + B) / (H : ℝ) * _
  rw [mul_sum]
  refine (sum_le_sum (fun i hi ↦ pointwise (g i) (mem_filter.mp hi).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ ↦ mul_nonneg (div_nonneg (add_nonneg hA hB) hHreal.le) (Nat.cast_nonneg _))

end PrimeRemainderDescents
