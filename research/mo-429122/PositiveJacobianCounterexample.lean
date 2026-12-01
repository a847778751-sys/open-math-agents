import Mathlib

/-!
# A noninjective surjection whose Jacobian has positive entries

The planar map sends each angle to a ray with a translated origin.
The translation moves two opposite horizontal rays so their images
overlap, while the intermediate-value theorem covers every point off
the horizontal axis. A radial change of variables bounds the derivative
without losing surjectivity. The three-dimensional map adds the coordinate
average to each output and scales the planar perturbation so that every
partial derivative stays positive.

[MathOverflow question 429122](https://mathoverflow.net/questions/429122)
-/

namespace PositiveJacobianCounterexample

open Set Filter MeasureTheory
open scoped Topology Interval

private noncomputable def transitionSlope (y : ℝ) : ℝ :=
  -Real.sin (min Real.pi (max 0 y))

private theorem continuous_transitionSlope : Continuous transitionSlope :=
  (Real.continuous_sin.comp (continuous_const.min (continuous_const.max continuous_id))).neg

private noncomputable def transition (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, transitionSlope t

private theorem transition_hasDerivAt (y : ℝ) :
    HasDerivAt transition (transitionSlope y) y :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_transitionSlope.intervalIntegrable _ _)
    continuous_transitionSlope.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_transitionSlope.continuousAt

private theorem contDiff_transition : ContDiff ℝ 1 transition := by
  apply contDiff_one_iff_deriv.2
  refine ⟨fun y ↦ (transition_hasDerivAt y).differentiableAt, ?_⟩
  simpa only [funext fun y ↦ (transition_hasDerivAt y).deriv] using continuous_transitionSlope

private theorem slope_nonpos_mul_sin (y : ℝ) : transitionSlope y * Real.sin y ≤ 0 := by
  unfold transitionSlope
  rcases le_or_gt y 0 with h | h
  · simp [max_eq_left h, min_eq_right Real.pi_pos.le]
  · rcases le_or_gt y Real.pi with h' | h'
    · rw [max_eq_right h.le, min_eq_right h', neg_mul]
      exact neg_nonpos.mpr (mul_self_nonneg _)
    · simp [max_eq_right h.le, min_eq_left h'.le]

private theorem slope_abs_le_one (y : ℝ) : |transitionSlope y| ≤ 1 := by
  simpa only [transitionSlope, abs_neg] using Real.abs_sin_le_one _

private theorem transition_nonpos {y : ℝ} (hy : y ≤ 0) : transition y = 0 := by
  calc
    _ = ∫ t in (0 : ℝ)..y, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hy] at ht
      have ht0 : t ≤ 0 := ht.2
      simp [transitionSlope, max_eq_left ht0, min_eq_right Real.pi_pos.le]
    _ = _ := by simp

private theorem transition_pi : transition Real.pi = -2 := by
  calc
    _ = ∫ t in (0 : ℝ)..Real.pi, -Real.sin t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le Real.pi_pos.le] at ht
      simp [transitionSlope, max_eq_right ht.1, min_eq_right ht.2]
    _ = _ := by
      rw [intervalIntegral.integral_neg, integral_sin]
      norm_num [Real.cos_zero, Real.cos_pi]

private theorem transition_two_pi : transition (2 * Real.pi) = -2 := by
  have hzero : (∫ t in Real.pi..(2 * Real.pi), transitionSlope t) = 0 := by
    calc
      _ = ∫ t in Real.pi..(2 * Real.pi), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have ht0 : 0 ≤ t := Real.pi_pos.le.trans ht.1
        simp [transitionSlope, max_eq_right ht0, min_eq_left ht.1]
      _ = _ := by simp
  change (∫ t in (0 : ℝ)..(2 * Real.pi), transitionSlope t) = -2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_transitionSlope.intervalIntegrable 0 Real.pi)
    (continuous_transitionSlope.intervalIntegrable Real.pi (2 * Real.pi)),
    hzero, add_zero]
  exact transition_pi

private noncomputable def radius (x : ℝ) : ℝ :=
  x + Real.sqrt (1 + x^2)

private noncomputable def radiusSlope (x : ℝ) : ℝ :=
  1 + x / Real.sqrt (1 + x^2)

private theorem abs_lt_radical (x : ℝ) : |x| < Real.sqrt (1 + x^2) := by
  apply (Real.lt_sqrt (abs_nonneg _)).2
  rw [sq_abs]
  linarith

private theorem radius_pos (x : ℝ) : 0 < radius x := by
  unfold radius
  linarith [abs_lt_radical x, neg_le_abs x]

private theorem radius_le (x : ℝ) : radius x ≤ 1 + 2 * |x| := by
  have hroot : Real.sqrt (1 + x^2) ≤ 1 + |x| := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_abs x, abs_nonneg x]
  unfold radius
  linarith [le_abs_self x]

private theorem radiusSlope_pos (x : ℝ) : 0 < radiusSlope x := by
  have hs : 0 < Real.sqrt (1 + x^2) := Real.sqrt_pos.2 (by positivity)
  have h : -1 < x / Real.sqrt (1 + x^2) := (lt_div_iff₀ hs).2 (by
    linarith [abs_lt_radical x, neg_le_abs x])
  unfold radiusSlope
  linarith

private theorem radiusSlope_abs_le (x : ℝ) : |radiusSlope x| ≤ 2 := by
  rw [abs_of_pos (radiusSlope_pos x), radiusSlope]
  have hs : 0 < Real.sqrt (1 + x^2) := Real.sqrt_pos.2 (by positivity)
  have h : x / Real.sqrt (1 + x^2) ≤ 1 := (div_le_iff₀ hs).2 (by
    linarith [abs_lt_radical x, le_abs_self x])
  linarith

private theorem radius_hasDerivAt (x : ℝ) : HasDerivAt radius (radiusSlope x) x := by
  have hf : HasDerivAt (fun y : ℝ ↦ 1 + y^2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  have h := (hasDerivAt_id x).add (hf.sqrt (by positivity))
  exact h.congr_deriv (by unfold radiusSlope; ring)

private theorem contDiff_radius : ContDiff ℝ 1 radius := by
  unfold radius
  exact contDiff_id.add ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x ↦ by positivity))

private theorem radius_onto_positive {r : ℝ} (hr : 0 < r) : ∃ x, radius x = r := by
  let x := (r - r⁻¹) / 2
  let z := (r + r⁻¹) / 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hs : 1 + x^2 = z^2 := by
    dsimp [x, z]
    field_simp [hr.ne']
    ring
  refine ⟨x, ?_⟩
  rw [radius, hs, Real.sqrt_sq hz]
  dsimp [x, z]
  ring

private noncomputable def planeMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (transition p.2 + radius p.1 * Real.cos p.2, radius p.1 * Real.sin p.2)

private theorem plane_preimage_at_angle (a b y : ℝ) (hs : Real.sin y ≠ 0)
    (hr : 0 < b / Real.sin y)
    (h : (a - transition y) * Real.sin y = b * Real.cos y) :
    ∃ x, planeMap (x, y) = (a, b) := by
  obtain ⟨x, hx⟩ := radius_onto_positive hr
  refine ⟨x, Prod.ext ?_ ?_⟩
  · change transition y + radius x * Real.cos y = a
    have he : (a - transition y) = b * Real.cos y / Real.sin y :=
      (eq_div_iff hs).2 h
    rw [hx]
    linarith only [he, div_mul_eq_mul_div₀ b (Real.cos y) (Real.sin y)]
  · change radius x * Real.sin y = b
    rw [hx, div_mul_cancel₀ _ hs]

private theorem plane_surjective : Function.Surjective planeMap := by
  rintro ⟨a, b⟩
  let k (y : ℝ) := (a - transition y) * Real.sin y - b * Real.cos y
  have hk : Continuous k :=
    ((continuous_const.sub contDiff_transition.continuous).mul Real.continuous_sin).sub
      (continuous_const.mul Real.continuous_cos)
  rcases lt_trichotomy 0 b with hb | hb | hb
  · have h0 : k 0 = -b := by simp [k]
    have hπ : k Real.pi = b := by simp [k]
    have hmem : (0 : ℝ) ∈ Icc (k 0) (k Real.pi) := by rw [h0, hπ]; exact ⟨by linarith, hb.le⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc Real.pi_pos.le hk.continuousOn hmem
    have hy' : y ∈ Ioo (0 : ℝ) Real.pi := by
      refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
      · intro h; rw [← h, h0] at hy0; linarith
      · intro h; rw [h, hπ] at hy0; linarith
    have hs := Real.sin_pos_of_mem_Ioo hy'
    obtain ⟨x, hx⟩ := plane_preimage_at_angle a b y hs.ne' (div_pos hb hs)
      (sub_eq_zero.mp hy0)
    exact ⟨(x, y), hx⟩
  · subst b
    rcases lt_or_ge (-2 : ℝ) a with ha | ha
    · obtain ⟨x, hx⟩ := radius_onto_positive (show 0 < a + 2 by linarith)
      refine ⟨(x, 2 * Real.pi), Prod.ext ?_ ?_⟩
      · simp [planeMap, transition_two_pi, hx]
      · simp [planeMap]
    · obtain ⟨x, hx⟩ := radius_onto_positive (show 0 < -a by linarith)
      refine ⟨(x, -Real.pi), Prod.ext ?_ ?_⟩
      · simp [planeMap, transition_nonpos (neg_nonpos.mpr Real.pi_pos.le), hx]
      · simp [planeMap]
  · have hπ : k Real.pi = b := by simp [k]
    have h2π : k (2 * Real.pi) = -b := by simp [k]
    have hmem : (0 : ℝ) ∈ Icc (k Real.pi) (k (2 * Real.pi)) := by
      rw [hπ, h2π]
      exact ⟨hb.le, by linarith⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      hk.continuousOn hmem
    have hy' : y ∈ Ioo Real.pi (2 * Real.pi) := by
      refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
      · intro h; rw [← h, hπ] at hy0; linarith
      · intro h; rw [h, h2π] at hy0; linarith
    have hs0 := Real.sin_pos_of_pos_of_lt_pi
      (x := 2 * Real.pi - y) (by linarith [hy'.2]) (by linarith [hy'.1])
    rw [Real.sin_two_pi_sub] at hs0
    have hs : Real.sin y < 0 := by linarith
    obtain ⟨x, hx⟩ := plane_preimage_at_angle a b y hs.ne (div_pos_of_neg_of_neg hb hs)
      (sub_eq_zero.mp hy0)
    exact ⟨(x, y), hx⟩

private theorem plane_noninjective : ¬Function.Injective planeMap := by
  intro hinj
  obtain ⟨x, hx⟩ := radius_onto_positive (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨y, hy⟩ := radius_onto_positive (show (0 : ℝ) < 3 by norm_num)
  have h1 : planeMap (x, 0) = (1, 0) := by simp [planeMap, transition_nonpos le_rfl, hx]
  have h2 : planeMap (y, 2 * Real.pi) = (1, 0) := by norm_num [planeMap, transition_two_pi, hy]
  have hz := congrArg Prod.snd (hinj (h1.trans h2.symm))
  change (0 : ℝ) = 2 * Real.pi at hz
  linarith [Real.pi_pos]

private noncomputable def row2 (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def matrix2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (row2 a b).prod (row2 c d)

@[simp] private theorem row2_apply (a b : ℝ) (v : ℝ × ℝ) :
    row2 a b v = a * v.1 + b * v.2 := by
  simp [row2, smul_eq_mul]

@[simp] private theorem matrix2_apply (a b c d : ℝ) (v : ℝ × ℝ) :
    matrix2 a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [matrix2]

private theorem matrix2_injective {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    Function.Injective (matrix2 a b c d) := by
  intro u v huv
  have e₁ := congrArg Prod.fst huv
  have e₂ := congrArg Prod.snd huv
  simp only [matrix2_apply] at e₁ e₂
  have hu : (a * d - b * c) * (u.1 - v.1) = 0 := by
    linear_combination d * e₁ - b * e₂
  have hv : (a * d - b * c) * (u.2 - v.2) = 0 := by
    linear_combination a * e₂ - c * e₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left h))

private noncomputable def planeJac (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  matrix2 (radiusSlope p.1 * Real.cos p.2) (transitionSlope p.2 - radius p.1 * Real.sin p.2)
    (radiusSlope p.1 * Real.sin p.2) (radius p.1 * Real.cos p.2)

private theorem plane_hasFDerivAt (p : ℝ × ℝ) : HasFDerivAt planeMap (planeJac p) p := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hr := (radius_hasDerivAt p.1).comp_hasFDerivAt p hx
  have hf := (transition_hasDerivAt p.2).comp_hasFDerivAt p hy
  have hc := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hy
  have hs := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hy
  refine ((hf.add (hr.mul hc)).prodMk (hr.mul hs)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [planeJac, smul_eq_mul] <;> ring

private theorem contDiff_planeMap : ContDiff ℝ 1 planeMap := by
  have hr := contDiff_radius.comp (contDiff_fst : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ))
  have htr := contDiff_transition.comp (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ))
  have hc := Real.contDiff_cos.comp (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ))
  have hs := Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ))
  exact (htr.add (hr.mul hc)).prodMk (hr.mul hs)

private theorem planeJac_injective (p : ℝ × ℝ) : Function.Injective (planeJac p) := by
  unfold planeJac
  apply matrix2_injective
  have htrig := Real.sin_sq_add_cos_sq p.2
  have hfactor :
      radiusSlope p.1 * Real.cos p.2 * (radius p.1 * Real.cos p.2) -
        (transitionSlope p.2 - radius p.1 * Real.sin p.2) * (radiusSlope p.1 * Real.sin p.2) =
      radiusSlope p.1 * (radius p.1 - transitionSlope p.2 * Real.sin p.2) := by
    calc
      _ = radiusSlope p.1 *
          (radius p.1 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) -
            transitionSlope p.2 * Real.sin p.2) := by ring
      _ = _ := by rw [htrig, mul_one]
  rw [hfactor]
  exact (mul_pos (radiusSlope_pos p.1)
    (sub_pos.mpr ((slope_nonpos_mul_sin p.2).trans_lt (radius_pos p.1)))).ne'

private theorem planeJac_bounds (p v : ℝ × ℝ) :
    |(planeJac p v).1| ≤ 2 * |v.1| + (2 + 2 * |p.1|) * |v.2| ∧
      |(planeJac p v).2| ≤ 2 * |v.1| + (2 + 2 * |p.1|) * |v.2| := by
  have hprod (r z : ℝ) (hz : |z| ≤ 1) : |r * z| ≤ |r| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (abs_nonneg r)
  have ha := (hprod (radiusSlope p.1) _ (Real.abs_cos_le_one p.2)).trans (radiusSlope_abs_le p.1)
  have hc := (hprod (radiusSlope p.1) _ (Real.abs_sin_le_one p.2)).trans (radiusSlope_abs_le p.1)
  have hr : |radius p.1| ≤ 1 + 2 * |p.1| := by
    rw [abs_of_pos (radius_pos p.1)]
    exact radius_le p.1
  have hd : |radius p.1 * Real.cos p.2| ≤ 2 + 2 * |p.1| := by
    have := (hprod (radius p.1) _ (Real.abs_cos_le_one p.2)).trans hr
    linarith
  have hb : |transitionSlope p.2 - radius p.1 * Real.sin p.2| ≤ 2 + 2 * |p.1| := by
    calc
      _ ≤ |transitionSlope p.2| + |radius p.1 * Real.sin p.2| := by
        simpa only [abs_neg, sub_eq_add_neg] using
          abs_add_le (transitionSlope p.2) (-(radius p.1 * Real.sin p.2))
      _ ≤ 1 + (1 + 2 * |p.1|) :=
        add_le_add (slope_abs_le_one p.2) ((hprod (radius p.1) _ (Real.abs_sin_le_one p.2)).trans hr)
      _ = _ := by ring
  have hrow (a b : ℝ) (h₁ : |a| ≤ 2) (h₂ : |b| ≤ 2 + 2 * |p.1|) :
      |a * v.1 + b * v.2| ≤ 2 * |v.1| + (2 + 2 * |p.1|) * |v.2| := by
    calc
      _ ≤ |a * v.1| + |b * v.2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  simpa only [planeJac, matrix2_apply] using
    And.intro (hrow _ _ ha hb) (hrow _ _ hc hd)

private noncomputable def radialBase (p : ℝ × ℝ) : ℝ := 1 + p.1^2 + p.2^2

private theorem radialBase_ge_one (p : ℝ × ℝ) : 1 ≤ radialBase p := by
  unfold radialBase
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private theorem radialBase_pos (p : ℝ × ℝ) : 0 < radialBase p :=
  one_pos.trans_le (radialBase_ge_one p)

private noncomputable def radialScale (p : ℝ × ℝ) : ℝ := radialBase p ^ (-(1 / 4 : ℝ))

private theorem radialScale_pos (p : ℝ × ℝ) : 0 < radialScale p :=
  Real.rpow_pos_of_pos (radialBase_pos p) _

private theorem radialScale_le_one (p : ℝ × ℝ) : radialScale p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (radialBase_ge_one p) (by norm_num)

private theorem radialScale_sq (p : ℝ × ℝ) :
    (radialScale p)^2 = (Real.sqrt (radialBase p))⁻¹ := by
  unfold radialScale
  rw [← Real.rpow_mul_natCast (radialBase_pos p).le, show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2) by norm_num,
    Real.rpow_neg (radialBase_pos p).le, ← Real.sqrt_eq_rpow]

private noncomputable def squeezeMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (radialScale p * p.1, radialScale p * p.2)

private theorem squeezeMap_scaled_fst_le_one (p : ℝ × ℝ) :
    radialScale p * |(squeezeMap p).1| ≤ 1 := by
  change radialScale p * |radialScale p * p.1| ≤ 1
  rw [abs_mul, abs_of_pos (radialScale_pos p), ← mul_assoc, ← sq, radialScale_sq]
  have hroot := Real.sqrt_pos.2 (radialBase_pos p)
  have habs : |p.1| ≤ Real.sqrt (radialBase p) := by
    apply (Real.le_sqrt (abs_nonneg _) (radialBase_pos p).le).2
    rw [sq_abs]
    unfold radialBase
    nlinarith [sq_nonneg p.2]
  rw [inv_mul_le_iff₀ hroot, mul_one]
  exact habs

private theorem squeezeMap_surjective : Function.Surjective squeezeMap := by
  intro p
  let s := p.1^2 + p.2^2
  let c := (s + Real.sqrt (s^2 + 4)) / 2
  let a := Real.sqrt c
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := Real.sqrt_pos.2 hc
  have ha2 : a^2 = c := Real.sq_sqrt hc.le
  have hsquare : c^2 = 1 + c * s := by
    have he := Real.sq_sqrt (show 0 ≤ s^2 + 4 by positivity)
    dsimp [c]
    nlinarith only [he]
  let w := (a * p.1, a * p.2)
  have hwbase : radialBase w = c^2 := by
    rw [hsquare, radialBase]
    change 1 + (a * p.1)^2 + (a * p.2)^2 = 1 + c * (p.1^2 + p.2^2)
    rw [mul_pow, mul_pow, ha2]
    ring
  have hwscale : radialScale w = a⁻¹ := by
    unfold radialScale
    rw [hwbase, ← Real.rpow_natCast_mul hc.le,
      show (2 : ℕ) * (-(1 / 4 : ℝ)) = -(1 / 2) by norm_num,
      Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  refine ⟨w, ?_⟩
  rw [squeezeMap, hwscale]
  apply Prod.ext
  · change a⁻¹ * (a * p.1) = p.1
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · change a⁻¹ * (a * p.2) = p.2
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private noncomputable def radialCoefficient (p : ℝ × ℝ) : ℝ :=
  radialScale p / (2 * radialBase p)

private theorem radialCoefficient_pos (p : ℝ × ℝ) : 0 < radialCoefficient p :=
  div_pos (radialScale_pos p) (mul_pos (by norm_num) (radialBase_pos p))

private theorem radialCoefficient_scale (p : ℝ × ℝ) :
    radialCoefficient p * (2 * radialBase p) = radialScale p :=
  div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (radialBase_pos p).ne')

private noncomputable def squeezeJac (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  matrix2 (radialScale p - radialCoefficient p * p.1^2) (-radialCoefficient p * p.1 * p.2)
    (-radialCoefficient p * p.1 * p.2) (radialScale p - radialCoefficient p * p.2^2)

private theorem radialScale_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt radialScale
      (row2 (-radialCoefficient p * p.1) (-radialCoefficient p * p.2)) p := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hb : HasFDerivAt radialBase (row2 (2*p.1) (2*p.2)) p := by
    refine (((hx.pow 2).const_add 1).add (hy.pow 2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
  refine (hb.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (radialBase_pos p).ne')).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [row2_apply, smul_apply, smul_eq_mul]
  rw [Real.rpow_sub (radialBase_pos p), Real.rpow_one]
  unfold radialCoefficient radialScale
  ring

private theorem squeeze_hasFDerivAt (p : ℝ × ℝ) : HasFDerivAt squeezeMap (squeezeJac p) p := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have ha := radialScale_hasFDerivAt p
  refine ((ha.mul hx).prodMk (ha.mul hy)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [squeezeJac, smul_eq_mul] <;> ring

private theorem contDiff_squeezeMap : ContDiff ℝ 1 squeezeMap := by
  have hx : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hy : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have h : ContDiff ℝ 1 radialBase := (contDiff_const.add (hx.pow 2)).add (hy.pow 2)
  have ha : ContDiff ℝ 1 radialScale := h.rpow_const_of_ne (fun p ↦ (radialBase_pos p).ne')
  exact (ha.mul hx).prodMk (ha.mul hy)

private theorem squeezeJac_injective (p : ℝ × ℝ) : Function.Injective (squeezeJac p) := by
  unfold squeezeJac
  apply matrix2_injective
  have hfact :
      (radialScale p - radialCoefficient p * p.1^2) *
        (radialScale p - radialCoefficient p * p.2^2) -
        (-radialCoefficient p * p.1 * p.2) * (-radialCoefficient p * p.1 * p.2) =
      radialScale p * (radialScale p - radialCoefficient p * (p.1^2+p.2^2)) := by ring
  rw [hfact]
  apply mul_ne_zero (radialScale_pos p).ne'
  apply (sub_pos.mpr ?_).ne'
  rw [← radialCoefficient_scale p]
  apply mul_lt_mul_of_pos_left _ (radialCoefficient_pos p)
  unfold radialBase
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private theorem squeezeJac_bounds (p v : ℝ × ℝ) :
    |(squeezeJac p v).1| ≤ radialScale p * (|v.1| + |v.2|) ∧
      |(squeezeJac p v).2| ≤ radialScale p * (|v.1| + |v.2|) := by
  have hκ := radialCoefficient_pos p
  have hα := radialScale_pos p
  have hs := radialCoefficient_scale p
  have hdiag (x : ℝ) (hx : x^2 ≤ 2 * radialBase p) :
      |radialScale p - radialCoefficient p * x^2| ≤ radialScale p := by
    have hle := mul_le_mul_of_nonneg_left hx hκ.le
    rw [hs] at hle
    have hl : 0 ≤ radialCoefficient p * x^2 := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  have hxy : |p.1 * p.2| ≤ 2 * radialBase p := by
    unfold radialBase
    rw [abs_mul]
    nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2,
      sq_nonneg p.1, sq_nonneg p.2]
  have hoff : |-radialCoefficient p * p.1 * p.2| ≤ radialScale p := by
    rw [mul_assoc, abs_mul, abs_neg, abs_of_pos hκ, ← hs]
    exact mul_le_mul_of_nonneg_left hxy hκ.le
  have h₁ := hdiag p.1 (by unfold radialBase; nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have h₂ := hdiag p.2 (by unfold radialBase; nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hrow (a b : ℝ) (ha : |a| ≤ radialScale p) (hb : |b| ≤ radialScale p) :
      |a*v.1+b*v.2| ≤ radialScale p * (|v.1| + |v.2|) := by
    calc
      _ ≤ |a*v.1| + |b*v.2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  simpa only [squeezeJac, matrix2_apply] using
    And.intro (hrow _ _ h₁ hoff) (hrow _ _ hoff h₂)

private noncomputable def boundedPlaneMap : (ℝ × ℝ) → (ℝ × ℝ) :=
  planeMap ∘ squeezeMap

private noncomputable def boundedPlaneJac (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (planeJac (squeezeMap p)).comp (squeezeJac p)

private theorem boundedPlane_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt boundedPlaneMap (boundedPlaneJac p) p :=
  (plane_hasFDerivAt (squeezeMap p)).comp p (squeeze_hasFDerivAt p)

private theorem contDiff_boundedPlaneMap : ContDiff ℝ 1 boundedPlaneMap :=
  contDiff_planeMap.comp contDiff_squeezeMap

private theorem boundedPlane_surjective : Function.Surjective boundedPlaneMap :=
  plane_surjective.comp squeezeMap_surjective

private theorem boundedPlane_noninjective : ¬Function.Injective boundedPlaneMap := by
  intro hinj
  apply plane_noninjective
  intro p q hpq
  obtain ⟨u, hu⟩ := squeezeMap_surjective p
  obtain ⟨v, hv⟩ := squeezeMap_surjective q
  have he : boundedPlaneMap u = boundedPlaneMap v := by
    simpa only [boundedPlaneMap, Function.comp_apply, hu, hv] using hpq
  rw [← hu, ← hv, hinj he]

private theorem boundedPlaneJac_injective (p : ℝ × ℝ) :
    Function.Injective (boundedPlaneJac p) :=
  (planeJac_injective (squeezeMap p)).comp (squeezeJac_injective p)

private theorem boundedPlaneJac_bounds (p v : ℝ × ℝ) :
    |(boundedPlaneJac p v).1| ≤ 6 * (|v.1| + |v.2|) ∧
      |(boundedPlaneJac p v).2| ≤ 6 * (|v.1| + |v.2|) := by
  have hα := radialScale_le_one p
  have hx := squeezeMap_scaled_fst_le_one p
  obtain ⟨h₁, h₂⟩ := squeezeJac_bounds p v
  have hcoef : (2 + (2 + 2 * |(squeezeMap p).1|)) * radialScale p ≤ 6 := by
    linarith only [hα, hx, mul_comm (radialScale p) |(squeezeMap p).1|]
  have h := planeJac_bounds (squeezeMap p) (squeezeJac p v)
  have hfin :
      2 * |(squeezeJac p v).1| + (2 + 2 * |(squeezeMap p).1|) * |(squeezeJac p v).2| ≤
      6 * (|v.1|+|v.2|) := by
    calc
      _ ≤ 2 * (radialScale p * (|v.1|+|v.2|)) +
          (2 + 2 * |(squeezeMap p).1|) * (radialScale p * (|v.1|+|v.2|)) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = ((2 + (2 + 2 * |(squeezeMap p).1|)) * radialScale p) * (|v.1|+|v.2|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  exact ⟨h.1.trans hfin, h.2.trans hfin⟩

private abbrev Three := Fin 3 → ℝ
private abbrev Split := ℝ × (ℝ × ℝ)

private noncomputable def coordinate (i : Fin 3) : Three →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def splitInput : Three →L[ℝ] Split :=
  (((1 / 3 : ℝ) • (coordinate 0 + coordinate 1 + coordinate 2))).prod
    ((coordinate 0 - coordinate 2).prod (coordinate 1 - coordinate 2))

@[simp] private theorem splitInput_apply (x : Three) :
    splitInput x = ((x 0 + x 1 + x 2) / 3, (x 0 - x 2, x 1 - x 2)) := by
  simp [splitInput, coordinate, smul_eq_mul, div_eq_mul_inv, mul_comm]
  ring

private theorem splitInput_surjective : Function.Surjective splitInput := by
  rintro ⟨t, u, v⟩
  refine ⟨![t + (2*u-v)/3, t + (2*v-u)/3, t - (u+v)/3], ?_⟩
  rw [splitInput_apply]
  apply Prod.ext
  · simp
    ring
  · apply Prod.ext <;> simp <;> ring

private theorem splitInput_injective : Function.Injective splitInput := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun p : Split ↦ p.2.1) h
  have h₃ := congrArg (fun p : Split ↦ p.2.2) h
  simp only [splitInput_apply] at h₁ h₂ h₃
  have ha : x 0 = y 0 := by linarith only [h₁, h₂, h₃]
  have hb : x 1 = y 1 := by linarith only [h₁, h₂, h₃]
  have hc : x 2 = y 2 := by linarith only [h₁, h₂, h₃]
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private noncomputable def applyPlaneInSplit (p : Split) : Split :=
  (p.1, boundedPlaneMap p.2)

private noncomputable def splitPlaneJac (p : Split) : Split →L[ℝ] Split :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((boundedPlaneJac p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private theorem split_plane_hasFDerivAt (p : Split) :
    HasFDerivAt applyPlaneInSplit (splitPlaneJac p) p :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)).prodMk
    ((boundedPlane_hasFDerivAt p.2).comp p
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)))

private theorem split_plane_surjective : Function.Surjective applyPlaneInSplit := by
  intro p
  obtain ⟨q, hq⟩ := boundedPlane_surjective p.2
  exact ⟨(p.1, q), Prod.ext rfl hq⟩

private theorem splitPlaneJac_injective (p : Split) :
    Function.Injective (splitPlaneJac p) := by
  intro u v h
  have h₁ := congrArg (fun z : Split ↦ z.1) h
  have h₂ := congrArg (fun z : Split ↦ z.2) h
  change u.1 = v.1 at h₁
  change boundedPlaneJac p.2 u.2 = boundedPlaneJac p.2 v.2 at h₂
  exact Prod.ext h₁ (boundedPlaneJac_injective p.2 h₂)

private noncomputable def mergeOutput : Split →L[ℝ] Three :=
  let t := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let w := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  ContinuousLinearMap.pi ![
    t + (1 / 100 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp w,
    t + (1 / 100 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp w,
    t]

@[simp] private theorem mergeOutput_zero (p : Split) :
    mergeOutput p 0 = p.1 + (1 / 100 : ℝ) * p.2.1 := by
  simp [mergeOutput, smul_eq_mul]

@[simp] private theorem mergeOutput_one (p : Split) :
    mergeOutput p 1 = p.1 + (1 / 100 : ℝ) * p.2.2 := by
  simp [mergeOutput, smul_eq_mul]

@[simp] private theorem mergeOutput_two (p : Split) :
    mergeOutput p 2 = p.1 := by
  simp [mergeOutput]

private theorem mergeOutput_surjective : Function.Surjective mergeOutput := by
  intro y
  refine ⟨(y 2, (100 * (y 0 - y 2), 100 * (y 1 - y 2))), ?_⟩
  funext i
  fin_cases i <;> simp

private theorem mergeOutput_injective : Function.Injective mergeOutput := by
  intro p q h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp only [mergeOutput_zero, mergeOutput_one, mergeOutput_two] at h₀ h₁ h₂
  exact Prod.ext h₂ (Prod.ext (by linarith only [h₀, h₂]) (by linarith only [h₁, h₂]))

/-- The three-dimensional map obtained by adding a small planar perturbation
to the coordinate average. -/
noncomputable def counterexample (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mergeOutput (applyPlaneInSplit (splitInput x))

private noncomputable def counterexampleJac (x : Three) : Three →L[ℝ] Three :=
  mergeOutput.comp ((splitPlaneJac (splitInput x)).comp splitInput)

private theorem counterexample_hasFDerivAt (x : Three) :
    HasFDerivAt counterexample (counterexampleJac x) x :=
  (mergeOutput.hasFDerivAt (x := applyPlaneInSplit (splitInput x))).comp x
    ((split_plane_hasFDerivAt (splitInput x)).comp x (splitInput.hasFDerivAt (x := x)))

private theorem counterexample_surjective : Function.Surjective counterexample :=
  mergeOutput_surjective.comp (split_plane_surjective.comp splitInput_surjective)

private theorem counterexample_noninjective : ¬Function.Injective counterexample := by
  intro h
  apply boundedPlane_noninjective
  intro u v huv
  obtain ⟨x, hx⟩ := splitInput_surjective (0, u)
  obtain ⟨y, hy⟩ := splitInput_surjective (0, v)
  have he : counterexample x = counterexample y := by
    unfold counterexample
    rw [hx, hy]
    simp only [applyPlaneInSplit, huv]
  have hp := congrArg splitInput (h he)
  rw [hx, hy] at hp
  exact congrArg Prod.snd hp

private theorem contDiff_counterexample : ContDiff ℝ 1 counterexample :=
  mergeOutput.contDiff.comp
    ((contDiff_fst.prodMk (contDiff_boundedPlaneMap.comp contDiff_snd)).comp splitInput.contDiff)

/-- Jacobian in the standard coordinate basis. -/
noncomputable def jacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ f x (Pi.single j 1) i

theorem jacobian_toMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobian f x = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ f x).toLinearMap := by
  ext i j
  simp [jacobian]

private theorem counterexample_det_ne_zero (x : Three) : (jacobian counterexample x).det ≠ 0 := by
  rw [jacobian_toMatrix, LinearMap.det_toMatrix, (counterexample_hasFDerivAt x).fderiv]
  intro h
  have hinj : Function.Injective (counterexampleJac x) :=
    mergeOutput_injective.comp ((splitPlaneJac_injective (splitInput x)).comp splitInput_injective)
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)

private theorem splitInput_basis (j : Fin 3) :
    (splitInput (Pi.single j 1)).1 = 1 / 3 ∧
      |(splitInput (Pi.single j 1)).2.1| + |(splitInput (Pi.single j 1)).2.2| ≤ 2 := by
  fin_cases j <;> norm_num [Pi.single_apply, Fin.ext_iff]

private theorem counterexample_jacobian_pos (x : Three) (i j : Fin 3) :
    0 < jacobian counterexample x i j := by
  unfold jacobian
  rw [(counterexample_hasFDerivAt x).fderiv]
  let w : Three := Pi.single j 1
  let p := (splitInput x).2
  let v := (splitInput w).2
  have hmean : (splitInput w).1 = 1 / 3 := (splitInput_basis j).1
  have gaps := (splitInput_basis j).2
  have hplane := boundedPlaneJac_bounds p v
  have hmass : 6 * (|v.1| + |v.2|) ≤ 12 := by linarith only [gaps]
  have h₁ := hplane.1.trans hmass
  have h₂ := hplane.2.trans hmass
  change 0 < mergeOutput ((splitInput w).1, boundedPlaneJac p v) i
  fin_cases i
  · change 0 < mergeOutput ((splitInput w).1, boundedPlaneJac p v) 0
    rw [mergeOutput_zero, hmean]
    linarith only [h₁, neg_le_abs (boundedPlaneJac p v).1]
  · change 0 < mergeOutput ((splitInput w).1, boundedPlaneJac p v) 1
    rw [mergeOutput_one, hmean]
    linarith only [h₂, neg_le_abs (boundedPlaneJac p v).2]
  · change 0 < mergeOutput ((splitInput w).1, boundedPlaneJac p v) 2
    rw [mergeOutput_two, hmean]
    norm_num

/-- In dimension three, a continuously differentiable surjection can have
strictly positive partial derivatives and a nonzero Jacobian determinant
at every point while being noninjective. -/
theorem exists_positive_jacobian_noninjective :
    ∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ 1 f ∧
      Function.Surjective f ∧ (∀ x i j, 0 < jacobian f x i j) ∧
      (∀ x, (jacobian f x).det ≠ 0) ∧ ¬Function.Injective f :=
  ⟨counterexample, contDiff_counterexample, counterexample_surjective, counterexample_jacobian_pos,
    counterexample_det_ne_zero, counterexample_noninjective⟩

open scoped BigOperators

private abbrev Space (n : ℕ) := Fin n → ℝ

private noncomputable def initLinear {n : ℕ} : Space (n + 1) →L[ℝ] Space n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.castSucc)

@[simp] private theorem initLinear_apply {n : ℕ} (x : Space (n + 1)) (i : Fin n) :
    initLinear x i = x i.castSucc := rfl

private noncomputable def snocLinear {n : ℕ} : (ℝ × Space n) →L[ℝ] Space (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases (ContinuousLinearMap.fst ℝ ℝ (Space n))
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))))

@[simp] private theorem snocLinear_apply {n : ℕ} (x : ℝ × Space n) :
    snocLinear x = Fin.snoc x.2 x.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocLinear]
  · simp [snocLinear]

private noncomputable def appendMap {n : ℕ} (f : Space n → Space n) (x : Space (n + 1)) :
    Space (n + 1) := snocLinear (x (Fin.last n), f (initLinear x))

private noncomputable def appendLinear {n : ℕ} (A : Space n →L[ℝ] Space n) :
    Space (n + 1) →L[ℝ] Space (n + 1) :=
  snocLinear.comp ((ContinuousLinearMap.proj (Fin.last n)).prod (A.comp initLinear))

@[simp] private theorem appendLinear_apply {n : ℕ} (A : Space n →L[ℝ] Space n)
    (x : Space (n + 1)) : appendLinear A x = Fin.snoc (A (initLinear x)) (x (Fin.last n)) := by
  simp [appendLinear]

private theorem appendMap_contDiff {n : ℕ} {f : Space n → Space n}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (appendMap f) :=
  snocLinear.contDiff.comp ((ContinuousLinearMap.proj (Fin.last n)).contDiff.prodMk
    (hf.comp initLinear.contDiff))

private theorem appendMap_hasFDerivAt {n : ℕ} {f : Space n → Space n}
    (hf : ContDiff ℝ 1 f) (x : Space (n + 1)) :
    HasFDerivAt (appendMap f) (appendLinear (fderiv ℝ f (initLinear x))) x := by
  have hd := (hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (initLinear x)).hasFDerivAt
  exact (snocLinear.hasFDerivAt (x := (x (Fin.last n), f (initLinear x)))).comp x
    (((ContinuousLinearMap.proj (Fin.last n)).hasFDerivAt (x := x)).prodMk
      (hd.comp x (initLinear.hasFDerivAt (x := x))))

private theorem appendMap_surjective {n : ℕ} {f : Space n → Space n} (hf : Function.Surjective f) :
    Function.Surjective (appendMap f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (initLinear y)
  refine ⟨Fin.snoc x (y (Fin.last n)), ?_⟩
  have eq : initLinear (Fin.snoc x (y (Fin.last n))) = x := by ext i; simp
  rw [appendMap, snocLinear_apply, Fin.snoc_last, eq, hx]
  exact Fin.snoc_init_self y

private theorem appendMap_noninjective {n : ℕ} {f : Space n → Space n} (hf : ¬ Function.Injective f) :
    ¬ Function.Injective (appendMap f) := by
  intro h
  apply hf
  intro x y eq
  have hx : initLinear (Fin.snoc x (0 : ℝ)) = x := by ext i; simp
  have hy : initLinear (Fin.snoc y (0 : ℝ)) = y := by ext i; simp
  have hxy : Fin.snoc x (0 : ℝ) = Fin.snoc y (0 : ℝ) := h (by simp [appendMap, hx, hy, eq])
  exact hx.symm.trans ((congrArg initLinear hxy).trans hy)

private theorem appendLinear_injective {n : ℕ} {A : Space n →L[ℝ] Space n}
    (hA : Function.Injective A) : Function.Injective (appendLinear A) := by
  intro x y eq
  have hEq := Fin.snoc_inj.mp (by simpa only [appendLinear_apply] using eq)
  have hi := hA hEq.1
  funext i
  refine Fin.lastCases hEq.2 (fun j => ?_) i
  have h := congrFun hi j
  simpa using h

private noncomputable def addCoordinateSum (n : ℕ) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i +
    (∑ j : Fin n, ContinuousLinearMap.proj j))

@[simp] private theorem addCoordinateSum_apply {n : ℕ} (x : Space n) (i : Fin n) :
    addCoordinateSum n x i = x i + ∑ j : Fin n, x j := by
  simp [addCoordinateSum]

private theorem addCoordinateSum_injective (n : ℕ) : Function.Injective (addCoordinateSum n) := by
  intro x y eq
  have eqSum := congrArg (fun x : Space n => ∑ i, x i) eq
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hx : ∑ i, x i = ∑ i, y i := by
    apply mul_left_cancel₀ hn
    simp [Finset.sum_add_distrib, nsmul_eq_mul] at eqSum
    nlinarith only [eqSum]
  funext i
  have he := congrFun eq i
  simpa [hx] using he

private theorem addCoordinateSum_surjective (n : ℕ) : Function.Surjective (addCoordinateSum n) := by
  intro y
  let c := (∑ j : Fin n, y j) / ((n : ℝ) + 1)
  refine ⟨fun j => y j - c, ?_⟩
  funext i
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  have hc : c * ((n : ℝ) + 1) = ∑ j : Fin n, y j := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith only [hc]

private theorem addCoordinateSum_pos {n : ℕ} {v : Space n} (h : ∀ i, 0 ≤ v i)
    (hp : ∃ j, 0 < v j) (i : Fin n) : 0 < addCoordinateSum n v i := by
  obtain ⟨j, hj⟩ := hp
  have hs := hj.trans_le (Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ j))
  rw [addCoordinateSum_apply]
  linarith [h i]

private theorem appendLinear_basis_pos {n : ℕ} {A : Space n →L[ℝ] Space n}
    (h : ∀ i j, 0 < A (Pi.single j 1) i) (j : Fin (n + 1)) :
    let v := appendLinear A (Pi.single j 1)
    (∀ i, 0 ≤ v i) ∧ ∃ i, 0 < v i := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hi : initLinear (Pi.single (Fin.last n) (1 : ℝ)) = 0 := by ext i; simp
    simp only [appendLinear_apply, hi, map_zero, Pi.single_eq_same]
    refine ⟨fun i => Fin.lastCases (by simp) (fun l => by simp) i, ⟨Fin.last n, by simp⟩⟩
  · have hi : initLinear (Pi.single k.castSucc (1 : ℝ)) = Pi.single k 1 := by
      ext i
      simp [Pi.single_apply]
    have hz : (Pi.single k.castSucc (1 : ℝ) : Space (n + 1)) (Fin.last n) = 0 := by simp
    simp only [appendLinear_apply, hi, hz]
    refine ⟨?_, ⟨k.castSucc, ?_⟩⟩
    · intro i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp
      · simpa only [Fin.snoc_castSucc] using (h l k).le
    · simpa only [Fin.snoc_castSucc] using h k k

private def HasPositiveExample (n : ℕ) : Prop :=
  ∃ f : Space n → Space n, ContDiff ℝ 1 f ∧ Function.Surjective f ∧
    (∀ x i j, 0 < jacobian f x i j) ∧ (∀ x, (jacobian f x).det ≠ 0) ∧ ¬ Function.Injective f

private theorem next_positive_example {n : ℕ} (hn : HasPositiveExample n) :
    HasPositiveExample (n + 1) := by
  obtain ⟨f, hf, hs, hp, hd, hi⟩ := hn
  let g := addCoordinateSum (n + 1) ∘ appendMap f
  refine ⟨g, (addCoordinateSum (n + 1)).contDiff.comp (appendMap_contDiff hf),
    (addCoordinateSum_surjective (n + 1)).comp (appendMap_surjective hs), ?_, ?_, ?_⟩
  · intro x i j
    have hF := (addCoordinateSum (n + 1)).hasFDerivAt.comp x (appendMap_hasFDerivAt hf x)
    have H := appendLinear_basis_pos (A := fderiv ℝ f (initLinear x)) (hp (initLinear x)) j
    change 0 < fderiv ℝ g x (Pi.single j 1) i
    rw [show fderiv ℝ g x = _ from hF.fderiv]
    exact addCoordinateSum_pos H.1 H.2 i
  · intro x
    have hF := (addCoordinateSum (n + 1)).hasFDerivAt.comp x (appendMap_hasFDerivAt hf x)
    rw [jacobian_toMatrix, LinearMap.det_toMatrix, show fderiv ℝ g x = _ from hF.fderiv]
    have hnz := hd (initLinear x)
    rw [jacobian_toMatrix, LinearMap.det_toMatrix] at hnz
    have hj : Function.Injective (fderiv ℝ f (initLinear x)) := by
      apply LinearMap.ker_eq_bot.mp
      by_contra h
      exact hnz (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
    have hinj := (addCoordinateSum_injective (n + 1)).comp (appendLinear_injective hj)
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)
  · intro hg
    exact appendMap_noninjective hi (fun _ _ h => hg (congrArg (addCoordinateSum (n + 1)) h))

/-- The counterexample exists in every dimension at least three. A lift appends
one identity coordinate and then adds the coordinate sum to every output. -/
theorem exists_positive_jacobian_noninjective_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 f ∧
      Function.Surjective f ∧ (∀ x i j, 0 < jacobian f x i j) ∧
      (∀ x, (jacobian f x).det ≠ 0) ∧ ¬Function.Injective f := by
  show HasPositiveExample n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => exact exists_positive_jacobian_noninjective
  | succ m ih => exact next_positive_example ih

end PositiveJacobianCounterexample
