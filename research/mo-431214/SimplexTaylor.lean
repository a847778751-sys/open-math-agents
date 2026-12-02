import Mathlib

/-! The quadratic Taylor estimate along a segment for functions with Lipschitz derivative. -/

namespace SimplexTrapezoid

open MeasureTheory Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order Taylor remainder is at most half the Lipschitz constant of the
derivative times the squared displacement. -/
theorem abs_taylor_remainder_le {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {M : ℝ≥0}
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hL : LipschitzOnWith M f' s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - f' x (y - x)| ≤ (M : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let z (t : ℝ) := t • d + x
  let g (t : ℝ) := f (z t) - t * f' x d
  let G (t : ℝ) := (f' (z t) - f' x) d
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ s := by
    rw [show z t = AffineMap.lineMap x y t from (AffineMap.lineMap_apply_module' x y t).symm]
    exact hs.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hzDeriv (t : ℝ) : HasDerivAt z d t := by
    simpa [z] using ((hasDerivAt_id t).smul_const d).add_const x
  have hgDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (G t) t := by
    have h := (hf (z t) (hz t ht)).comp_hasDerivAt t (hzDeriv t)
    simpa [g, G, Function.comp_def, Pi.sub_def] using
      h.sub ((hasDerivAt_id t).mul_const (f' x d))
  have hzC : Continuous z := continuous_iff_continuousAt.mpr fun t => (hzDeriv t).continuousAt
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    ((hL.continuousOn.comp hzC.continuousOn hz).sub continuousOn_const).clm_apply continuousOn_const
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hi : IntervalIntegrable G volume 0 1 := hGc.intervalIntegrable_of_Icc hle
  have hind : (∫ t in (0 : ℝ)..1, G t) = f y - f x - f' x d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hle] using hgDeriv) hi]
    have hz0 : z 0 = x := by simp [z]
    have hz1 : z 1 = y := by simp [z, d]
    simp [g, hz0, hz1]
    ring
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖G t‖ ≤ ((M : ℝ) * ‖d‖ ^ 2) * t := by
    have he : z t - x = t • d := by simp [z]
    have hnorm : ‖f' (z t) - f' x‖ ≤ (M : ℝ) * (t * ‖d‖) := by
      simpa only [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
        hL.dist_le_mul (z t) (hz t ht) x hx
    calc
      ‖G t‖ ≤ ‖f' (z t) - f' x‖ * ‖d‖ := (f' (z t) - f' x).le_opNorm d
      _ ≤ ((M : ℝ) * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ((M : ℝ) * ‖d‖ ^ 2) * t := by ring
  change |f y - f x - f' x d| ≤ (M : ℝ) / 2 * ‖d‖ ^ 2
  rw [← hind, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, G t‖ ≤ ∫ t in (0 : ℝ)..1, ‖G t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ t in (0 : ℝ)..1, ((M : ℝ) * ‖d‖ ^ 2) * t := by
      apply intervalIntegral.integral_mono_on hle hi.norm
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      exact hbound
    _ = (M : ℝ) / 2 * ‖d‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring

end SimplexTrapezoid
