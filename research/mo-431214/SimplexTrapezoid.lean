import SimplexBarycentric
import SimplexTaylor

/-!
# Error of vertex quadrature over a simplex

This proves a dimension-independent error constant for the full-dimensional simplex rule
asked about in MathOverflow 431214. The estimate applies to functions with a Lipschitz
derivative on the simplex and in particular to functions with a bounded Hessian there.
-/

noncomputable section

namespace SimplexTrapezoid

open MeasureTheory MeasureTheory.Measure Finset
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace E] [BorelSpace E]

/-- The barycentric interpolant of the vertex values. -/
def interpolant (b : AffineBasis ι ℝ E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, b.coord i x * f (b i)

/-- The simplex trapezoidal rule is its volume times the average of the vertex values. -/
def vertexQuadrature (b : AffineBasis ι ℝ E) (μ : Measure E) (f : E → ℝ) : ℝ :=
  (μ (hull b)).toReal / Fintype.card ι * ∑ i, f (b i)

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_interpolant (b : AffineBasis ι ℝ E) (f : E → ℝ) :
    Continuous (interpolant b f) := by
  apply continuous_finsetSum
  intro i _
  exact (b.coord i).continuous_of_finiteDimensional.mul continuous_const

/-- Vertex quadrature integrates the affine interpolant exactly. -/
theorem integral_interpolant (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ]
    (f : E → ℝ) : (∫ x in hull b, interpolant b f x ∂μ) = vertexQuadrature b μ f := by
  have hint (i : ι) : IntegrableOn (fun x => b.coord i x * f (b i)) (hull b) μ :=
    ((b.coord i).continuous_of_finiteDimensional.mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_hull b)
  simp only [interpolant]
  rw [integral_finsetSum (s := (univ : Finset ι)) (fun i _ => hint i)]
  simp only [integral_mul_const, integral_coord b μ, vertexQuadrature, mul_sum]

omit [FiniteDimensional ℝ E] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
private theorem remainder_sum (b : AffineBasis ι ℝ E) (f : E → ℝ) (x : E)
    (L : E →L[ℝ] ℝ) : interpolant b f x - f x =
      ∑ i, b.coord i x * (f (b i) - f x - L (b i - x)) := by
  have hvec : ∑ i, b.coord i x • (b i - x) = 0 := by
    simp only [smul_sub, sum_sub_distrib]
    rw [b.linear_combination_coord_eq_self, ← sum_smul, b.sum_coord_apply_eq_one, one_smul, sub_self]
  have hlin : ∑ i, b.coord i x * L (b i - x) = 0 := by
    calc
      _ = L (∑ i, b.coord i x • (b i - x)) := by simp only [_root_.map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [hvec, map_zero]
  simp only [mul_sub, sum_sub_distrib, hlin, sub_zero, interpolant]
  rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_interpolant_sub_le (b : AffineBasis ι ℝ E) {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {M : ℝ≥0}
    (hf : ∀ x ∈ hull b, HasFDerivAt f (f' x) x) (hL : LipschitzOnWith M f' (hull b))
    {x : E} (hx : x ∈ hull b) :
    |interpolant b f x - f x| ≤ (M : ℝ) / 2 * Metric.diam (hull b) ^ 2 := by
  let C := (M : ℝ) / 2 * Metric.diam (hull b) ^ 2
  rw [remainder_sum b f x (f' x)]
  calc
    _ ≤ ∑ i, |b.coord i x * (f (b i) - f x - f' x (b i - x))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, b.coord i x * C := by
      apply sum_le_sum
      intro i _
      have hi := (mem_hull_iff b x).mp hx i
      rw [abs_mul, abs_of_nonneg hi]
      apply mul_le_mul_of_nonneg_left _ hi
      have hv := vertex_mem_hull b i
      have hd : ‖b i - x‖ ≤ Metric.diam (hull b) := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (isCompact_hull b).isBounded hv hx
      calc
        _ ≤ (M : ℝ) / 2 * ‖b i - x‖ ^ 2 :=
          abs_taylor_remainder_le (convex_convexHull ℝ _) hf hL hx hv
        _ ≤ C := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity)
    _ = C := by rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]

/-- The error is bounded by `volume × derivative Lipschitz constant × diameter² / 2`. -/
theorem abs_error_le (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {M : ℝ≥0}
    (hf : ∀ x ∈ hull b, HasFDerivAt f (f' x) x) (hL : LipschitzOnWith M f' (hull b)) :
    |(∫ x in hull b, f x ∂μ) - vertexQuadrature b μ f| ≤
      (μ (hull b)).toReal * ((M : ℝ) / 2 * Metric.diam (hull b) ^ 2) := by
  let C := (M : ℝ) / 2 * Metric.diam (hull b) ^ 2
  have hfc : ContinuousOn f (hull b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfint : IntegrableOn f (hull b) μ := hfc.integrableOn_compact (isCompact_hull b)
  have hIint : IntegrableOn (interpolant b f) (hull b) μ :=
    (continuous_interpolant b f).continuousOn.integrableOn_compact (isCompact_hull b)
  have hrint : IntegrableOn (fun x => ‖f x - interpolant b f x‖) (hull b) μ :=
    (hfint.sub hIint).norm
  have hCint : IntegrableOn (fun _ => C) (hull b) μ :=
    continuousOn_const.integrableOn_compact (isCompact_hull b)
  have hle : ∀ᵐ x ∂μ.restrict (hull b), ‖f x - interpolant b f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (isCompact_hull b).measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_interpolant_sub_le b hf hL hx
  rw [← integral_interpolant b μ, ← integral_sub hfint hIint, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in hull b, ‖f x - interpolant b f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in hull b, C ∂μ := integral_mono_ae hrint hCint hle
    _ = (μ (hull b)).toReal * C := by rw [setIntegral_const]; rfl

/-- A bound on the Hessian operator norm supplies the same trapezoidal error bound. -/
theorem abs_error_le_of_hessian (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] (E →L[ℝ] ℝ)} {M : ℝ≥0}
    (hf : ∀ x ∈ hull b, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ hull b, HasFDerivAt f' (f'' x) x) (hM : ∀ x ∈ hull b, ‖f'' x‖₊ ≤ M) :
    |(∫ x in hull b, f x ∂μ) - vertexQuadrature b μ f| ≤
      (μ (hull b)).toReal * ((M : ℝ) / 2 * Metric.diam (hull b) ^ 2) := by
  apply abs_error_le b μ hf
  exact (convex_convexHull ℝ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x hx => (hf' x hx).hasFDerivWithinAt) hM

/-- A uniform bound of squared diameter by a constant times `volume^(2/d)`
gives the volume rate `1 + 2/d`. -/
theorem abs_error_le_of_shape_bound (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {M : ℝ≥0}
    (hf : ∀ x ∈ hull b, HasFDerivAt f (f' x) x) (hL : LipschitzOnWith M f' (hull b))
    (d : ℕ) (K : ℝ)
    (hshape : Metric.diam (hull b) ^ 2 ≤ K * (μ (hull b)).toReal ^ (2 / (d : ℝ))) :
    |(∫ x in hull b, f x ∂μ) - vertexQuadrature b μ f| ≤
      ((M : ℝ) / 2 * K) * (μ (hull b)).toReal ^ (1 + 2 / (d : ℝ)) := by
  let V := (μ (hull b)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hm : 0 ≤ (M : ℝ) / 2 := by positivity
  calc
    _ ≤ V * ((M : ℝ) / 2 * Metric.diam (hull b) ^ 2) := abs_error_le b μ hf hL
    _ ≤ V * ((M : ℝ) / 2 * (K * V ^ (2 / (d : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshape hm) hV
    _ = _ := by
      change V * ((M : ℝ) / 2 * (K * V ^ (2 / (d : ℝ)))) =
        ((M : ℝ) / 2 * K) * V ^ (1 + 2 / (d : ℝ))
      rw [Real.rpow_add_of_nonneg hV zero_le_one (by positivity), Real.rpow_one]
      ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
private def euclideanSimplexBasis {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⟨s.points, s.independent, s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

/-- Lebesgue-volume version of the Hessian bound on an arbitrary `n`-simplex in `ℝⁿ`. -/
theorem abs_error_euclidean_simplex_of_hessian {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f'' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)} {M : ℝ≥0}
    (hf : ∀ x ∈ convexHull ℝ (Set.range s.points), HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ convexHull ℝ (Set.range s.points), HasFDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ convexHull ℝ (Set.range s.points), ‖f'' x‖₊ ≤ M) :
    |(∫ x in convexHull ℝ (Set.range s.points), f x) -
      (volume (convexHull ℝ (Set.range s.points))).toReal / (n + 1) * ∑ i, f (s.points i)| ≤
      (volume (convexHull ℝ (Set.range s.points))).toReal *
        ((M : ℝ) / 2 * Metric.diam (convexHull ℝ (Set.range s.points)) ^ 2) := by
  have hpoints : (euclideanSimplexBasis s : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) = s.points := rfl
  simpa only [vertexQuadrature, hull, hpoints, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one] using abs_error_le_of_hessian (euclideanSimplexBasis s) volume hf hf' hM

end SimplexTrapezoid
