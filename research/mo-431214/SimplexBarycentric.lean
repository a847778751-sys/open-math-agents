import Mathlib

/-!
# Barycentric integrals on a full-dimensional real simplex

Every barycentric coordinate has integral `volume(simplex) / number_of_vertices`.
Swapping two affine basis points preserves the simplex and its Haar measure.
-/

noncomputable section

namespace SimplexTrapezoid

open MeasureTheory MeasureTheory.Measure Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed simplex spanned by an affine basis. -/
def hull (b : AffineBasis ι ℝ E) : Set E := convexHull ℝ (Set.range b)

omit [FiniteDimensional ℝ E] in
theorem mem_hull_iff (b : AffineBasis ι ℝ E) (x : E) :
    x ∈ hull b ↔ ∀ i, 0 ≤ b.coord i x := by
  rw [hull, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw, hsum, rfl⟩ i
    by_cases hi : i ∈ s
    · rw [b.coord_apply_combination_of_mem hi hsum]
      exact hw _ hi
    · rw [b.coord_apply_combination_of_notMem hi hsum]
  · intro h
    exact ⟨univ, fun i => b.coord i x, fun i _ => h i, b.sum_coord_apply_eq_one x,
      b.affineCombination_coord_eq_self x⟩

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem isCompact_hull (b : AffineBasis ι ℝ E) : IsCompact (hull b) :=
  (Set.finite_range b).isCompact_convexHull ℝ

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem vertex_mem_hull (b : AffineBasis ι ℝ E) (i : ι) : b i ∈ hull b :=
  subset_convexHull ℝ (Set.range b) (Set.mem_range_self i)

private def exchange (b : AffineBasis ι ℝ E) (i j : ι) (x : E) : E :=
  x + (b.coord i x - b.coord j x) • (b j - b i)

private def exchangeLinear (b : AffineBasis ι ℝ E) (i j : ι) : E →ₗ[ℝ] E :=
  LinearMap.id + ((b.coord i).linear - (b.coord j).linear).smulRight (b j - b i)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private theorem exchange_decomp (b : AffineBasis ι ℝ E) (i j : ι) (x : E) :
    exchange b i j x = exchangeLinear b i j x + (b.coord i 0 - b.coord j 0) • (b j - b i) := by
  have h_i : b.coord i x = (b.coord i).linear x + b.coord i 0 :=
    congrFun (b.coord i).decomp x
  have h_j : b.coord j x = (b.coord j).linear x + b.coord j 0 :=
    congrFun (b.coord j).decomp x
  rw [exchange, h_i, h_j]
  simp only [exchangeLinear, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.sub_apply]
  module

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem coord_linear_exchange_vec (b : AffineBasis ι ℝ E) {i j : ι} (k : ι) :
    (b.coord k).linear (b j - b i) = (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  change (b.coord k).linear (b j -ᵥ b i) = _
  rw [(b.coord k).linearMap_vsub]
  simp [b.coord_apply]

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem coord_exchange (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) (k : ι) (x : E) :
    b.coord k (exchange b i j x) = b.coord (Equiv.swap i j k) x := by
  calc
    _ = (b.coord i x - b.coord j x) * (b.coord k).linear (b j - b i) + b.coord k x := by
      rw [exchange, add_comm]
      rw [← vadd_eq_add, (b.coord k).map_vadd, map_smul]
      rfl
    _ = _ := by
      rw [coord_linear_exchange_vec]
      by_cases hi : k = i
      · subst k
        simp [hij]
      by_cases hj : k = j
      · subst k
        simp [hi]
      · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne]

omit [FiniteDimensional ℝ E] in
private theorem exchange_involutive (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    Function.Involutive (exchange b i j) := by
  intro x
  apply b.ext_elem
  intro k
  rw [coord_exchange b hij, coord_exchange b hij, Equiv.swap_apply_self]

omit [FiniteDimensional ℝ E] in
private theorem exchange_preimage_hull (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    exchange b i j ⁻¹' hull b = hull b := by
  ext x
  change exchange b i j x ∈ hull b ↔ x ∈ hull b
  simp_rw [mem_hull_iff, coord_exchange b hij]
  constructor
  · intro h k
    obtain ⟨l, rfl⟩ := (Equiv.swap i j).surjective k
    exact h l
  · intro h k
    exact h (Equiv.swap i j k)

omit [FiniteDimensional ℝ E] in
private theorem exchangeLinear_involutive (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    Function.Involutive (exchangeLinear b i j) := by
  intro x
  let L := exchangeLinear b i j
  let t := (b.coord i 0 - b.coord j 0) • (b j - b i)
  have h (y : E) : L (L y + t) + t = y := by
    change exchangeLinear b i j (exchangeLinear b i j y + _) + _ = y
    rw [← exchange_decomp, ← exchange_decomp]
    exact exchange_involutive b hij y
  have ht : L t + t = 0 := by simpa only [map_zero, zero_add] using h 0
  simpa only [map_add, add_assoc, ht, add_zero] using h x

omit [FiniteDimensional ℝ E] in
private theorem abs_det_exchangeLinear (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) :
    |LinearMap.det (exchangeLinear b i j)| = 1 := by
  let L := exchangeLinear b i j
  have hL : L.comp L = LinearMap.id := LinearMap.ext (exchangeLinear_involutive b hij)
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hL, LinearMap.det_id]
  change |LinearMap.det L| = 1
  rcases eq_or_lt_of_le (abs_nonneg (LinearMap.det L)) with h | h
  · have hz : LinearMap.det L = 0 := abs_eq_zero.mp h.symm
    simp [hz] at hdet
  · have hsq : |LinearMap.det L| * |LinearMap.det L| = 1 := by rw [← abs_mul, hdet, abs_one]
    nlinarith

variable [MeasurableSpace E] [BorelSpace E]

private theorem exchange_measurePreserving (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j)
    (μ : Measure E) [IsAddHaarMeasure μ] : MeasurePreserving (exchange b i j) μ μ := by
  let L := exchangeLinear b i j
  let t := (b.coord i 0 - b.coord j 0) • (b j - b i)
  have habs : |LinearMap.det L| = 1 := abs_det_exchangeLinear b hij
  have hdet : LinearMap.det L ≠ 0 := by
    intro h
    simp [h] at habs
  have hL : MeasurePreserving L μ μ :=
    ⟨L.continuous_of_finiteDimensional.measurable, by
      rw [map_linearMap_addHaar_eq_smul_addHaar μ hdet, abs_inv, habs,
        inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hT : exchange b i j = (· + t) ∘ L := funext (exchange_decomp b i j)
  rw [hT]
  exact (measurePreserving_add_right μ t).comp hL

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_exchange (b : AffineBasis ι ℝ E) (i j : ι) : Continuous (exchange b i j) := by
  have h : exchange b i j =
      fun x => exchangeLinear b i j x + (b.coord i 0 - b.coord j 0) • (b j - b i) :=
    funext (exchange_decomp b i j)
  rw [h]
  exact (exchangeLinear b i j).continuous_of_finiteDimensional.add continuous_const

private def exchangeHomeomorph (b : AffineBasis ι ℝ E) {i j : ι} (hij : i ≠ j) : E ≃ₜ E where
  toEquiv := ⟨exchange b i j, exchange b i j, exchange_involutive b hij, exchange_involutive b hij⟩
  continuous_toFun := continuous_exchange b i j
  continuous_invFun := continuous_exchange b i j

private theorem integral_coord_eq (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ]
    (i j : ι) : (∫ x in hull b, b.coord i x ∂μ) = ∫ x in hull b, b.coord j x ∂μ := by
  by_cases hij : i = j
  · rw [hij]
  have h := (exchange_measurePreserving b hij μ).setIntegral_preimage_emb
    (exchangeHomeomorph b hij).measurableEmbedding (b.coord i) (hull b)
  rw [exchange_preimage_hull b hij] at h
  simp_rw [coord_exchange b hij, Equiv.swap_apply_left] at h
  exact h.symm

/-- Integrating a barycentric coordinate divides the simplex volume by its number of vertices. -/
theorem integral_coord (b : AffineBasis ι ℝ E) (μ : Measure E) [IsAddHaarMeasure μ] (i : ι) :
    (∫ x in hull b, b.coord i x ∂μ) = (μ (hull b)).toReal / Fintype.card ι := by
  have hint (j : ι) : IntegrableOn (b.coord j) (hull b) μ :=
    (b.coord j).continuous_of_finiteDimensional.continuousOn.integrableOn_compact (isCompact_hull b)
  have h := integral_finsetSum (s := (univ : Finset ι)) (fun j _ => hint j)
  simp_rw [b.sum_coord_apply_eq_one] at h
  have he : (∫ x in hull b, (1 : ℝ) ∂μ) =
      (Fintype.card ι : ℝ) * (∫ x in hull b, b.coord i x ∂μ) := by
    rw [h]
    simp_rw [integral_coord_eq b μ _ i, sum_const, card_univ, nsmul_eq_mul]
  rw [setIntegral_const, smul_eq_mul, mul_one] at he
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    positivity
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact he.symm

end SimplexTrapezoid
