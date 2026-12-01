import Mathlib

/-!
# A planar injectivity theorem with positive partial derivatives

Between two points with equal first output, the first-coordinate level set
is a differentiable graph over the interval of first inputs. If the second
outputs were equal as well, Rolle's theorem would give a nonzero vector
in the kernel of the derivative.

[MathOverflow question 429122](https://mathoverflow.net/questions/429122)
-/

namespace PositiveJacobianPlaneInjective

open Set Filter
open scoped Topology

private theorem realMap_apply_one (L : ℝ →L[ℝ] ℝ) (x : ℝ) :
    L x = x * L 1 := by
  simpa [smul_eq_mul] using L.map_smul x (1 : ℝ)

private theorem realMap_invertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let M : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [realMap_apply_one L (M x)]
    change ((L 1)⁻¹ * x) * L 1 = x
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [realMap_apply_one L x]
    change (L 1)⁻¹ * (x * L 1) = x
    field_simp

private noncomputable def levelOrdinate (f : ℝ × ℝ → ℝ) (c x : ℝ) : ℝ := by
  classical
  exact if h : ∃ y, f (x, y) = c then Classical.choose h else 0

private theorem levelOrdinate_spec {f : ℝ × ℝ → ℝ} {c x : ℝ}
    (h : ∃ y, f (x, y) = c) : f (x, levelOrdinate f c x) = c := by
  classical
  unfold levelOrdinate
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem levelOrdinate_unique {f : ℝ × ℝ → ℝ} {c x y : ℝ}
    (hmono : StrictMono (fun t ↦ f (x, t))) (h : f (x, y) = c) :
    levelOrdinate f c x = y :=
  hmono.injective ((levelOrdinate_spec ⟨y, h⟩).trans h.symm)

private theorem strictMono_horizontal {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hpartial : ∀ p, 0 < fderiv ℝ f p (1, 0)) (y : ℝ) :
    StrictMono (fun t ↦ f (t, y)) := by
  apply strictMono_of_deriv_pos
  intro x
  have h := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hfd := (hf.differentiable (by norm_num)).differentiableAt (x := (x, y))
  have hd : HasDerivAt (fun t ↦ f (t, y)) (fderiv ℝ f (x, y) (1, 0)) x :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq x h rfl
  rw [hd.deriv]
  exact hpartial _

private theorem strictMono_vertical {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hpartial : ∀ p, 0 < fderiv ℝ f p (0, 1)) (x : ℝ) :
    StrictMono (fun t ↦ f (x, t)) := by
  apply strictMono_of_deriv_pos
  intro y
  have h := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hfd := (hf.differentiable (by norm_num)).differentiableAt (x := (x, y))
  have hd : HasDerivAt (fun t ↦ f (x, t)) (fderiv ℝ f (x, y) (0, 1)) y :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq y h rfl
  rw [hd.deriv]
  exact hpartial _

private theorem levelOrdinate_local {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hpartial : ∀ p, 0 < fderiv ℝ f p (0, 1)) {c x : ℝ}
    (h : ∃ y, f (x, y) = c) :
    DifferentiableAt ℝ (levelOrdinate f c) x ∧
      (fun t ↦ f (t, levelOrdinate f c t)) =ᶠ[𝓝 x] (fun _ ↦ c) := by
  let p := (x, levelOrdinate f c x)
  have hAt : ContDiffAt ℝ 1 f p := hf.contDiffAt
  have hInv : (fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    realMap_invertible _ (hpartial p).ne'
  let ψ := hAt.implicitFunction (by norm_num) hInv
  have hψDiff : DifferentiableAt ℝ ψ x :=
    (hAt.contDiffAt_implicitFunction (by norm_num) hInv).differentiableAt (by norm_num)
  have hψSpec : ∀ᶠ t in 𝓝 x, f (t, ψ t) = c := by
    have he := hAt.eventually_apply_implicitFunction (by norm_num) hInv
    filter_upwards [he] with t ht
    exact ht.trans (levelOrdinate_spec h)
  have hEq : levelOrdinate f c =ᶠ[𝓝 x] ψ := by
    filter_upwards [hψSpec] with t ht
    exact levelOrdinate_unique (strictMono_vertical hf hpartial t) ht
  refine ⟨hψDiff.congr_of_eventuallyEq hEq, ?_⟩
  filter_upwards [hEq, hψSpec] with t ht hc
  simpa only [ht] using hc

private theorem no_equal_outputs_of_horizontal_lt {F : (ℝ × ℝ) → (ℝ × ℝ)}
    (hF : ContDiff ℝ 1 F)
    (hleft : ∀ p, 0 < (fderiv ℝ F p (1, 0)).1)
    (hright : ∀ p, 0 < (fderiv ℝ F p (0, 1)).1)
    (hdet : ∀ p, (fderiv ℝ F p).toLinearMap.det ≠ 0)
    {p q : ℝ × ℝ} (hpq : p.1 < q.1) (he : F p = F q) : False := by
  let f (r : ℝ × ℝ) := (F r).1
  let c := f p
  let g (x : ℝ) := (F (x, levelOrdinate f c x)).2
  have hfirst : f q = c := congrArg Prod.fst he.symm
  have hf : ContDiff ℝ 1 f := hF.fst
  have hfderiv (r : ℝ × ℝ) (v : ℝ × ℝ) :
      fderiv ℝ f r v = (fderiv ℝ F r v).1 := by
    have hd := (hF.differentiable (by norm_num)).differentiableAt (x := r)
    rw [hd.hasFDerivAt.fst.fderiv]
    rfl
  have hL (r : ℝ × ℝ) : 0 < fderiv ℝ f r (1, 0) := by
    rw [hfderiv]
    exact hleft r
  have hR (r : ℝ × ℝ) : 0 < fderiv ℝ f r (0, 1) := by
    rw [hfderiv]
    exact hright r
  have hyorder : q.2 < p.2 := by
    by_contra hn
    have ht := strictMono_horizontal hf hL p.2 hpq
    have hs := (strictMono_vertical hf hR q.1).monotone (le_of_not_gt hn)
    exact (ht.trans_le hs).not_ge hfirst.le
  have hexists (x : ℝ) (hx : x ∈ Icc p.1 q.1) : ∃ y, f (x, y) = c := by
    have hlo : f (x, q.2) ≤ c :=
      ((strictMono_horizontal hf hL q.2).monotone hx.2).trans_eq hfirst
    have hhi : c ≤ f (x, p.2) :=
      (strictMono_horizontal hf hL p.2).monotone hx.1
    have hcont : Continuous (fun y ↦ f (x, y)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hyorder.le hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨y, hy⟩
  have hg : ContinuousOn g (Icc p.1 q.1) := by
    intro x hx
    have hloc := (levelOrdinate_local hf hR (hexists x hx)).1.continuousAt
    exact ((continuous_snd.comp hF.continuous).continuousAt.comp
      (continuousAt_id.prodMk hloc)).continuousWithinAt
  have hYp : levelOrdinate f c p.1 = p.2 :=
    levelOrdinate_unique (strictMono_vertical hf hR p.1) rfl
  have hYq : levelOrdinate f c q.1 = q.2 :=
    levelOrdinate_unique (strictMono_vertical hf hR q.1) hfirst
  have hgend : g p.1 = g q.1 := by
    simpa only [g, hYp, hYq] using congrArg Prod.snd he
  obtain ⟨x, hx, hg'⟩ := exists_deriv_eq_zero hpq hg hgend
  let y := levelOrdinate f c x
  let v := ((1 : ℝ), deriv (levelOrdinate f c) x)
  have hloc := levelOrdinate_local hf hR (hexists x (Ioo_subset_Icc_self hx))
  have hpath : HasDerivAt (fun t ↦ (t, levelOrdinate f c t)) v x :=
    (hasDerivAt_id x).prodMk hloc.1.hasDerivAt
  have hFD := (hF.differentiable (by norm_num)).differentiableAt (x := (x, y))
  have hcomp : HasDerivAt (fun t ↦ F (t, levelOrdinate f c t))
      (fderiv ℝ F (x, y) v) x := hFD.hasFDerivAt.comp_hasDerivAt_of_eq x hpath rfl
  have hd₁ := hcomp.hasFDerivAt.fst.hasDerivAt.deriv
  have hd₂ := hcomp.hasFDerivAt.snd.hasDerivAt.deriv
  have hconst : deriv (fun t ↦ f (t, levelOrdinate f c t)) x = 0 := by
    rw [hloc.2.deriv_eq, deriv_const]
  have hc₁ : (fderiv ℝ F (x, y) v).1 = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst'] using hd₁.symm.trans hconst
  have hc₂ : (fderiv ℝ F (x, y) v).2 = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_snd'] using hd₂.symm.trans hg'
  have hinj : Function.Injective (fderiv ℝ F (x, y)).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    exact hdet _ (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hzero : fderiv ℝ F (x, y) v = fderiv ℝ F (x, y) 0 := by
    rw [map_zero]
    exact Prod.ext hc₁ hc₂
  have hcontra := congrArg Prod.fst (hinj hzero)
  change (1 : ℝ) = 0 at hcontra
  exact one_ne_zero hcontra

/-- In two dimensions, positive partial derivatives in the first row and
a nowhere-zero Jacobian determinant imply global injectivity. -/
theorem injective_of_positive_first_row {F : (ℝ × ℝ) → (ℝ × ℝ)}
    (hF : ContDiff ℝ 1 F)
    (hleft : ∀ p, 0 < (fderiv ℝ F p (1, 0)).1)
    (hright : ∀ p, 0 < (fderiv ℝ F p (0, 1)).1)
    (hdet : ∀ p, (fderiv ℝ F p).toLinearMap.det ≠ 0) :
    Function.Injective F := by
  intro p q he
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact (no_equal_outputs_of_horizontal_lt hF hleft hright hdet h he).elim
  · let f (z : ℝ × ℝ) := (F z).1
    have hR (z : ℝ × ℝ) : 0 < fderiv ℝ f z (0, 1) := by
      have hd := (hF.differentiable (by norm_num)).differentiableAt (x := z)
      rw [hd.hasFDerivAt.fst.fderiv]
      exact hright z
    refine Prod.ext h ((strictMono_vertical hF.fst hR p.1).injective ?_)
    have hf : f (p.1, p.2) = f (q.1, q.2) := congrArg Prod.fst he
    simpa only [← h] using hf
  · exact (no_equal_outputs_of_horizontal_lt hF hleft hright hdet h he.symm).elim

end PositiveJacobianPlaneInjective
