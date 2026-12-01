import PositiveJacobianCounterexample
import PositiveJacobianPlaneInjective

/-!
# The sharp dimension threshold for MathOverflow 429122

All positive standard Jacobian entries and a nowhere-zero determinant force
injectivity in dimensions one and two. Starting in dimension three, the
counterexample can be lifted by appending an identity coordinate and applying
an invertible linear map whose matrix has positive entries.
-/

namespace FiniteJacobianClassification

open PositiveJacobianCounterexample

private abbrev Space (n : ℕ) := Fin n → ℝ

private theorem one_injective {f : Space 1 → Space 1} (hsmooth : ContDiff ℝ 1 f)
    (hpos : ∀ x i j, 0 < jacobian f x i j) : Function.Injective f := by
  let e : ℝ →L[ℝ] Space 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  let p : Space 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g := p ∘ f ∘ e
  have ed (x : Space 1) : e (x 0) = x := by
    funext i
    fin_cases i
    rfl
  have eb : e 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
    funext i
    fin_cases i
    simp [e]
  have pos : ∀ t : ℝ, 0 < deriv g t := by
    intro t
    have hs := (hsmooth.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (e t)).hasFDerivAt
    have hg := p.hasFDerivAt.comp t (hs.comp t (e.hasFDerivAt (x := t)))
    rw [show deriv g t = _ from hg.hasDerivAt.deriv]
    change 0 < fderiv ℝ f (e t) (e 1) 0
    rw [eb]
    exact hpos (e t) 0 0
  have hi := (strictMono_of_deriv_pos pos).injective
  intro x y eq
  have h : g (x 0) = g (y 0) := by simp [g, ed, eq]
  rw [← ed x, ← ed y, hi h]

private noncomputable def toPairLinear : Space 2 ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := fun x => (x 0, x 1)
  invFun := fun p => ![p.1, p.2]
  left_inv := by intro x; funext i; fin_cases i <;> rfl
  right_inv := by intro x; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

private noncomputable def toPair : Space 2 ≃L[ℝ] (ℝ × ℝ) :=
  toPairLinear.toContinuousLinearEquiv

@[simp] private theorem toPair_apply (x : Space 2) : toPair x = (x 0, x 1) := rfl

@[simp] private theorem toPair_symm_apply (x : ℝ × ℝ) : toPair.symm x = ![x.1, x.2] := rfl

private theorem two_injective {f : Space 2 → Space 2} (hsmooth : ContDiff ℝ 1 f)
    (hpos : ∀ x i j, 0 < jacobian f x i j) (hdet : ∀ x, (jacobian f x).det ≠ 0) :
    Function.Injective f := by
  let g := toPair ∘ f ∘ toPair.symm
  have deriv_g (p : ℝ × ℝ) : fderiv ℝ g p = toPair.toContinuousLinearMap.comp
      ((fderiv ℝ f (toPair.symm p)).comp toPair.symm.toContinuousLinearMap) := by
    have hlocal := (hsmooth.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      (toPair.symm p)).hasFDerivAt
    exact ((toPair.toContinuousLinearMap.hasFDerivAt (x := f (toPair.symm p))).comp p
      (hlocal.comp p (toPair.symm.toContinuousLinearMap.hasFDerivAt (x := p)))).fderiv
  have eb₁ : toPair.symm (1, 0) = Pi.single (0 : Fin 2) (1 : ℝ) := by
    funext i
    fin_cases i <;> simp
  have eb₂ : toPair.symm (0, 1) = Pi.single (1 : Fin 2) (1 : ℝ) := by
    funext i
    fin_cases i <;> simp
  have gdiff : ContDiff ℝ 1 g := toPair.toContinuousLinearMap.contDiff.comp
    (hsmooth.comp toPair.symm.toContinuousLinearMap.contDiff)
  have gh₁ (p : ℝ × ℝ) : 0 < (fderiv ℝ g p (1, 0)).1 := by
    rw [deriv_g]
    change 0 < fderiv ℝ f (toPair.symm p) (toPair.symm (1, 0)) 0
    rw [eb₁]
    exact hpos _ 0 0
  have gh₂ (p : ℝ × ℝ) : 0 < (fderiv ℝ g p (0, 1)).1 := by
    rw [deriv_g]
    change 0 < fderiv ℝ f (toPair.symm p) (toPair.symm (0, 1)) 0
    rw [eb₂]
    exact hpos _ 0 1
  have gdet (p : ℝ × ℝ) : (fderiv ℝ g p).toLinearMap.det ≠ 0 := by
    have hz := hdet (toPair.symm p)
    rw [jacobian_toMatrix, LinearMap.det_toMatrix] at hz
    have hi : Function.Injective (fderiv ℝ f (toPair.symm p)) := by
      apply LinearMap.ker_eq_bot.mp
      by_contra h
      exact hz (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
    rw [deriv_g]
    have inj := toPair.injective.comp (hi.comp toPair.symm.injective)
    intro hd
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd) (LinearMap.ker_eq_bot.mpr inj)
  have gi := PositiveJacobianPlaneInjective.injective_of_positive_first_row gdiff gh₁ gh₂ gdet
  intro x y eq
  apply toPair.injective
  apply gi
  simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, eq]

/-- The original global bijectivity implication holds exactly in dimensions at most two. -/
theorem bijectivity_implication_iff (n : ℕ) :
    (∀ f : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 f → Function.Surjective f →
      (∀ x i j, 0 < jacobian f x i j) → (∀ x, (jacobian f x).det ≠ 0) → Function.Bijective f)
      ↔ n ≤ 2 := by
  constructor
  · intro claim
    by_contra! hn
    obtain ⟨f, hc, hs, hp, hd, hi⟩ := exists_positive_jacobian_noninjective_of_three_le n (by omega)
    exact hi (claim f hc hs hp hd).1
  · intro hn f hc hs hp hd
    refine ⟨?_, hs⟩
    interval_cases n
    · exact fun _ _ _ => Subsingleton.elim _ _
    · exact one_injective hc hp
    · exact two_injective hc hp hd

end FiniteJacobianClassification
