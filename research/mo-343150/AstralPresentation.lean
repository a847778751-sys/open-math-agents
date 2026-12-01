import AstralFinitePresentation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
A finite presentation for an astral monoid from a model with two selectors.
Each generator has two prescribed words, acting on one selector at a time.
The model is only used to establish infinitude of the presented monoid.
-/

namespace AstralMonoid

/-- Every finite tuple is contained in a left translate of a fixed finite set. -/
def Astral (M : Type*) [Monoid M] : Prop :=
  ∀ k : ℕ, ∃ F : Finset M, ∀ f : Fin k → M, ∃ z : M, ∀ i, ∃ a ∈ F, z * a = f i

/-- Two fixed selectors that interpolate ordered pairs suffice for astrality. -/
theorem astral_of_selectors {M : Type*} [Monoid M] (x₀ x₁ : M)
    (pair : ∀ a b : M, ∃ z, z * x₀ = a ∧ z * x₁ = b) : Astral M := by
  classical
  have chooseSelectors : ∀ k : ℕ, ∃ s : Fin k → M,
      ∀ f : Fin k → M, ∃ z, ∀ i, z * s i = f i := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun _ => ⟨1, fun i => i.elim0⟩⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨Fin.cases x₀ (fun i => x₁ * s i), ?_⟩
      intro f
      obtain ⟨right, hright⟩ := hs fun i => f i.succ
      obtain ⟨z, hz₀, hz₁⟩ := pair (f 0) right
      refine ⟨z, fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · simpa only [Fin.cases_zero] using hz₀
      · simp only [Fin.cases_succ, ← mul_assoc, hz₁, hright]
  intro k
  obtain ⟨s, hs⟩ := chooseSelectors k
  refine ⟨Finset.univ.image s, fun f => ?_⟩
  obtain ⟨z, hz⟩ := hs f
  exact ⟨z, fun i => ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i), hz i⟩⟩

/-- Data for a finite presentation with two selectors and a common left inverse. -/
structure AstralPresentationData (n : ℕ) where
  zero : Fin n
  one : Fin n
  peel : Fin n
  left : Fin n → FreeMonoid (Fin n)
  right : Fin n → FreeMonoid (Fin n)

variable {n : ℕ}

local instance : DecidableEq (FreeMonoid (Fin n)) :=
  inferInstanceAs (DecidableEq (List (Fin n)))

/-- The relations defining how localized words act on the two selectors. -/
def AstralPresentationData.relations (d : AstralPresentationData n) :
    Finset (FreeMonoid (Fin n) × FreeMonoid (Fin n)) :=
  {(FreeMonoid.of d.peel * FreeMonoid.of d.zero, 1),
    (FreeMonoid.of d.peel * FreeMonoid.of d.one, 1)} ∪
  Finset.univ.biUnion fun a =>
    {(d.left a * FreeMonoid.of d.zero, FreeMonoid.of d.zero * FreeMonoid.of a),
      (d.left a * FreeMonoid.of d.one, FreeMonoid.of d.one),
      (d.right a * FreeMonoid.of d.zero, FreeMonoid.of d.zero),
      (d.right a * FreeMonoid.of d.one, FreeMonoid.of d.one * FreeMonoid.of a)}

theorem AstralPresentationData.card_relations_le (d : AstralPresentationData n) :
    d.relations.card ≤ 2 + 4 * n := by
  have cardPair {α : Type} [DecidableEq α] (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
    simpa using Finset.card_insert_le a {b}
  have cardFour {α : Type} [DecidableEq α] (a b c e : α) :
      ({a, b, c, e} : Finset α).card ≤ 4 := by
    have h₁ := Finset.card_insert_le a {b, c, e}
    have h₂ := Finset.card_insert_le b {c, e}
    have h₃ := cardPair c e
    omega
  unfold relations
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (cardPair _ _) ?_)
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _a : Fin n, 4 := Finset.sum_le_sum fun a _ => cardFour _ _ _ _
    _ = 4 * n := by simp [Nat.mul_comm]

/-- An interpretation of the generators in which the defining relations hold
and the powers of the first selector are distinct. -/
structure AstralPresentationModel (d : AstralPresentationData n) (M : Type*) [Monoid M] where
  value : Fin n → M
  peel_zero : value d.peel * value d.zero = 1
  peel_one : value d.peel * value d.one = 1
  left_zero : ∀ a, FreeMonoid.lift value (d.left a) * value d.zero = value d.zero * value a
  left_one : ∀ a, FreeMonoid.lift value (d.left a) * value d.one = value d.one
  right_zero : ∀ a, FreeMonoid.lift value (d.right a) * value d.zero = value d.zero
  right_one : ∀ a, FreeMonoid.lift value (d.right a) * value d.one = value d.one * value a
  zero_powers : Function.Injective (fun k : ℕ => value d.zero ^ k)

/-- The monoid with the selector relations. -/
abbrev AstralPresentedMonoid (d : AstralPresentationData n) :=
  PresentedMonoid (fun u v => (u, v) ∈ d.relations)

private def quotientWord (d : AstralPresentationData n) :
    FreeMonoid (Fin n) →* AstralPresentedMonoid d := PresentedMonoid.mk _

private def quotientLetter (d : AstralPresentationData n) (a : Fin n) :
    AstralPresentedMonoid d := quotientWord d (FreeMonoid.of a)

private theorem quotient_rel (d : AstralPresentationData n)
    {u v : FreeMonoid (Fin n)} (h : (u, v) ∈ d.relations) :
    quotientWord d u = quotientWord d v := PresentedMonoid.mk_eq_mk_of_rel h

private theorem localWords {M : Type*} [Monoid M]
    {letter : Fin n → M} (f : Fin n → M) (x y : M)
    (h : ∀ a, f a * x = x * letter a ∧ f a * y = y) (w : FreeMonoid (Fin n)) :
    FreeMonoid.lift f w * x = x * FreeMonoid.lift letter w ∧ FreeMonoid.lift f w * y = y := by
  induction w with
  | one => simp
  | of a => simpa only [FreeMonoid.lift_eval_of] using h a
  | mul u v hu hv =>
    constructor
    · rw [map_mul, map_mul, mul_assoc, hv.1, ← mul_assoc, hu.1, mul_assoc]
    · rw [map_mul, mul_assoc, hv.2, hu.2]

theorem AstralPresentationData.astral (d : AstralPresentationData n) :
    Astral (AstralPresentedMonoid d) := by
  let x₀ := quotientLetter d d.zero
  let x₁ := quotientLetter d d.one
  let p := quotientLetter d d.peel
  have hp₀ : p * x₀ = 1 := by
    simpa only [p, x₀, quotientLetter, map_mul, map_one] using
      quotient_rel d (u := FreeMonoid.of d.peel * FreeMonoid.of d.zero) (v := 1)
        (by simp [relations])
  have hp₁ : p * x₁ = 1 := by
    simpa only [p, x₁, quotientLetter, map_mul, map_one] using
      quotient_rel d (u := FreeMonoid.of d.peel * FreeMonoid.of d.one) (v := 1)
        (by simp [relations])
  have left (a : Fin n) :
      quotientWord d (d.left a) * x₀ = x₀ * quotientLetter d a ∧
        quotientWord d (d.left a) * x₁ = x₁ := by
    constructor
    · simpa only [x₀, quotientLetter, map_mul] using
        quotient_rel d (u := d.left a * FreeMonoid.of d.zero)
          (v := FreeMonoid.of d.zero * FreeMonoid.of a)
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩))
    · simpa only [x₁, quotientLetter, map_mul] using
        quotient_rel d (u := d.left a * FreeMonoid.of d.one) (v := FreeMonoid.of d.one)
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩))
  have right (a : Fin n) :
      quotientWord d (d.right a) * x₁ = x₁ * quotientLetter d a ∧
        quotientWord d (d.right a) * x₀ = x₀ := by
    constructor
    · simpa only [x₁, quotientLetter, map_mul] using
        quotient_rel d (u := d.right a * FreeMonoid.of d.one)
          (v := FreeMonoid.of d.one * FreeMonoid.of a)
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩))
    · simpa only [x₀, quotientLetter, map_mul] using
        quotient_rel d (u := d.right a * FreeMonoid.of d.zero) (v := FreeMonoid.of d.zero)
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩))
  have quotientLift : FreeMonoid.lift (quotientLetter d) = quotientWord d := by
    apply FreeMonoid.hom_eq
    intro a
    exact FreeMonoid.lift_eval_of _ _
  apply astral_of_selectors x₀ x₁
  intro a b
  obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk a
  obtain ⟨v, rfl⟩ := PresentedMonoid.surjective_mk b
  let l := FreeMonoid.lift (fun a => quotientWord d (d.left a)) u
  let r := FreeMonoid.lift (fun a => quotientWord d (d.right a)) v
  have hl := localWords _ x₀ x₁ left u
  have hr := localWords _ x₁ x₀ right v
  rw [quotientLift] at hl hr
  change l * x₀ = x₀ * quotientWord d u ∧ l * x₁ = x₁ at hl
  change r * x₁ = x₁ * quotientWord d v ∧ r * x₀ = x₀ at hr
  refine ⟨p * l * r, ?_, ?_⟩
  · calc
      (p * l * r) * x₀ = (p * l) * (r * x₀) := mul_assoc _ _ _
      _ = p * (l * x₀) := by rw [hr.2, mul_assoc]
      _ = (p * x₀) * quotientWord d u := by rw [hl.1, mul_assoc]
      _ = quotientWord d u := by rw [hp₀, one_mul]
  · calc
      (p * l * r) * x₁ = (p * l) * (r * x₁) := mul_assoc _ _ _
      _ = p * ((l * x₁) * quotientWord d v) := by simp only [hr.1, mul_assoc]
      _ = (p * x₁) * quotientWord d v := by rw [hl.2, mul_assoc]
      _ = quotientWord d v := by rw [hp₁, one_mul]

variable {d : AstralPresentationData n} {M : Type*} [Monoid M]

/-- Evaluating presented words in any model of the defining relations. -/
def AstralPresentationModel.evaluate (model : AstralPresentationModel d M) :
    AstralPresentedMonoid d →* M := by
  refine PresentedMonoid.lift model.value fun u v h => ?_
  simp only [AstralPresentationData.relations, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  rcases h with (h | h) | ⟨a, h | h | h | h⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [map_mul, map_one, FreeMonoid.lift_eval_of, model.peel_zero, model.peel_one,
      model.left_zero, model.left_one, model.right_zero, model.right_one]

theorem AstralPresentationModel.infinite (model : AstralPresentationModel d M) :
    Infinite (AstralPresentedMonoid d) := by
  refine Infinite.of_injective (fun k : ℕ => quotientLetter d d.zero ^ k) ?_
  intro i j h
  apply model.zero_powers
  have evaluateLetter : model.evaluate (quotientLetter d d.zero) = model.value d.zero := rfl
  simpa only [map_pow, evaluateLetter] using congrArg model.evaluate h

/-- A selector model proves that the explicit finite presentation is infinite and astral. -/
theorem AstralPresentationModel.exists_infinite_finitelyPresented_astral
    (model : AstralPresentationModel d M) :
    ∃ (P : Type) (inst : Monoid P), Infinite P ∧ @MonoidFinitelyPresented P inst ∧ @Astral P inst :=
  ⟨AstralPresentedMonoid d, inferInstance, model.infinite, ⟨n, d.relations, ⟨MulEquiv.refl _⟩⟩,
    d.astral⟩

end AstralMonoid
