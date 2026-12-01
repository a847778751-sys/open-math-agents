import AstralCantorModel
import AstralPresentation

/-!
# A twelve-generator presentation of an infinite astral monoid

This gives an affirmative answer to the existence question in MathOverflow 343150 using a
finite presentation witnessed by its action on binary streams. The localization relations have
six base generators and another six generators for their first-cylinder localizations.
-/

namespace AstralMonoid.CantorModel

private def core (i : Fin 6) : Fin 12 := i.castAdd 6

private def localCore (i : Fin 6) : Fin 12 := Fin.natAdd 6 i

private def coreValue : Fin 6 → Maps :=
  ![insert false, insert true, peel, swap, compress, expand]

private def value : Fin 12 → Maps :=
  Fin.append coreValue (fun i : Fin 6 => localize (coreValue i))

private def leftWord : Fin 12 → FreeMonoid (Fin 12) :=
  Fin.append (fun i => FreeMonoid.of (localCore i))
    (fun i => FreeMonoid.of (core 4) * FreeMonoid.of (localCore i) * FreeMonoid.of (core 5))

private def rightWord (i : Fin 12) : FreeMonoid (Fin 12) :=
  FreeMonoid.of (core 3) * leftWord i * FreeMonoid.of (core 3)

private lemma value_core (i : Fin 6) : value (core i) = coreValue i := by
  simp [value, core]

private lemma value_localCore (i : Fin 6) : value (localCore i) = localize (coreValue i) := by
  simp only [value, localCore, Fin.append_right]

private lemma leftWord_core (i : Fin 6) : leftWord (core i) = FreeMonoid.of (localCore i) := by
  simp [leftWord, core]

private lemma leftWord_localCore (i : Fin 6) : leftWord (localCore i) =
    FreeMonoid.of (core 4) * FreeMonoid.of (localCore i) * FreeMonoid.of (core 5) := by
  simp only [leftWord, localCore, Fin.append_right]

private lemma eval_leftWord (i : Fin 12) :
    FreeMonoid.lift value (leftWord i) = localize (value i) := by
  refine Fin.addCases (m := 6) (n := 6) ?_ ?_ i
  · intro j
    change FreeMonoid.lift value (leftWord (core j)) = localize (value (core j))
    rw [leftWord_core, FreeMonoid.lift_eval_of, value_core, value_localCore]
  · intro j
    change FreeMonoid.lift value (leftWord (localCore j)) = localize (value (localCore j))
    rw [leftWord_localCore, map_mul, map_mul]
    simp only [FreeMonoid.lift_eval_of, value_core, value_localCore]
    exact compress_localize_expand _

private lemma eval_rightWord (i : Fin 12) :
    FreeMonoid.lift value (rightWord i) = swap * localize (value i) * swap := by
  rw [rightWord, map_mul, map_mul, eval_leftWord]
  simp only [FreeMonoid.lift_eval_of, value_core]
  rfl

/-- The data of the presentation. -/
def cantorPresentation : AstralPresentationData 12 where
  zero := core 0
  one := core 1
  peel := core 2
  left := leftWord
  right := rightWord

theorem cantorPresentation_relations_card_le : cantorPresentation.relations.card ≤ 50 :=
  cantorPresentation.card_relations_le

/-- The concrete binary stream model of the stated finite relations. -/
def cantorPresentationModel : AstralPresentationModel cantorPresentation Maps where
  value := value
  peel_zero := peel_mul_insert false
  peel_one := peel_mul_insert true
  left_zero i := by
    change FreeMonoid.lift value (leftWord i) * insert false = insert false * value i
    rw [eval_leftWord, localize_mul_insert_zero]
  left_one i := by
    change FreeMonoid.lift value (leftWord i) * insert true = insert true
    rw [eval_leftWord, localize_mul_insert_one]
  right_zero i := by
    change FreeMonoid.lift value (rightWord i) * insert false = insert false
    rw [eval_rightWord, swap_localize_mul_insert_zero]
  right_one i := by
    change FreeMonoid.lift value (rightWord i) * insert true = insert true * value i
    rw [eval_rightWord, swap_localize_mul_insert_one]
  zero_powers := injective_insert_false_powers

end AstralMonoid.CantorModel

namespace AstralMonoid

/-- The original MathOverflow existence question has an affirmative answer. -/
theorem exists_infinite_finitelyPresented_astral :
    ∃ (M : Type) (inst : Monoid M),
      Infinite M ∧ @MonoidFinitelyPresented M inst ∧ @Astral M inst :=
  CantorModel.cantorPresentationModel.exists_infinite_finitelyPresented_astral

end AstralMonoid
