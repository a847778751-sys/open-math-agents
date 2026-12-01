import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.Finset.Image

/-! Reversing the words in a presentation presents the opposite monoid. -/

namespace AstralMonoid

/-- A finite presentation by generators and word relations. -/
def MonoidFinitelyPresented (M : Type*) [Monoid M] : Prop :=
  ∃ (n : ℕ) (relations : Finset (FreeMonoid (Fin n) × FreeMonoid (Fin n))),
    Nonempty (PresentedMonoid (fun u v => (u, v) ∈ relations) ≃* M)

open MulOpposite

variable {α : Type*}

private def wordReversal : FreeMonoid α ≃ FreeMonoid α where
  toFun := FreeMonoid.reverse
  invFun := FreeMonoid.reverse
  left_inv := fun _ => FreeMonoid.reverse_reverse
  right_inv := fun _ => FreeMonoid.reverse_reverse

private def reverseIntoOpposite (s : FreeMonoid α → FreeMonoid α → Prop) :
    FreeMonoid α →* (PresentedMonoid s)ᵐᵒᵖ where
  toFun := fun w => op (PresentedMonoid.mk s w.reverse)
  map_one' := rfl
  map_mul' := fun u v => by
    change op (PresentedMonoid.mk s (u * v).reverse) =
      op (PresentedMonoid.mk s v.reverse * PresentedMonoid.mk s u.reverse)
    rw [FreeMonoid.reverse_mul, map_mul]

private def reversePresentationHom
    (r s : FreeMonoid α → FreeMonoid α → Prop)
    (h : ∀ u v, r u v → s u.reverse v.reverse) :
    PresentedMonoid r →* (PresentedMonoid s)ᵐᵒᵖ :=
  (conGen r).lift (reverseIntoOpposite s) <| Con.conGen_le.mpr fun u v huv =>
    congrArg op (PresentedMonoid.mk_eq_mk_of_rel (h u v huv))

private theorem reversePresentationHom_mk
    (r s : FreeMonoid α → FreeMonoid α → Prop)
    (h : ∀ u v, r u v → s u.reverse v.reverse) (w : FreeMonoid α) :
    reversePresentationHom r s h (PresentedMonoid.mk r w) =
      op (PresentedMonoid.mk s w.reverse) := rfl

/-- Reversing every relation presents the opposite, with the same generators. -/
def reversePresentationEquiv
    (r s : FreeMonoid α → FreeMonoid α → Prop)
    (h : ∀ u v, r u.reverse v.reverse ↔ s u v) :
    PresentedMonoid r ≃* (PresentedMonoid s)ᵐᵒᵖ := by
  let forward := reversePresentationHom r s (fun u v huv =>
    (h u.reverse v.reverse).mp (by simpa only [FreeMonoid.reverse_reverse] using huv))
  let backward := reversePresentationHom s r (fun u v huv => (h u v).mpr huv)
  refine
    { toFun := forward
      invFun := fun w => unop (backward w.unop)
      left_inv := ?_
      right_inv := ?_
      map_mul' := forward.map_mul }
  · intro x
    refine PresentedMonoid.inductionOn x fun w => ?_
    simp only [forward, backward, reversePresentationHom_mk, unop_op,
      FreeMonoid.reverse_reverse]
  · intro x
    obtain ⟨y, rfl⟩ := op_surjective x
    refine PresentedMonoid.inductionOn y fun w => ?_
    simp only [forward, backward, reversePresentationHom_mk, unop_op,
      FreeMonoid.reverse_reverse]

/-- Finite presentability is preserved when multiplication is reversed. -/
theorem monoidFinitelyPresented_op {M : Type*} [Monoid M]
    (h : MonoidFinitelyPresented M) : MonoidFinitelyPresented Mᵐᵒᵖ := by
  obtain ⟨n, relations, ⟨equiv⟩⟩ := h
  let reversal : FreeMonoid (Fin n) × FreeMonoid (Fin n) ≃
      FreeMonoid (Fin n) × FreeMonoid (Fin n) := wordReversal.prodCongr wordReversal
  refine ⟨n, relations.map reversal.toEmbedding, ⟨?_⟩⟩
  refine (reversePresentationEquiv _ _ ?_).trans (MulEquiv.op equiv)
  intro u v
  rw [Finset.mem_map_equiv]
  change (u.reverse.reverse, v.reverse.reverse) ∈ relations ↔ (u, v) ∈ relations
  simp only [FreeMonoid.reverse_reverse]

/-- Finite presentability is invariant under monoid isomorphism. -/
theorem MonoidFinitelyPresented.congr {M N : Type*} [Monoid M] [Monoid N]
    (h : MonoidFinitelyPresented M) (equiv : M ≃* N) : MonoidFinitelyPresented N := by
  obtain ⟨n, relations, ⟨presentation⟩⟩ := h
  exact ⟨n, relations, ⟨presentation.trans equiv⟩⟩

end AstralMonoid
