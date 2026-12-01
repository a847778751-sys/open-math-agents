import AstralPrefixMonoid

/-!
# A binary stream model for the finite astral presentation

The map `compress` sends the cylinder `0x` to `00x`, `10x` to `01x`, and `11x` to `1x`.
Its inverse `expand` therefore conjugates localization on the first cylinder to localization
on its first subcylinder. One extra generator per basic map suffices to define localization
words on the entire set of generators.
-/

namespace AstralMonoid.CantorModel

abbrev Maps := Function.End Stream

def insert (b : Bool) : Maps := cons b

def peel : Maps := suffix 1

def swap : Maps := fun x => cons (!(x 0)) (peel x)

def compress : Maps := fun x =>
  if x 0 then
    if (peel x) 0 then cons true (peel (peel x))
    else cons false (cons true (peel (peel x)))
  else cons false (cons false (peel x))

def expand : Maps := fun x =>
  if x 0 then cons true (cons true (peel x))
  else if (peel x) 0 then cons true (cons false (peel (peel x)))
  else cons false (peel (peel x))

def localize (f : Maps) : Maps := fun x =>
  if x 0 then x else cons false (f (peel x))

@[simp] lemma peel_cons (b : Bool) (x : Stream) : peel (cons b x) = x := rfl

@[simp] lemma cons_head_peel (x : Stream) : cons (x 0) (peel x) = x := by
  funext i
  cases i <;> rfl

@[simp] lemma swap_cons (b : Bool) (x : Stream) : swap (cons b x) = cons (!b) x := rfl

@[simp] lemma compress_zero (x : Stream) :
    compress (cons false x) = cons false (cons false x) := rfl

@[simp] lemma compress_one_zero (x : Stream) :
    compress (cons true (cons false x)) = cons false (cons true x) := rfl

@[simp] lemma compress_one_one (x : Stream) :
    compress (cons true (cons true x)) = cons true x := rfl

@[simp] lemma expand_zero_zero (x : Stream) :
    expand (cons false (cons false x)) = cons false x := rfl

@[simp] lemma expand_zero_one (x : Stream) :
    expand (cons false (cons true x)) = cons true (cons false x) := rfl

@[simp] lemma expand_one (x : Stream) :
    expand (cons true x) = cons true (cons true x) := rfl

@[simp] lemma localize_zero (f : Maps) (x : Stream) :
    localize f (cons false x) = cons false (f x) := rfl

@[simp] lemma localize_one (f : Maps) (x : Stream) :
    localize f (cons true x) = cons true x := rfl

@[simp] lemma peel_mul_insert (b : Bool) : peel * insert b = 1 := rfl

@[simp] lemma localize_mul_insert_zero (f : Maps) :
    localize f * insert false = insert false * f := rfl

@[simp] lemma localize_mul_insert_one (f : Maps) :
    localize f * insert true = insert true := rfl

@[simp] lemma swap_localize_mul_insert_zero (f : Maps) :
    swap * localize f * swap * insert false = insert false := rfl

@[simp] lemma swap_localize_mul_insert_one (f : Maps) :
    swap * localize f * swap * insert true = insert true * f := rfl

lemma exists_cons (x : Stream) : ∃ b : Bool, ∃ t : Stream, x = cons b t :=
  ⟨x 0, peel x, (cons_head_peel x).symm⟩

/-- Conjugation transfers a localization from `0` to `00`. -/
theorem compress_localize_expand (f : Maps) :
    compress * localize f * expand = localize (localize f) := by
  funext x
  change compress (localize f (expand x)) = localize (localize f) x
  obtain ⟨b, t, rfl⟩ := exists_cons x
  cases b with
  | true => simp
  | false =>
      obtain ⟨c, s, rfl⟩ := exists_cons t
      cases c <;> simp

lemma insert_false_pow_apply (k : ℕ) (x : Stream) :
    (insert false ^ k : Maps) x = prepend (List.replicate k false) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ']
      change cons false ((insert false ^ k : Maps) x) =
        cons false (prepend (List.replicate k false) x)
      rw [ih]

/-- Distinct powers of prefix insertion are already distinguished by one test stream. -/
theorem injective_insert_false_powers : Function.Injective (fun k : ℕ => insert false ^ k) := by
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hlt
  · have H := congrArg (fun a : Maps => a (fun _ => true) m) h
    simp only [insert_false_pow_apply, prepend_replicate_at_ge m m le_rfl,
      prepend_replicate_at_lt n m hlt, Bool.true_eq_false] at H
  · rfl
  · have H := congrArg (fun a : Maps => a (fun _ => true) n) h.symm
    simp only [insert_false_pow_apply, prepend_replicate_at_ge n n le_rfl,
      prepend_replicate_at_lt m n hlt, Bool.true_eq_false] at H

end AstralMonoid.CantorModel
