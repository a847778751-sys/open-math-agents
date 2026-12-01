import Mathlib

/-!
# An infinite astral monoid of binary prefix replacements

The construction answers the existence question in MathOverflow 343150. This file verifies
the prefix-replacement model, infinitude and astrality. The published finite-presentation
theorem is by Bill de Witt and Luna Elliott, arXiv:2303.16044v6, Theorem 1.2 and Corollary 6.9.
For the application take one coordinate, alphabet size two and one root. Section 2.1 of the
paper uses left-to-right composition, so its convention gives the opposite monoid of ours.
-/

namespace AstralMonoid

/-- The one-root binary Cantor space, as infinite words. -/
abbrev Stream := ℕ → Bool

/-- Add a letter at the head of an infinite word. -/
def cons (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n + 1 => s n

/-- Add a finite prefix to an infinite word. -/
def prepend (w : List Bool) (s : Stream) : Stream :=
  w.foldr cons s

/-- The first `n` letters of an infinite word. -/
def streamPrefix : ℕ → Stream → List Bool
  | 0, _ => []
  | n + 1, s => s 0 :: streamPrefix n (fun j => s (j + 1))

/-- Delete the first `n` letters of an infinite word. -/
def suffix (n : ℕ) (s : Stream) : Stream := fun j => s (j + n)

@[simp] lemma suffix_one_cons (b : Bool) (s : Stream) : suffix 1 (cons b s) = s := rfl

@[simp] lemma prepend_nil (s : Stream) : prepend [] s = s := rfl

@[simp] lemma prepend_cons (b : Bool) (w : List Bool) (s : Stream) :
    prepend (b :: w) s = cons b (prepend w s) := rfl

lemma prepend_append (u v : List Bool) (s : Stream) :
    prepend (u ++ v) s = prepend u (prepend v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]

@[simp] lemma length_prefix (n : ℕ) (s : Stream) : (streamPrefix n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [streamPrefix, ih]

@[simp] lemma prefix_prepend_of_le (n : ℕ) (w : List Bool) (s : Stream)
    (hn : n ≤ w.length) : streamPrefix n (prepend w s) = w.take n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      cases w with
      | nil => simp at hn
      | cons b w =>
          change b :: streamPrefix n (prepend w s) = b :: w.take n
          rw [ih w (by simpa using hn)]

@[simp] lemma prefix_prepend (w : List Bool) (s : Stream) :
    streamPrefix w.length (prepend w s) = w := by
  rw [prefix_prepend_of_le _ _ _ le_rfl, List.take_length]

lemma prepend_prefix_suffix (n : ℕ) (s : Stream) :
    prepend (streamPrefix n s) (suffix n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      have ht : suffix (n + 1) s = suffix n (fun j => s (j + 1)) := by
        funext j
        simp only [suffix, Nat.add_assoc]
      rw [streamPrefix, prepend_cons, ht, ih]
      funext j
      cases j <;> rfl

/-- A table with all input words of the same length. Output lengths may differ. -/
def TableAt (d : ℕ) (f : Stream → Stream) : Prop :=
  ∀ u : List Bool, u.length = d → ∃ v : List Bool, ∀ t : Stream, f (prepend u t) = prepend v t

/-- A complete finite prefix code partitions the space into its prefix cylinders. -/
def CompleteCode (P : Finset (List Bool)) : Prop :=
  ∀ s : Stream, ∃! u : List Bool, u ∈ P ∧ ∃ t : Stream, s = prepend u t

/-- Finite piecewise prefix replacement with a total domain. -/
def PrefixReplacement (f : Stream → Stream) : Prop :=
  ∃ P : Finset (List Bool), CompleteCode P ∧
    ∀ u ∈ P, ∃ v : List Bool, ∀ t : Stream, f (prepend u t) = prepend v t

lemma tableAt_mono {d e : ℕ} {f : Stream → Stream} (hf : TableAt d f) (hde : d ≤ e) :
    TableAt e f := by
  intro w hw
  obtain ⟨v, hv⟩ := hf (w.take d) (by simp [hw, Nat.min_eq_left hde])
  refine ⟨v ++ w.drop d, fun t => ?_⟩
  calc
    f (prepend w t) = f (prepend (w.take d) (prepend (w.drop d) t)) := by
      rw [← prepend_append, List.take_append_drop]
    _ = prepend v (prepend (w.drop d) t) := hv _
    _ = prepend (v ++ w.drop d) t := (prepend_append _ _ _).symm

lemma tableAt_comp {f g : Stream → Stream} {d e : ℕ}
    (hf : TableAt d f) (hg : TableAt e g) : TableAt (e + d) (f ∘ g) := by
  intro w hw
  have he : e ≤ w.length := by omega
  obtain ⟨u, hu⟩ := hg (w.take e) (by simp [Nat.min_eq_left he])
  let y := u ++ w.drop e
  have hd : d ≤ y.length := by simp [y, hw]
  obtain ⟨v, hv⟩ := hf (y.take d) (by simp [Nat.min_eq_left hd])
  refine ⟨v ++ y.drop d, fun t => ?_⟩
  change f (g (prepend w t)) = _
  have hg' : g (prepend w t) = prepend y t := by
    calc
      g (prepend w t) = g (prepend (w.take e) (prepend (w.drop e) t)) := by
        rw [← prepend_append, List.take_append_drop]
      _ = prepend u (prepend (w.drop e) t) := hu _
      _ = prepend y t := (prepend_append _ _ _).symm
  rw [hg']
  calc
    f (prepend y t) = f (prepend (y.take d) (prepend (y.drop d) t)) := by
      rw [← prepend_append, List.take_append_drop]
    _ = prepend v (prepend (y.drop d) t) := hv _
    _ = prepend (v ++ y.drop d) t := (prepend_append _ _ _).symm

/-- Refining a finite prefix code gives a table at a fixed depth. -/
theorem prefixReplacement_iff_exists_tableAt (f : Stream → Stream) :
    PrefixReplacement f ↔ ∃ d : ℕ, TableAt d f := by
  classical
  constructor
  · rintro ⟨P, hP, h⟩
    let d := P.sup List.length
    refine ⟨d, fun w hw => ?_⟩
    obtain ⟨u, ⟨huP, t, ht⟩, _⟩ := hP (prepend w (fun _ => false))
    have hlen : u.length ≤ w.length := by
      rw [hw]
      exact Finset.le_sup (f := List.length) huP
    have hu : w.take u.length = u := by
      rw [← prefix_prepend_of_le _ _ (fun _ => false) hlen, ht, prefix_prepend]
    obtain ⟨v, hv⟩ := h u huP
    refine ⟨v ++ w.drop u.length, fun s => ?_⟩
    have hw' : u ++ w.drop u.length = w := by
      calc
        u ++ w.drop u.length = w.take u.length ++ w.drop u.length := congrArg (· ++ _) hu.symm
        _ = w := List.take_append_drop _ _
    calc
      f (prepend w s) = f (prepend u (prepend (w.drop u.length) s)) := by
        rw [← prepend_append, hw']
      _ = prepend v (prepend (w.drop u.length) s) := hv _
      _ = prepend (v ++ w.drop u.length) s := (prepend_append _ _ _).symm
  · rintro ⟨d, hd⟩
    let P : Finset (List Bool) := Finset.univ.image (fun v : Fin d → Bool => List.ofFn v)
    have hp (v : List Bool) : v ∈ P ↔ v.length = d := by
      simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, rfl⟩
        simp
      · intro h
        subst d
        exact ⟨fun j => v[j], List.ofFn_getElem⟩
    refine ⟨P, fun s => ?_, fun v hv => hd v ((hp v).mp hv)⟩
    refine ⟨streamPrefix d s, ⟨(hp _).mpr (length_prefix _ _), suffix d s,
      (prepend_prefix_suffix _ _).symm⟩, ?_⟩
    rintro u ⟨huP, t, ht⟩
    rw [ht, ← (hp u).mp huP, prefix_prepend]

/-- Total prefix substitutions, with the Lean convention `(f * g) x = f (g x)`. -/
def prefixSubmonoid : Submonoid (Function.End Stream) where
  carrier := {f | ∃ d, TableAt d f}
  one_mem' := ⟨0, fun w _ => ⟨w, fun _ => rfl⟩⟩
  mul_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨e + d, tableAt_comp hd he⟩

abbrev PrefixMonoid := ↥prefixSubmonoid

theorem mem_prefixSubmonoid (f : Function.End Stream) :
    f ∈ prefixSubmonoid ↔ PrefixReplacement f :=
  (prefixReplacement_iff_exists_tableAt f).symm

/-- Embed the entire stream space in one prefix cylinder. -/
def inclusion (w : List Bool) : PrefixMonoid :=
  ⟨prepend w, ⟨0, fun u hu => by
    have h : u = [] := List.length_eq_zero_iff.mp hu
    subst u
    exact ⟨w, fun _ => rfl⟩⟩⟩

@[simp] theorem inclusion_apply (w : List Bool) (s : Stream) : (inclusion w).val s = prepend w s :=
  rfl

/-- Paste independently chosen replacements on the two binary cylinders. -/
def paste (f g : PrefixMonoid) : PrefixMonoid :=
  ⟨fun s => if s 0 then g.val (suffix 1 s) else f.val (suffix 1 s), by
    obtain ⟨d, hd⟩ := f.property
    obtain ⟨e, he⟩ := g.property
    refine ⟨max d e + 1, fun w hw => ?_⟩
    cases w with
    | nil => simp at hw
    | cons b w =>
        have hlen : w.length = max d e := by simpa using hw
        cases b with
        | false =>
            obtain ⟨v, hv⟩ := tableAt_mono hd (le_max_left d e) w hlen
            exact ⟨v, fun t => by simpa [cons] using hv t⟩
        | true =>
            obtain ⟨v, hv⟩ := tableAt_mono he (le_max_right d e) w hlen
            exact ⟨v, fun t => by simpa [cons] using hv t⟩⟩

@[simp] lemma paste_cons_false (f g : PrefixMonoid) (s : Stream) :
    (paste f g).val (cons false s) = f.val s := by
  simp [paste, cons]

@[simp] lemma paste_cons_true (f g : PrefixMonoid) (s : Stream) :
    (paste f g).val (cons true s) = g.val s := by
  simp [paste, cons]

/-- A fixed prefix cylinder for each element of a tuple. The unused all-true end can be filled
by the identity. -/
def code : (k : ℕ) → Fin k → List Bool
  | 0, j => j.elim0
  | k + 1, j => Fin.cases [false] (fun i => true :: code k i) j

/-- Paste a finite tuple of maps. -/
def pasteTuple : (k : ℕ) → (Fin k → PrefixMonoid) → PrefixMonoid
  | 0, _ => 1
  | k + 1, f => paste (f 0) (pasteTuple k (fun i => f i.succ))

theorem pasteTuple_mul_inclusion (k : ℕ) (f : Fin k → PrefixMonoid) (i : Fin k) :
    pasteTuple k f * inclusion (code k i) = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · apply Subtype.ext
        funext s
        change (paste (f 0) (pasteTuple k (fun i => f i.succ))).val (cons false s) = _
        simp
      · apply Subtype.ext
        funext s
        change (paste (f 0) (pasteTuple k (fun i => f i.succ))).val
          (cons true (prepend (code k j) s)) = _
        have h := congrArg (fun a : PrefixMonoid => a.val s) (ih (fun i => f i.succ) j)
        change (pasteTuple k (fun i => f i.succ)).val (prepend (code k j) s) =
          (f j.succ).val s at h
        simpa using h

def KAstral (k : ℕ) (M : Type*) [Monoid M] : Prop :=
  ∃ F : Finset M, ∀ f : Fin k → M, ∃ g : M, ∀ i, ∃ u ∈ F, f i = g * u

/-- The total binary prefix monoid is astral for every tuple size. -/
theorem prefixMonoid_kAstral (k : ℕ) : KAstral k PrefixMonoid := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin k => inclusion (code k i)), fun f => ?_⟩
  exact ⟨pasteTuple k f, fun i => ⟨inclusion (code k i), Finset.mem_image_of_mem _ (by simp),
    (pasteTuple_mul_inclusion k f i).symm⟩⟩

lemma prepend_replicate_at_ge (k j : ℕ) (h : k ≤ j) :
    prepend (List.replicate k false) (fun _ => true) j = true := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      cases j with
      | zero => omega
      | succ j => exact ih j (by omega)

lemma prepend_replicate_at_lt (k j : ℕ) (h : j < k) :
    prepend (List.replicate k false) (fun _ => true) j = false := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j (by omega)

/-- Prefix inclusions with distinct lengths give infinitely many elements. -/
theorem prefixMonoid_infinite : Infinite PrefixMonoid := by
  refine Infinite.of_injective (fun n : ℕ => inclusion (List.replicate n false)) ?_
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hlt
  · have H := congrArg (fun a : PrefixMonoid => a.val (fun _ => true) m) h
    simp only [inclusion_apply, prepend_replicate_at_ge m m le_rfl,
      prepend_replicate_at_lt n m hlt, Bool.true_eq_false] at H
  · rfl
  · have H := congrArg (fun a : PrefixMonoid => a.val (fun _ => true) n) h.symm
    simp only [inclusion_apply, prepend_replicate_at_ge n n le_rfl,
      prepend_replicate_at_lt m n hlt, Bool.true_eq_false] at H

end AstralMonoid
