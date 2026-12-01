import Mathlib

/-!
# A polynomial-degree obstruction for Erdős problem 835

For a prime `p = k + 1`, a proper `p`-coloring of the Johnson graph `J(2k,k)`
cannot be the restriction of a polynomial of degree less than `k` in the point
indicators. The proof uses the raising and lowering operators on the Boolean
lattice and their commutator on each layer. It rules out a class of formulas
for the colors and leaves existence of unrestricted colorings open.
-/

namespace Erdos835Degree

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {R : Type*}

/-- Evaluate a function on all one-point deletions. -/
def up [AddCommMonoid R] (f : Finset α → R) (S : Finset α) : R :=
  ∑ a ∈ S, f (S.erase a)

/-- Evaluate a function on all one-point extensions. -/
def down [AddCommMonoid R] (f : Finset α → R) (S : Finset α) : R :=
  ∑ a ∈ Sᶜ, f (insert a S)

private lemma down_up [CommRing R] (f : Finset α → R) (S : Finset α) :
    down (up f) S = up (down f) S + ((Fintype.card α : R) - 2 * S.card) * f S := by
  have hU (a : α) (ha : a ∈ Sᶜ) : up f (insert a S) =
      f S + ∑ b ∈ S, f (insert a (S.erase b)) := by
    have hna := mem_compl.mp ha
    rw [up, sum_insert hna, erase_insert hna]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have hba : b ≠ a := fun hba => hna (hba ▸ hb)
    rw [erase_insert_of_ne hba.symm]
  have hD (b : α) (hb : b ∈ S) : down f (S.erase b) =
      f S + ∑ a ∈ Sᶜ, f (insert a (S.erase b)) := by
    rw [down, compl_erase, sum_insert (fun h => mem_compl.mp h hb), insert_erase hb]
  have h₁ : down (up f) S = ((Sᶜ).card : R) * f S +
      ∑ a ∈ Sᶜ, ∑ b ∈ S, f (insert a (S.erase b)) := by
    rw [down]
    calc
      _ = ∑ a ∈ Sᶜ, (f S + ∑ b ∈ S, f (insert a (S.erase b))) := sum_congr rfl hU
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have h₂ : up (down f) S = (S.card : R) * f S +
      ∑ b ∈ S, ∑ a ∈ Sᶜ, f (insert a (S.erase b)) := by
    rw [up]
    calc
      _ = ∑ b ∈ S, (f S + ∑ a ∈ Sᶜ, f (insert a (S.erase b))) := sum_congr rfl hD
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcard : #(Sᶜ) = Fintype.card α - S.card := card_compl S
  rw [h₁, h₂, sum_comm (s := Sᶜ) (t := S), hcard, Nat.cast_sub (card_le_univ S)]
  ring

private lemma zmod_cast_ne_zero_of_pos_lt {p m : ℕ} (hm : 0 < m) (hmp : m < p) :
    (m : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hmp) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp hz))

private lemma const_of_lowered_eigen (k : ℕ) [Fact (k + 1).Prime]
    (hn : Fintype.card α = 2 * k) (r j : ℕ) (hrj : r + j + 1 = k)
    (g : Finset α → ZMod (k + 1))
    (eig : ∀ S, S.card = r →
      down (up g) S = -((j : ZMod (k + 1)) * (j + 1)) * g S) :
    ∃ c, ∀ S, S.card = r → g S = c := by
  induction r generalizing j g with
  | zero =>
      exact ⟨g ∅, fun S hS => by rw [card_eq_zero.mp hS]⟩
  | succ r ih =>
      let coeff : ZMod (k + 1) := -(((j : ZMod (k + 1)) + 1) * (j + 2))
      have hcoeff : coeff ≠ 0 := by
        have h₁ : ((j : ZMod (k + 1)) + 1) ≠ 0 := by
          exact_mod_cast (zmod_cast_ne_zero_of_pos_lt (p := k + 1) (m := j + 1)
            (by omega) (by omega))
        have h₂ : ((j : ZMod (k + 1)) + 2) ≠ 0 := by
          exact_mod_cast (zmod_cast_ne_zero_of_pos_lt (p := k + 1) (m := j + 2)
            (by omega) (by omega))
        exact neg_ne_zero.mpr (mul_ne_zero h₁ h₂)
      have lower (S : Finset α) (hS : S.card = r + 1) :
          up (down g) S = coeff * g S := by
        have h := (down_up g S).symm.trans (eig S hS)
        rw [hn, hS, Nat.cast_mul, Nat.cast_ofNat] at h
        have hkcast : (k : ZMod (k + 1)) = (r : ZMod (k + 1)) + 1 + j + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod (k + 1))) hrj.symm
          push_cast at hcast
          exact hcast
        rw [hkcast, Nat.cast_add, Nat.cast_one] at h
        dsimp [coeff]
        linear_combination h
      have eig' (S : Finset α) (hS : S.card = r) :
          down (up (down g)) S = coeff * down g S := by
        unfold down
        rw [mul_sum]
        exact sum_congr rfl fun a ha =>
          lower _ (by rw [card_insert_of_notMem (mem_compl.mp ha), hS])
      obtain ⟨c, hc⟩ := ih (j + 1) (by omega) (down g) (by
        intro S hS
        simpa [coeff, Nat.cast_add, add_assoc, one_add_one_eq_two] using eig' S hS)
      refine ⟨coeff⁻¹ * ((r + 1 : ℕ) * c), fun S hS => ?_⟩
      have hu : up (down g) S = ((r + 1 : ℕ) : ZMod (k + 1)) * c := by
        rw [up, ← hS]
        calc
          _ = ∑ _ ∈ S, c := sum_congr rfl fun a ha => hc _ (by
            rw [card_erase_of_mem ha, hS]; omega)
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [← hu, lower S hS, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]

/-- At the prime frontier, the image of the raising map has no nonconstant function
whose sums over all stars vanish. -/
theorem const_on_middle_of_up_of_down_eq_zero (k : ℕ) [Fact (k + 1).Prime]
    (hk : 1 ≤ k) (hn : Fintype.card α = 2 * k)
    (f g : Finset α → ZMod (k + 1))
    (hf : ∀ S, S.card = k → f S = up g S)
    (hz : ∀ S, S.card + 1 = k → down f S = 0) :
    ∃ c, ∀ S, S.card = k → f S = c := by
  have h₀ (S : Finset α) (hS : S.card = k - 1) : down (up g) S = 0 := by
    rw [← hz S (by omega)]
    unfold down
    exact sum_congr rfl fun a ha => (hf _ (by
      rw [card_insert_of_notMem (mem_compl.mp ha)]; omega)).symm
  obtain ⟨c, hc⟩ := const_of_lowered_eigen k hn (k - 1) 0 (by omega) g (by
    intro S hS
    simpa using h₀ S hS)
  refine ⟨(k : ZMod (k + 1)) * c, fun S hS => ?_⟩
  rw [hf S hS, up]
  calc
    _ = ∑ _ ∈ S, c := sum_congr rfl fun a ha => hc _ (by rw [card_erase_of_mem ha, hS])
    _ = _ := by rw [sum_const, nsmul_eq_mul, hS]

/-- Evaluate a polynomial at the indicator of a subset. -/
noncomputable def evalIndicator [CommSemiring R] (P : MvPolynomial α R) (S : Finset α) : R :=
  MvPolynomial.eval (fun a => if a ∈ S then 1 else 0) P

omit [Fintype α] in
private lemma evalIndicator_monomial [CommSemiring R] (s : α →₀ ℕ) (c : R) (S : Finset α) :
    evalIndicator (MvPolynomial.monomial s c) S = if s.support ⊆ S then c else 0 := by
  rw [evalIndicator, MvPolynomial.eval_monomial, Finsupp.prod]
  by_cases h : s.support ⊆ S
  · have hp : (∏ a ∈ s.support, (if a ∈ S then (1 : R) else 0) ^ s a) = 1 :=
      prod_eq_one fun a ha => by simp [h ha]
    rw [hp, mul_one, if_pos h]
  · obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp h
    have hp : (∏ a ∈ s.support, (if a ∈ S then (1 : R) else 0) ^ s a) = 0 :=
      prod_eq_zero ha (by simp [hna, Finsupp.mem_support_iff.mp ha])
    rw [hp, mul_zero, if_neg h]

omit [Fintype α] in
private lemma evalIndicator_as_sum [CommSemiring R] (P : MvPolynomial α R) (S : Finset α) :
    evalIndicator P S = ∑ s ∈ P.support, if s.support ⊆ S then P.coeff s else 0 := by
  conv_lhs => rw [P.as_sum]
  simp only [evalIndicator, map_sum]
  exact sum_congr rfl fun s _ => evalIndicator_monomial s (P.coeff s) S

omit [Fintype α] [DecidableEq α] in
private lemma support_card_le_totalDegree [CommSemiring R] {P : MvPolynomial α R}
    {s : α →₀ ℕ} (hs : s ∈ P.support) : s.support.card ≤ P.totalDegree := by
  have h : s.support.card ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum]
    calc
      s.support.card = ∑ _ ∈ s.support, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun _ ha => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
  exact h.trans (MvPolynomial.le_totalDegree hs)

omit [Fintype α] in
private lemma sum_on_erases [CommSemiring R] (S T : Finset α) (c : R) :
    (∑ a ∈ S, if T ⊆ S.erase a then c else 0) =
      if T ⊆ S then ((S.card - T.card : ℕ) : R) * c else 0 := by
  rw [← sum_filter]
  by_cases h : T ⊆ S
  · have heq : S.filter (fun a => T ⊆ S.erase a) = S \ T := by
      ext a
      rw [mem_filter, mem_sdiff]
      refine and_congr_right fun _ => ?_
      constructor
      · intro ht ha
        exact (notMem_erase a S) (ht ha)
      · intro ha b hb
        exact mem_erase.mpr ⟨fun e => ha (e ▸ hb), h hb⟩
    rw [heq, sum_const, nsmul_eq_mul, card_sdiff_of_subset h, if_pos h]
  · have heq : S.filter (fun a => T ⊆ S.erase a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact h ((mem_filter.mp ha).2.trans (erase_subset _ _))
    rw [heq, sum_empty, if_neg h]

omit [Fintype α] in
private theorem evalIndicator_eq_up (k : ℕ) [Fact (k + 1).Prime]
    (P : MvPolynomial α (ZMod (k + 1))) (hP : P.totalDegree < k) :
    ∃ g, ∀ S, S.card = k → evalIndicator P S = up g S := by
  let coeff (s : α →₀ ℕ) : ZMod (k + 1) :=
    P.coeff s / ((k - s.support.card : ℕ) : ZMod (k + 1))
  refine ⟨fun S => ∑ s ∈ P.support, if s.support ⊆ S then coeff s else 0, fun S hS => ?_⟩
  rw [evalIndicator_as_sum, up, sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_on_erases, hS]
  have hlt := (support_card_le_totalDegree hs).trans_lt hP
  have hnz := zmod_cast_ne_zero_of_pos_lt (p := k + 1) (m := k - s.support.card)
    (by omega) (by omega)
  by_cases h : s.support ⊆ S
  · rw [if_pos h, if_pos h]
    dsimp only [coeff]
    field_simp
  · simp [h]

private lemma sum_zmod_of_two_le (k : ℕ) [Fact (k + 1).Prime] (hk : 2 ≤ k) :
    ∑ a : ZMod (k + 1), a = 0 := by
  have hneg : (∑ a : ZMod (k + 1), -a) = ∑ a : ZMod (k + 1), a :=
    Fintype.sum_equiv (Equiv.neg _) (fun a => -a) (fun a => a) (fun _ => rfl)
  rw [sum_neg_distrib] at hneg
  have htwo : (2 : ZMod (k + 1)) ≠ 0 :=
    zmod_cast_ne_zero_of_pos_lt (p := k + 1) (m := 2) (by omega) (by omega)
  have hh : (2 : ZMod (k + 1)) * (∑ a : ZMod (k + 1), a) = 0 := by
    linear_combination -hneg
  exact (mul_eq_zero.mp hh).resolve_left htwo

private lemma star_sum_zero_of_injective (k : ℕ) [Fact (k + 1).Prime] (hk : 2 ≤ k)
    (hn : Fintype.card α = 2 * k) (f : Finset α → ZMod (k + 1))
    {S : Finset α} (hS : S.card + 1 = k)
    (h : Set.InjOn (fun a => f (insert a S)) (↑(Sᶜ) : Set α)) : down f S = 0 := by
  have hc : (Sᶜ).card = k + 1 := by rw [card_compl, hn]; omega
  have heq : (Sᶜ.image fun a => f (insert a S)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn h, hc, ZMod.card]
  have hs : (∑ a ∈ Sᶜ.image (fun x => f (insert x S)), a) =
      ∑ a ∈ Sᶜ, f (insert a S) := sum_image (f := fun a => a) h
  rw [down, ← hs, heq, sum_zmod_of_two_le k hk]

/-- Any polynomial representing an optimal Johnson coloring at the prime frontier
has total degree at least `k`. Star injectivity is the proper-coloring condition. -/
theorem totalDegree_ge_of_star_injective (k : ℕ) [Fact (k + 1).Prime]
    (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k)
    (P : MvPolynomial α (ZMod (k + 1)))
    (hproper : ∀ S : Finset α, S.card + 1 = k →
      Set.InjOn (fun a => evalIndicator P (insert a S)) (↑(Sᶜ) : Set α)) :
    k ≤ P.totalDegree := by
  by_contra! hP
  obtain ⟨g, hpred⟩ := evalIndicator_eq_up k P hP
  obtain ⟨color, hcolor⟩ := const_on_middle_of_up_of_down_eq_zero k (by omega) hn
    (evalIndicator P) g hpred (fun S hS => star_sum_zero_of_injective k hk hn _ hS (hproper S hS))
  obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k - 1) (by
    rw [card_univ, hn]; omega)
  have hSc' : S.card + 1 = k := by omega
  have hc : 1 < (Sᶜ).card := by rw [card_compl, hn, hSc]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
  apply hab
  exact hproper S hSc' ha hb ((hcolor _ (by rw [card_insert_of_notMem (mem_compl.mp ha)]; omega)).trans
    (hcolor _ (by rw [card_insert_of_notMem (mem_compl.mp hb)]; omega)).symm)

private noncomputable def squarefreeExponent (T : Finset α) : α →₀ ℕ :=
  Finsupp.onFinset T (fun a => if a ∈ T then 1 else 0) (by intro a h; simpa using h)

omit [Fintype α] in
@[simp] private lemma support_squarefreeExponent (T : Finset α) :
    (squarefreeExponent T).support = T := by
  simp [squarefreeExponent, Finsupp.support_onFinset]

omit [Fintype α] in
private lemma sum_squarefreeExponent (T : Finset α) :
    (squarefreeExponent T).sum (fun _ => id) = T.card := by
  rw [Finsupp.sum, support_squarefreeExponent]
  calc
    _ = ∑ _ ∈ T, (1 : ℕ) := sum_congr rfl fun _ ha => by simp [squarefreeExponent, ha]
    _ = _ := by simp

/-- A function on the `k`-slice can always be interpolated in degree at most `k`. -/
theorem exists_polynomial_on_slice [CommSemiring R] (k : ℕ) (f : Finset α → R) :
    ∃ P : MvPolynomial α R, P.totalDegree ≤ k ∧
      ∀ S, S.card = k → evalIndicator P S = f S := by
  let layer : Finset (Finset α) := (univ : Finset α).powersetCard k
  let P : MvPolynomial α R := ∑ T ∈ layer, MvPolynomial.monomial (squarefreeExponent T) (f T)
  refine ⟨P, ?_, fun S hS => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun T hT => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
      rw [sum_squarefreeExponent, (mem_powersetCard.mp hT).2])
  · simp only [P, evalIndicator, map_sum]
    have hsum : (∑ T ∈ layer, MvPolynomial.eval (fun a => if a ∈ S then 1 else 0)
          (MvPolynomial.monomial (squarefreeExponent T) (f T))) =
        ∑ T ∈ layer, if T ⊆ S then f T else 0 := by
      apply sum_congr rfl
      intro T _
      simpa only [evalIndicator, support_squarefreeExponent] using
        evalIndicator_monomial (squarefreeExponent T) (f T) S
    rw [hsum, sum_eq_single S]
    · simp
    · intro T hT hne
      apply if_neg
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by rw [hS, (mem_powersetCard.mp hT).2]))
    · exact fun hSn => (hSn (mem_powersetCard.mpr ⟨subset_univ _, hS⟩)).elim

/-- The least polynomial degree of an optimal coloring at the prime frontier is exactly `k`. -/
theorem minimum_degree_of_star_injective (k : ℕ) [Fact (k + 1).Prime]
    (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k) (f : Finset α → ZMod (k + 1))
    (hproper : ∀ S : Finset α, S.card + 1 = k →
      Set.InjOn (fun a => f (insert a S)) (↑(Sᶜ) : Set α)) :
    (∃ P : MvPolynomial α (ZMod (k + 1)), P.totalDegree = k ∧
      ∀ S, S.card = k → evalIndicator P S = f S) ∧
    ∀ P : MvPolynomial α (ZMod (k + 1)),
      (∀ S, S.card = k → evalIndicator P S = f S) → k ≤ P.totalDegree := by
  have lower (P : MvPolynomial α (ZMod (k + 1)))
      (hP : ∀ S, S.card = k → evalIndicator P S = f S) : k ≤ P.totalDegree := by
    apply totalDegree_ge_of_star_injective k hk hn P
    intro S hS a ha b hb hab
    exact hproper S hS ha hb (by simpa only [hP _ (by
      rw [card_insert_of_notMem (mem_compl.mp ha), hS]), hP _ (by
      rw [card_insert_of_notMem (mem_compl.mp hb), hS])] using hab)
  obtain ⟨P, hP, hEval⟩ := exists_polynomial_on_slice k f
  exact ⟨⟨P, hP.antisymm (lower P hEval), hEval⟩, lower⟩

end Erdos835Degree
