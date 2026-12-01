import Erdos835Symmetry

/-! Color classes have equal sizes even after restricting to blocks above a fixed subset. -/

namespace Erdos835Symmetry

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {k p : ℕ}

private abbrev Block (α : Type*) (k : ℕ) := {A : Finset α // A.card = k}

omit [Fintype α] in
private lemma erase_for_cover {T A : Finset α} (hTA : T ⊆ A) (hCard : T.card + 1 = A.card) :
    ∃ a ∈ A, a ∉ T ∧ A.erase a = T := by
  obtain ⟨a, haA, haT⟩ := exists_mem_notMem_of_card_lt_card (by omega : T.card < A.card)
  have hsub : T ⊆ A.erase a := fun b hb => mem_erase.mpr ⟨fun he => haT (he ▸ hb), hTA hb⟩
  refine ⟨a, haA, haT, (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [card_erase_of_mem haA]
  omega

private lemma star_unique_color (hα : Fintype.card α = 2 * k)
    {c : Block α k → Fin (k + 1)} (hc : Proper c)
    (T : Finset α) (hT : T.card + 1 = k) (i : Fin (k + 1)) :
    ∃! A : Block α k, T ⊆ A.val ∧ c A = i := by
  let extend (a : ↑(Tᶜ : Finset α)) : Block α k :=
    ⟨insert a.val T, by rw [card_insert_of_notMem (mem_compl.mp a.property), hT]⟩
  have hInj : Function.Injective (fun a => c (extend a)) := by
    intro a b heq
    apply Subtype.ext
    by_contra hne
    have ha : a.val ∉ T := mem_compl.mp a.property
    have hb : b.val ∉ T := mem_compl.mp b.property
    have haB : a.val ∉ insert b.val T := by simp [hne, ha]
    have hab : (extend a).val ≠ (extend b).val := by
      change insert a.val T ≠ insert b.val T
      intro he
      exact haB (he ▸ mem_insert_self a.val T)
    have hUnion : ((extend a).val ∪ (extend b).val).card = k + 1 := by
      have he : insert a.val T ∪ insert b.val T = insert a.val (insert b.val T) := by
        ext x
        simp only [mem_union, mem_insert]
        tauto
      change (insert a.val T ∪ insert b.val T).card = k + 1
      rw [he, card_insert_of_notMem haB, card_insert_of_notMem hb, hT]
    exact hc (extend a) (extend b) hab hUnion heq
  have hCard : Fintype.card (↑(Tᶜ : Finset α)) = Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin, card_compl, hα]
    omega
  have hSurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, hCard⟩).2
  obtain ⟨a, ha⟩ := hSurj i
  refine ⟨extend a, ⟨subset_insert _ _, ha⟩, ?_⟩
  intro B hB
  obtain ⟨b, hb, hbT, hErase⟩ := erase_for_cover hB.1 (hT.trans B.property.symm)
  let b' : ↑(Tᶜ : Finset α) := ⟨b, mem_compl.mpr hbT⟩
  have hExtend : extend b' = B := by
    apply Subtype.ext
    change insert b T = B.val
    rw [← hErase, insert_erase hb]
  have hba := hInj ((congrArg c hExtend).trans (hB.2.trans ha.symm))
  exact hExtend.symm.trans (congrArg extend hba)

private def above (S : Finset α) (k : ℕ) : Finset (Block α k) :=
  univ.filter (fun A => S ⊆ A.val)

private def ofColor {c : Block α k → Fin (k + 1)} (S : Finset α) (i : Fin (k + 1)) :
    Finset (Block α k) := (above S k).filter (fun A => c A = i)

private lemma ofColor_eq_filter {c : Block α k → Fin (k + 1)} (S : Finset α) (i : Fin (k + 1)) :
    ofColor (c := c) S i = univ.filter (fun A => S ⊆ A.val ∧ c A = i) := by
  rw [ofColor, above, filter_filter]

private lemma same_color_card_precursors (hα : Fintype.card α = 2 * k)
    (hp : 0 < p) (hpk : p ≤ k) {c : Block α k → Fin (k + 1)} (hc : Proper c)
    (S : Finset α) (hS : S.card = k - p) (i : Fin (k + 1)) :
    (ofColor (c := c) S i).card * p =
      (univ.filter (fun T : Finset α => S ⊆ T ∧ T.card + 1 = k)).card := by
  classical
  let upper := ofColor (c := c) S i
  let lower : Finset (Finset α) := univ.filter (fun T => S ⊆ T ∧ T.card + 1 = k)
  let del (A : Block α k) := (A.val \ S).image (A.val.erase)
  have upMem {A : Block α k} (hA : A ∈ upper) : S ⊆ A.val ∧ c A = i := by
    simpa only [upper, ofColor_eq_filter, mem_filter, mem_univ, true_and] using hA
  have lowerMem {A : Block α k} (hA : A ∈ upper) {T : Finset α} (hT : T ∈ del A) :
      T ∈ lower := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hT
    have h := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨mem_univ _, fun b hb => ?_, ?_⟩
    · exact mem_erase.mpr ⟨fun he => h.2 (he ▸ hb), (upMem hA).1 hb⟩
    · rw [card_erase_of_mem h.1, A.property]
      have := hp.trans_le hpk
      omega
  have hPair : (↑upper : Set (Block α k)).PairwiseDisjoint del := by
    intro A hA B hB hAB
    apply disjoint_left.mpr
    intro T hTA hTB
    obtain ⟨_, hST, hT⟩ := mem_filter.mp (lowerMem hA hTA)
    obtain ⟨_, _, hUnique⟩ := star_unique_color hα hc T hT i
    have hsub {C : Block α k} (hTC : T ∈ del C) : T ⊆ C.val := by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hTC
      exact erase_subset _ _
    exact hAB ((hUnique A ⟨hsub hTA, (upMem hA).2⟩).trans
      (hUnique B ⟨hsub hTB, (upMem hB).2⟩).symm)
  have hUnion : upper.biUnion del = lower := by
    ext T
    constructor
    · intro hT
      obtain ⟨A, hA, hTA⟩ := mem_biUnion.mp hT
      exact lowerMem hA hTA
    · intro hT
      obtain ⟨_, hST, hTCard⟩ := mem_filter.mp hT
      obtain ⟨A, ⟨hTA, hAi⟩, _⟩ := star_unique_color hα hc T hTCard i
      obtain ⟨a, haA, haT, he⟩ := erase_for_cover hTA (hTCard.trans A.property.symm)
      have hA : A ∈ upper := by
        simp only [upper, ofColor_eq_filter, mem_filter, mem_univ, true_and]
        exact ⟨hST.trans hTA, hAi⟩
      exact mem_biUnion.mpr ⟨A, hA, mem_image.mpr ⟨a,
        mem_sdiff.mpr ⟨haA, fun haS => haT (hST haS)⟩, he⟩⟩
  have hDelCard (A : Block α k) (hA : A ∈ upper) : (del A).card = p := by
    have hDelInj : Set.InjOn (A.val.erase) (↑(A.val \ S) : Set α) := by
      intro a ha b hb he
      by_contra hne
      have haA := (mem_sdiff.mp (show a ∈ A.val \ S from ha)).1
      exact (notMem_erase a A.val) (he.symm ▸ mem_erase.mpr ⟨hne, haA⟩)
    dsimp only [del]
    rw [card_image_of_injOn hDelInj, card_sdiff_of_subset (upMem hA).1, A.property, hS]
    omega
  calc
    upper.card * p = ∑ _ ∈ upper, p := by simp
    _ = ∑ A ∈ upper, (del A).card := sum_congr rfl fun A hA => (hDelCard A hA).symm
    _ = (upper.biUnion del).card := (card_biUnion hPair).symm
    _ = lower.card := congrArg card hUnion

private lemma card_above (hα : Fintype.card α = 2 * k) (hpk : p ≤ k)
    (S : Finset α) (hS : S.card = k - p) : (above S k).card = (k + p).choose p := by
  classical
  let V := (univ : Finset α).powersetCard k
  have heq : (above S k).image Subtype.val = V.filter (fun A => S ⊆ A) := by
    ext A
    simp only [above, mem_image, mem_filter, mem_univ, true_and, V, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · rintro ⟨⟨B, hB⟩, hSB, rfl⟩
      exact ⟨hB, hSB⟩
    · rintro ⟨hA, hSA⟩
      exact ⟨⟨A, hA⟩, hSA, rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective, heq]
  dsimp only [V]
  rw [card_filter_powersetCard_subset S univ k (subset_univ _) (by omega), card_univ, hα, hS]
  congr 1 <;> omega

/-- Each color occurs equally often among blocks containing a fixed subset. -/
theorem color_extensions_card_mul (hα : Fintype.card α = 2 * k)
    (hp : 0 < p) (hpk : p ≤ k) {c : {A : Finset α // A.card = k} → Fin (k + 1)}
    (hc : Proper c) (S : Finset α) (hS : S.card = k - p) (i : Fin (k + 1)) :
    ((univ.filter fun A => S ⊆ A.val ∧ c A = i).card) * (k + 1) = (k + p).choose p := by
  classical
  have heq (j : Fin (k + 1)) : (ofColor (c := c) S j).card = (ofColor (c := c) S i).card :=
    Nat.eq_of_mul_eq_mul_right hp ((same_color_card_precursors hα hp hpk hc S hS j).trans
      (same_color_card_precursors hα hp hpk hc S hS i).symm)
  have hsum : (above S k).card = ∑ j : Fin (k + 1), (ofColor (c := c) S j).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [← ofColor_eq_filter, ← card_above hα hpk S hS, hsum]
  simp [heq, Nat.mul_comm]

end Erdos835Symmetry
