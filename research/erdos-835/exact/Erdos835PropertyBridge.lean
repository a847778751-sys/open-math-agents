import FormalConjectures.ErdosProblems.«835»

/-! Extract proper-coloring data from the exact Erdős 835 statement. -/

namespace Erdos835

open Finset

private abbrev Block (k : ℕ) := {s : Finset (Fin (2 * k)) // s.card = k}

private lemma card_blocks_in_one_larger (k : ℕ) (A : Finset (Fin (2 * k)))
    (hA : A.card = k + 1) :
    ((univ : Finset (Block k)).filter fun s => s.val ⊂ A).card = k + 1 := by
  classical
  let eraseAt (a : A) : Block k := ⟨A.erase a.val, by rw [card_erase_of_mem a.property, hA]; omega⟩
  have hInj : Function.Injective eraseAt := by
    intro a b h
    apply Subtype.ext
    by_contra hn
    have hm : a.val ∈ A.erase b.val := mem_erase.mpr ⟨hn, a.property⟩
    have heq : A.erase a.val = A.erase b.val := congrArg Subtype.val h
    rw [← heq] at hm
    exact notMem_erase a.val A hm
  have hAll : (univ : Finset (Block k)).filter (fun s => s.val ⊂ A) =
      (univ : Finset A).image eraseAt := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hs
      obtain ⟨a, haA, has⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hs)
      have hsub : s.val ⊆ A.erase a := fun b hb =>
        mem_erase.mpr ⟨fun h => has (h ▸ hb), hs.le hb⟩
      have heq := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem haA, hA, s.property]; omega)
      exact ⟨⟨a, haA⟩, Subtype.ext heq.symm⟩
    · rintro ⟨a, rfl⟩
      change A.erase a.val ⊂ A
      exact erase_ssubset a.property
  rw [hAll, card_image_of_injective _ hInj, card_univ, Fintype.card_coe, hA]

/-- In the exact registered property, any two distinct `k`-subsets in one
`(k+1)`-set receive different colors. -/
theorem property_color_separates (k : ℕ) (h : Property k) :
    ∃ c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1),
      ∀ u v, u ≠ v → (u.val ∪ v.val).card = k + 1 → c u ≠ c v := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun u v huv hcard heq => ?_⟩
  let A := u.val ∪ v.val
  let V := (univ : Finset (Block k)).filter fun s => s.val ⊂ A
  have hV : V.card = k + 1 := card_blocks_in_one_larger k A hcard
  have hcv : V.image c = (univ : Finset (Fin (k + 1))) := hc A hcard
  have hinj : Set.InjOn c (↑V : Set (Block k)) := injOn_of_card_image_eq (by
    rw [hcv, card_univ, Fintype.card_fin, hV])
  have inV (w : Block k) (hw : w.val ⊆ A) : w ∈ V := by
    refine mem_filter.mpr ⟨mem_univ _, Finset.ssubset_iff_subset_ne.mpr ⟨hw, ?_⟩⟩
    apply (card_lt_card_iff_of_subset hw).mp
    rw [w.property, hcard]
    omega
  exact huv (hinj (inV u subset_union_left) (inV v subset_union_right) heq)

/-- The exact registered property yields a proper coloring of the Johnson graph. -/
theorem nonempty_coloring_of_property (k : ℕ) (h : Property k) :
    Nonempty ((SimpleGraph.johnson (2 * k) k).Coloring (Fin (k + 1))) := by
  obtain ⟨c, hc⟩ := property_color_separates k h
  refine ⟨SimpleGraph.Coloring.mk c (fun {u v} hAdj => ?_)⟩
  apply hc u v hAdj.ne
  have hi : (u.val ∩ v.val).card + 1 = k := hAdj
  have hsum := card_union_add_card_inter u.val v.val
  rw [u.property, v.property] at hsum
  omega

end Erdos835
