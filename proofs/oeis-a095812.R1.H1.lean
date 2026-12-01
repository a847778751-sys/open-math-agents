import OMAReductions.R_oeis_a095812_R1

/-!
The listed values in OEIS A095812 have the prescribed finite counts.
For each first coordinate the search uses both ends of the remaining interval.
A corner below the target rules out the lower endpoint, and a corner above
the target rules out the upper endpoint. Equality gives exactly one hit among
pairs using either endpoint. These rules certify the compact numerical table.
-/

open Finset OMA.S_oeis_a095812

private def orderedPairs (target lo hi : ℕ) : Finset (ℕ × ℕ) :=
  (Icc lo hi ×ˢ Icc lo hi).filter fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = target

private theorem mem_orderedPairs {target lo hi u v : ℕ} :
    (u, v) ∈ orderedPairs target lo hi ↔ lo ≤ u ∧ u ≤ v ∧ v ≤ hi ∧ u ^ 2 + v ^ 2 = target := by
  simp only [orderedPairs, mem_filter, mem_product, mem_Icc]
  omega

private def scan (target lo hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if hi < lo then 0
    else
      let corner := lo ^ 2 + hi ^ 2
      if corner < target then scan target (lo + 1) hi fuel
      else if corner = target then 1 + scan target (lo + 1) (hi - 1) fuel
      else scan target lo (hi - 1) fuel

private theorem pairs_empty {target lo hi : ℕ} (crossed : hi < lo) :
    orderedPairs target lo hi = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v⟩ uv
  have := mem_orderedPairs.mp uv
  omega

private theorem pairs_drop_low {target lo hi : ℕ} (below : lo ^ 2 + hi ^ 2 < target) :
    orderedPairs target lo hi = orderedPairs target (lo + 1) hi := by
  ext ⟨u, v⟩
  simp only [mem_orderedPairs]
  constructor
  · rintro ⟨lu, uv, vh, sum⟩
    have vv : v ^ 2 ≤ hi ^ 2 := Nat.pow_le_pow_left vh 2
    have ul : u ≠ lo := by rintro rfl; omega
    exact ⟨by omega, uv, vh, sum⟩
  · rintro ⟨lu, uv, vh, sum⟩
    exact ⟨by omega, uv, vh, sum⟩

private theorem pairs_drop_high {target lo hi : ℕ} (hipos : 0 < hi)
    (above : target < lo ^ 2 + hi ^ 2) :
    orderedPairs target lo hi = orderedPairs target lo (hi - 1) := by
  ext ⟨u, v⟩
  simp only [mem_orderedPairs]
  constructor
  · rintro ⟨lu, uv, vh, sum⟩
    have uu : lo ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left lu 2
    have hv : v ≠ hi := by rintro rfl; omega
    exact ⟨lu, uv, by omega, sum⟩
  · rintro ⟨lu, uv, vh, sum⟩
    exact ⟨lu, uv, by omega, sum⟩

private theorem pairs_at_corner {target lo hi : ℕ} (bounds : lo ≤ hi)
    (hipos : 0 < hi) (corner : lo ^ 2 + hi ^ 2 = target) :
    orderedPairs target lo hi = insert (lo, hi) (orderedPairs target (lo + 1) (hi - 1)) := by
  ext ⟨u, v⟩
  simp only [mem_insert, mem_orderedPairs, Prod.mk.injEq]
  constructor
  · rintro ⟨lu, uv, vh, sum⟩
    by_cases hl : lo = u
    · subst u
      left
      refine ⟨rfl, ?_⟩
      by_contra! ne
      have vv : v ^ 2 < hi ^ 2 := Nat.pow_lt_pow_left (show v < hi by omega) (by decide)
      omega
    by_cases hh : v = hi
    · subst v
      left
      have uu : lo ^ 2 < u ^ 2 := Nat.pow_lt_pow_left (show lo < u by omega) (by decide)
      omega
    exact Or.inr ⟨by omega, uv, by omega, sum⟩
  · rintro (⟨rfl, rfl⟩ | ⟨lu, uv, vh, sum⟩)
    · exact ⟨le_rfl, bounds, le_rfl, corner⟩
    · exact ⟨by omega, uv, by omega, sum⟩

private theorem scan_correct {target lo hi fuel : ℕ}
    (lopos : 0 < lo) (enough : hi + 1 - lo ≤ fuel) :
    scan target lo hi fuel = (orderedPairs target lo hi).card := by
  induction fuel generalizing lo hi with
  | zero =>
    have crossed : hi < lo := by omega
    simp [scan, pairs_empty crossed]
  | succ fuel ih =>
    by_cases crossed : hi < lo
    · simp [scan, crossed, pairs_empty crossed]
    have bounds : lo ≤ hi := by omega
    have hipos : 0 < hi := by omega
    by_cases less : lo ^ 2 + hi ^ 2 < target
    · rw [scan, if_neg crossed, if_pos less, ih (by omega) (by omega), pairs_drop_low less]
    by_cases equal : lo ^ 2 + hi ^ 2 = target
    · rw [scan, if_neg crossed, if_neg less, if_pos equal, ih (by omega) (by omega),
        pairs_at_corner bounds hipos equal, card_insert_of_notMem (by
          intro h
          have := mem_orderedPairs.mp h
          omega), Nat.add_comm]
    have greater : target < lo ^ 2 + hi ^ 2 := by omega
    rw [scan, if_neg crossed, if_neg less, if_neg equal, ih lopos (by omega),
      pairs_drop_high hipos greater]

private def rowCount (m x : ℕ) : ℕ :=
  let t := m - x ^ 2
  let bound := t.sqrt
  scan t x bound (bound + 1 - x)

private def countRange (m start length : ℕ) : ℕ :=
  ∑ i ∈ range length, rowCount m (start + i)

private theorem countRange_add (m start len₁ len₂ : ℕ) :
    countRange m start (len₁ + len₂) =
      countRange m start len₁ + countRange m (start + len₁) len₂ := by
  simp only [countRange, sum_range_add, Nat.add_assoc]

private theorem row_eq (m x : ℕ) (hx : 1 ≤ x) (hxm : x ^ 2 ≤ m) :
    rowCount m x =
      (((Icc 1 m ×ˢ Icc 1 m).filter fun p : ℕ × ℕ =>
        x ≤ p.1 ∧ p.1 ≤ p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = m)).card := by
  unfold rowCount
  rw [scan_correct (by omega) le_rfl]
  congr 1
  ext ⟨y, z⟩
  simp only [mem_orderedPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨xy, yz, zbound, sum⟩
    have small : z ≤ m := zbound.trans ((Nat.sqrt_le_self _).trans (by omega))
    exact ⟨⟨⟨hx.trans xy, yz.trans small⟩, ⟨hx.trans (xy.trans yz), small⟩⟩, xy, yz, by omega⟩
  · rintro ⟨_, xy, yz, sum⟩
    exact ⟨xy, yz, Nat.le_sqrt'.mpr (by omega), by omega⟩

private theorem r_eq_countRange (m : ℕ) : r m = countRange m 1 (m / 3).sqrt := by
  unfold r countRange
  rw [card_eq_sum_ones, sum_filter, sum_product]
  have hsum := sum_Ico_eq_sum_range (rowCount m) 1 ((m / 3).sqrt + 1)
  rw [Nat.add_sub_cancel] at hsum
  rw [← hsum]
  have hinterval : Ico 1 ((m / 3).sqrt + 1) = Icc 1 (m / 3).sqrt := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hinterval]
  have hsub : Icc 1 (m / 3).sqrt ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨lo, hi.trans ((Nat.sqrt_le_self _).trans (by omega))⟩
  rw [← sum_subset hsub (f := fun x =>
    ∑ p ∈ Icc 1 m ×ˢ Icc 1 m, if x ≤ p.1 ∧ p.1 ≤ p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = m then 1 else 0)]
  · apply sum_congr rfl
    intro x hx
    have xsmall : x ^ 2 ≤ m / 3 := Nat.le_sqrt'.mp (mem_Icc.mp hx).2
    rw [row_eq m x (mem_Icc.mp hx).1 (by omega), card_eq_sum_ones, sum_filter]
  · intro x hx hbad
    have hxlo : 1 ≤ x := (mem_Icc.mp hx).1
    have hbig : m / 3 < x ^ 2 := Nat.sqrt_lt'.mp (by
      by_contra! within
      exact hbad (mem_Icc.mpr ⟨hxlo, within⟩))
    apply sum_eq_zero
    intro ⟨y, z⟩ _
    apply if_neg
    rintro ⟨xy, yz, sum⟩
    change x ^ 2 + y ^ 2 + z ^ 2 = m at sum
    have y2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left xy 2
    have z2 : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left yz 2
    omega

-- Each entry is (number of consecutive first coordinates, number of hits).
private def blocks : List (List (ℕ × ℕ)) := [
  [(16, 1)],
  [(16, 2), (9, 0)],
  [(16, 3), (16, 0), (3, 0)],
  [(16, 2), (16, 1), (13, 1)],
  [(16, 2), (16, 1), (16, 1), (16, 1), (3, 0)],
  [(16, 0), (16, 1), (16, 4), (16, 1), (9, 0)],
  [(16, 2), (16, 2), (16, 1), (16, 1), (16, 1), (4, 0)],
  [(16, 1), (16, 1), (16, 3), (16, 0), (16, 2), (16, 1), (11, 0)],
  [(16, 1), (16, 1), (16, 3), (16, 2), (16, 0), (16, 2), (16, 0), (15, 0)],
  [(16, 2), (16, 3), (16, 0), (16, 2), (16, 1), (16, 1), (16, 1), (16, 0), (7, 0)],
  [(16, 2), (16, 2), (16, 3), (16, 0), (16, 1), (16, 0), (16, 0), (16, 1), (16, 1), (16, 1),
    (8, 0)],
  [(16, 3), (16, 3), (16, 2), (16, 0), (16, 1), (16, 1), (16, 1), (16, 0), (16, 1), (16, 0),
    (13, 0)],
  [(16, 0), (16, 1), (16, 3), (16, 2), (16, 3), (16, 1), (16, 0), (16, 2), (16, 0), (16, 1),
    (16, 0), (16, 0), (1, 0)],
  [(16, 2), (16, 2), (16, 2), (16, 1), (16, 0), (16, 1), (16, 3), (16, 1), (16, 1), (16, 1),
    (16, 0), (9, 0)],
  [(16, 1), (16, 2), (16, 1), (16, 1), (16, 0), (16, 1), (16, 3), (16, 1), (16, 2), (16, 0),
    (16, 1), (16, 0), (16, 1), (16, 1), (11, 0)],
  [(16, 3), (16, 1), (16, 2), (16, 2), (16, 2), (16, 1), (16, 1), (16, 1), (16, 1), (16, 1),
    (16, 1), (16, 0), (16, 0), (5, 0)],
  [(16, 3), (16, 3), (16, 2), (16, 1), (16, 0), (16, 4), (16, 0), (16, 0), (16, 0), (16, 0),
    (16, 0), (16, 0), (16, 2), (16, 1), (16, 0), (16, 1), (16, 0)],
  [(16, 2), (16, 2), (16, 2), (16, 2), (16, 1), (16, 1), (16, 1), (16, 0), (16, 1), (16, 2),
    (16, 0), (16, 0), (16, 2), (16, 0), (16, 2), (16, 0), (9, 0)],
  [(16, 5), (16, 1), (16, 0), (16, 1), (16, 2), (16, 1), (16, 1), (16, 1), (16, 1), (16, 2),
    (16, 1), (16, 0), (16, 1), (16, 0), (16, 1), (16, 1), (16, 0), (16, 0), (16, 0), (6, 0)],
  [(16, 3), (16, 0), (16, 2), (16, 5), (16, 2), (16, 0), (16, 1), (16, 0), (16, 1), (16, 0),
    (16, 3), (16, 0), (16, 1), (16, 1), (16, 1), (16, 0), (16, 0), (16, 0), (2, 0)],
  [(16, 3), (16, 3), (16, 2), (16, 2), (16, 0), (16, 0), (16, 3), (16, 2), (16, 1), (16, 1),
    (16, 0), (16, 1), (16, 1), (16, 0), (16, 0), (16, 1), (16, 0), (16, 0), (16, 0), (10, 1)],
  [(16, 1), (16, 3), (16, 1), (16, 1), (16, 0), (16, 1), (16, 2), (16, 1), (16, 1), (16, 4),
    (16, 0), (16, 1), (16, 1), (16, 1), (16, 1), (16, 1), (16, 0), (16, 2), (16, 0), (16, 0),
    (6, 0)],
  [(16, 3), (16, 2), (16, 0), (16, 4), (16, 2), (16, 1), (16, 0), (16, 2), (16, 1), (16, 2),
    (16, 1), (16, 0), (16, 0), (16, 0), (16, 0), (16, 2), (16, 1), (16, 1), (16, 0), (16, 1),
    (16, 0), (16, 0), (16, 0), (16, 0), (8, 0)],
  [(16, 1), (16, 1), (16, 4), (16, 2), (16, 2), (16, 1), (16, 0), (16, 0), (16, 0), (16, 3),
    (16, 2), (16, 0), (16, 2), (16, 0), (16, 1), (16, 2), (16, 1), (16, 1), (16, 1), (16, 0),
    (16, 0), (16, 0), (1, 0)],
  [(16, 4), (16, 2), (16, 2), (16, 2), (16, 5), (16, 0), (16, 0), (16, 2), (16, 2), (16, 1),
    (16, 0), (16, 0), (16, 0), (16, 0), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1), (16, 0),
    (16, 0), (16, 1), (10, 0)],
  [(16, 1), (16, 1), (16, 1), (16, 3), (16, 1), (16, 0), (16, 2), (16, 0), (16, 3), (16, 1),
    (16, 2), (16, 2), (16, 2), (16, 0), (16, 1), (16, 0), (16, 1), (16, 0), (16, 2), (16, 0),
    (16, 1), (16, 1), (16, 0), (16, 0), (16, 1), (16, 0), (10, 0)],
  [(16, 1), (16, 2), (16, 1), (16, 2), (16, 1), (16, 0), (16, 2), (16, 2), (16, 1), (16, 0),
    (16, 3), (16, 3), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1), (16, 1), (16, 1), (16, 2),
    (16, 0), (16, 0), (16, 0), (16, 0), (16, 1), (9, 0)],
  [(16, 2), (16, 1), (16, 0), (16, 2), (16, 1), (16, 5), (16, 1), (16, 0), (16, 1), (16, 1),
    (16, 2), (16, 2), (16, 0), (16, 0), (16, 1), (16, 2), (16, 0), (16, 3), (16, 2), (16, 1),
    (16, 1), (16, 0), (16, 0), (16, 0), (16, 0), (16, 0), (5, 0)],
  [(16, 3), (16, 1), (16, 2), (16, 0), (16, 0), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1),
    (16, 0), (16, 2), (16, 1), (16, 0), (16, 4), (16, 1), (16, 1), (16, 1), (16, 0), (16, 2),
    (16, 1), (16, 2), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1), (16, 0), (5, 0)],
  [(16, 2), (16, 3), (16, 1), (16, 0), (16, 1), (16, 2), (16, 1), (16, 1), (16, 1), (16, 1),
    (16, 1), (16, 2), (16, 1), (16, 1), (16, 2), (16, 0), (16, 3), (16, 1), (16, 3), (16, 0),
    (16, 1), (16, 0), (16, 0), (16, 0), (16, 2), (16, 0), (16, 0), (11, 0)],
  [(16, 2), (16, 1), (16, 3), (16, 3), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1), (16, 1),
    (16, 1), (16, 2), (16, 1), (16, 4), (16, 1), (16, 0), (16, 0), (16, 1), (16, 1), (16, 0),
    (16, 1), (16, 1), (16, 1), (16, 2), (16, 0), (16, 1), (16, 0), (16, 0), (16, 0), (6, 0)],
  [(16, 2), (16, 1), (16, 2), (16, 1), (16, 1), (16, 1), (16, 2), (16, 1), (16, 1), (16, 2),
    (16, 1), (16, 1), (16, 2), (16, 2), (16, 2), (16, 0), (16, 2), (16, 2), (16, 1), (16, 0),
    (16, 0), (16, 1), (16, 0), (16, 1), (16, 0), (16, 0), (16, 0), (16, 3), (16, 0), (16, 0),
    (16, 0), (16, 0), (16, 0), (16, 0), (16, 0), (14, 0)],
  [(16, 1), (16, 2), (16, 2), (16, 0), (16, 2), (16, 5), (16, 0), (16, 1), (16, 0), (16, 3),
    (16, 1), (16, 2), (16, 1), (16, 1), (16, 2), (16, 3), (16, 1), (16, 1), (16, 0), (16, 0),
    (16, 0), (16, 1), (16, 0), (16, 1), (16, 1), (16, 1), (16, 0), (16, 0), (16, 0), (16, 1),
    (4, 0)],
  [(16, 1), (16, 3), (16, 3), (16, 2), (16, 1), (16, 1), (16, 0), (16, 2), (16, 0), (16, 3),
    (16, 1), (16, 2), (16, 1), (16, 1), (16, 0), (16, 1), (16, 1), (16, 2), (16, 1), (16, 0),
    (16, 1), (16, 0), (16, 0), (16, 0), (16, 2), (16, 1), (16, 1), (16, 0), (16, 0), (16, 1),
    (16, 1), (16, 0), (16, 1), (16, 0), (16, 0), (5, 0)]
]

private def certifies (m start : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (length, count) :: tail =>
    countRange m start length = count ∧ certifies m (start + length) tail

private theorem certifies_sound (m start : ℕ) (checks : List (ℕ × ℕ))
    (h : certifies m start checks) :
    countRange m start (checks.map Prod.fst).sum = (checks.map Prod.snd).sum := by
  induction checks generalizing start with
  | nil => simp [countRange]
  | cons head tail ih =>
    rcases head with ⟨length, count⟩
    rcases h with ⟨first, rest⟩
    simp only [List.map_cons, List.sum_cons, countRange_add]
    rw [first, ih (start + length) rest]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_blocks (i : ℕ) (hi : i < 34) :
    certifies (vals.getD i 0) 1 (blocks.getD i []) := by
  interval_cases i
  all_goals
    simp only [vals, blocks, List.getD_cons_zero, List.getD_cons_succ, certifies]
    repeat' apply And.intro
    all_goals decide +kernel

private theorem checked_totals (i : ℕ) (hi : i < 34) :
    ((blocks.getD i []).map Prod.fst).sum = ((vals.getD i 0) / 3).sqrt ∧
    ((blocks.getD i []).map Prod.snd).sum = i + 1 ∧ ¬ 4 ∣ vals.getD i 0 := by
  interval_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a095812_R1.H1 := by
  intro i hi
  change i < 34 at hi
  change ¬ 4 ∣ vals.getD i 0 ∧ r (vals.getD i 0) = i + 1
  obtain ⟨bounds, total, h4⟩ := checked_totals i hi
  have hcount := certifies_sound (vals.getD i 0) 1 (blocks.getD i []) (checked_blocks i hi)
  exact ⟨h4, by rwa [r_eq_countRange, ← bounds, hcount]⟩
