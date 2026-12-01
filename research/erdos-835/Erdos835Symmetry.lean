import Mathlib

/-!
# Point-permutation symmetries of Johnson colorings

A color-preserving permutation of a proper coloring of the middle layer has
constant cycle length, and that length divides the layer size.
-/

open Finset Equiv Equiv.Perm

namespace Erdos835Symmetry

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The length of the cycle containing a point, counting a fixed point as length one. -/
def cycleLength (σ : Perm α) (a : α) : ℕ := by
  classical
  exact orderOf (σ.cycleOf a)

private theorem cycleLength_pos (σ : Perm α) (a : α) : 0 < cycleLength σ a := by
  classical
  exact orderOf_pos (σ.cycleOf a)

theorem cycleLength_eq_one_iff (σ : Perm α) (a : α) :
    cycleLength σ a = 1 ↔ σ a = a := by
  classical
  rw [cycleLength, orderOf_eq_one_iff, cycleOf_eq_one_iff]

private theorem cycleLength_eq_support_card {σ : Perm α} {a : α} (ha : σ a ≠ a) :
    cycleLength σ a = (σ.cycleOf a).support.card := by
  classical
  exact (isCycle_cycleOf σ ha).orderOf

/-- The full orbit of a point under a permutation. -/
def orbit (σ : Perm α) (a : α) : Finset α := by
  classical
  exact univ.filter (σ.SameCycle a)

theorem mem_orbit {σ : Perm α} {a b : α} : b ∈ orbit σ a ↔ σ.SameCycle a b := by
  classical
  simp [orbit]

private theorem self_mem_orbit (σ : Perm α) (a : α) : a ∈ orbit σ a :=
  mem_orbit.mpr (SameCycle.refl σ a)

private theorem orbit_eq_of_mem {σ : Perm α} {a b : α} (h : b ∈ orbit σ a) :
    orbit σ a = orbit σ b := by
  apply Finset.ext
  intro c
  simp only [mem_orbit]
  exact ⟨fun hac => (mem_orbit.mp h).symm.trans hac, (mem_orbit.mp h).trans⟩

/-- The first `r` consecutive points of the orbit, starting at `a`. -/
def segment (σ : Perm α) (a : α) (r : ℕ) : Finset α :=
  (range r).image fun i => (σ ^ i) a

omit [Fintype α] in
private theorem mem_segment {σ : Perm α} {a b : α} {r : ℕ} :
    b ∈ segment σ a r ↔ ∃ i < r, (σ ^ i) a = b := by
  simp [segment]

private theorem segment_subset_orbit (σ : Perm α) (a : α) (r : ℕ) :
    segment σ a r ⊆ orbit σ a := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_segment.mp hx
  exact mem_orbit.mpr ((SameCycle.refl σ a).pow_right (n := i))

private theorem pow_eq_of_lt_cycleLength {σ : Perm α} {a : α} {i j : ℕ}
    (hi : i < cycleLength σ a) (hj : j < cycleLength σ a) (h : (σ ^ i) a = (σ ^ j) a) :
    i = j := by
  classical
  by_cases ha : σ a = a
  · rw [(cycleLength_eq_one_iff σ a).mpr ha] at hi hj
    omega
  · have hi' : i < #(σ.cycleOf a).support := (cycleLength_eq_support_card ha) ▸ hi
    have hj' : j < #(σ.cycleOf a).support := (cycleLength_eq_support_card ha) ▸ hj
    have h' : (σ ^ (i : ℤ)) a = (σ ^ (j : ℤ)) a := by exact_mod_cast h
    have hm := (zpow_eq_zpow_on_iff σ ha).mp h'
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi'),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
    exact_mod_cast hm

theorem card_segment {σ : Perm α} {a : α} {r : ℕ} (hr : r ≤ cycleLength σ a) :
    (segment σ a r).card = r := by
  unfold segment
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  exact pow_eq_of_lt_cycleLength ((mem_range.mp hi).trans_le hr) ((mem_range.mp hj).trans_le hr) hij

private theorem orbit_eq_segment (σ : Perm α) (a : α) :
    orbit σ a = segment σ a (cycleLength σ a) := by
  classical
  refine subset_antisymm ?_ (segment_subset_orbit σ a _)
  intro b hb
  have hab := mem_orbit.mp hb
  by_cases ha : σ a = a
  · obtain ⟨j, rfl⟩ := hab
    exact mem_segment.mpr ⟨0, cycleLength_pos σ a, by
      simp [zpow_apply_eq_self_of_apply_eq_self ha]⟩
  · rw [cycleLength_eq_support_card ha]
    exact mem_segment.mpr (hab.exists_pow_eq_of_mem_support (mem_support.mpr ha))

theorem card_orbit (σ : Perm α) (a : α) : (orbit σ a).card = cycleLength σ a := by
  rw [orbit_eq_segment]
  exact card_segment le_rfl

omit [Fintype α] in
private theorem segment_union_map (σ : Perm α) (a : α) {r : ℕ} (hr : 0 < r) :
    segment σ a r ∪ (segment σ a r).map σ.toEmbedding = segment σ a (r + 1) := by
  ext x
  simp only [mem_union, mem_map, mem_segment, Equiv.toEmbedding_apply]
  constructor
  · rintro (⟨i, hi, hix⟩ | ⟨y, ⟨i, hi, rfl⟩, hix⟩)
    · exact ⟨i, hi.trans (Nat.lt_succ_self r), hix⟩
    · exact ⟨i + 1, by omega, by rwa [pow_succ', mul_apply]⟩
  · rintro ⟨i, hi, rfl⟩
    match i with
    | 0 => exact Or.inl ⟨0, hr, rfl⟩
    | j + 1 => exact Or.inr ⟨(σ ^ j) a, ⟨j, by omega, rfl⟩, by rw [pow_succ', mul_apply]⟩

private theorem point_not_mem_shifted_segment {σ : Perm α} {a : α} {r : ℕ}
    (hr : r < cycleLength σ a) : a ∉ (segment σ a r).map σ.toEmbedding := by
  intro h
  obtain ⟨y, hy, heq⟩ := mem_map.mp h
  obtain ⟨i, hi, rfl⟩ := mem_segment.mp hy
  have heq' : (σ ^ (i + 1)) a = (σ ^ 0) a := by
    rw [pow_succ', mul_apply, pow_zero, one_apply]
    exact heq
  have := pow_eq_of_lt_cycleLength (by omega) (cycleLength_pos σ a) heq'
  omega

private def Stable (σ : Perm α) (T : Finset α) : Prop :=
  ∀ a ∈ T, orbit σ a ⊆ T

private theorem stable_orbit (σ : Perm α) (a : α) : Stable σ (orbit σ a) := by
  intro b hb
  rw [← orbit_eq_of_mem hb]

private theorem Stable.union {σ : Perm α} {T U : Finset α}
    (hT : Stable σ T) (hU : Stable σ U) : Stable σ (T ∪ U) := by
  intro a ha b hb
  rcases mem_union.mp ha with h | h
  · exact mem_union_left _ (hT a h hb)
  · exact mem_union_right _ (hU a h hb)

private theorem Stable.sdiff {σ : Perm α} {T U : Finset α}
    (hT : Stable σ T) (hU : Stable σ U) : Stable σ (T \ U) := by
  intro a ha b hb
  obtain ⟨haT, haU⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hT a haT hb, fun hbU => haU (hU b hbU ?_)⟩
  exact mem_orbit.mpr (mem_orbit.mp hb).symm

private theorem Stable.compl {σ : Perm α} {T : Finset α} (hT : Stable σ T) :
    Stable σ Tᶜ := by
  simpa only [compl_eq_univ_sdiff] using
    Stable.sdiff (T := univ) (fun _ _ => subset_univ _) hT

private theorem Stable.map_eq {σ : Perm α} {T : Finset α} (hT : Stable σ T) :
    T.map σ.toEmbedding = T := by
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact hT a ha (mem_orbit.mpr ((SameCycle.refl σ a).pow_right (n := 1)))

private theorem stable_of_map_eq {σ : Perm α} {T : Finset α}
    (hT : T.map σ.toEmbedding = T) : Stable σ T := by
  intro a ha b hb
  have hall (n : ℕ) : (σ ^ n) a ∈ T := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', mul_apply, ← hT]
      exact mem_map.mpr ⟨(σ ^ n) a, ih, rfl⟩
  obtain ⟨n, _, _, rfl⟩ := SameCycle.exists_pow_eq σ (mem_orbit.mp hb)
  exact hall n

private theorem Stable.disjoint_orbit {σ : Perm α} {T : Finset α}
    (hT : Stable σ T) {a : α} (ha : a ∉ T) : Disjoint T (orbit σ a) := by
  refine disjoint_left.mpr fun b hb hab => ha (hT b hb ?_)
  exact mem_orbit.mpr (mem_orbit.mp hab).symm

/-- Coloring condition for adjacent vertices of the Johnson graph. -/
def Proper {κ : Type*} {k : ℕ} (c : {S : Finset α // S.card = k} → κ) : Prop :=
  ∀ A B : {S : Finset α // S.card = k},
    A.1 ≠ B.1 → (A.1 ∪ B.1).card = k + 1 → c A ≠ c B

/-- The permutation on points fixes the color of each `k`-set. -/
def PreservesColor {κ : Type*} {k : ℕ} (c : {S : Finset α // S.card = k} → κ)
    (σ : Perm α) : Prop :=
  ∀ A : {S : Finset α // S.card = k}, c ⟨A.1.map σ.toEmbedding, by simpa using A.2⟩ = c A

variable {κ : Type*} {k : ℕ} {c : {S : Finset α // S.card = k} → κ} {σ : Perm α}

private theorem cannot_cut_orbit (hc : Proper c) (hσ : PreservesColor c σ)
    {T : Finset α} (hT : Stable σ T) {a : α} (ha : a ∉ T) {r : ℕ}
    (hr : 0 < r) (hr' : r < cycleLength σ a) (hk : T.card + r = k) : False := by
  let U := T ∪ segment σ a r
  have hU : U.card = k := by
    rw [Finset.card_union_of_disjoint ((hT.disjoint_orbit ha).mono_right
      (segment_subset_orbit σ a r)), card_segment hr'.le, hk]
  have hUmap : U.map σ.toEmbedding = T ∪ (segment σ a r).map σ.toEmbedding := by
    simp only [U, map_union, hT.map_eq]
  have hne : U ≠ U.map σ.toEmbedding := by
    intro heq
    have hmem : a ∈ U := mem_union_right _ (mem_segment.mpr ⟨0, hr, rfl⟩)
    have hshift : a ∈ T ∪ (segment σ a r).map σ.toEmbedding := (heq.trans hUmap) ▸ hmem
    exact (mem_union.mp hshift).elim ha (point_not_mem_shifted_segment hr')
  have hunion : U ∪ U.map σ.toEmbedding = T ∪ segment σ a (r + 1) := by
    rw [hUmap, ← segment_union_map σ a hr]
    ext x
    simp only [U, mem_union]
    tauto
  have hcard : (U ∪ U.map σ.toEmbedding).card = k + 1 := by
    rw [hunion, Finset.card_union_of_disjoint ((hT.disjoint_orbit ha).mono_right
      (segment_subset_orbit σ a (r + 1))), card_segment hr']
    omega
  let A : {S : Finset α // S.card = k} := ⟨U, hU⟩
  let B : {S : Finset α // S.card = k} := ⟨U.map σ.toEmbedding, by simpa using hU⟩
  exact hc A B hne hcard (hσ A).symm

private theorem exists_stable_middle_layer (hc : Proper c) (hσ : PreservesColor c σ)
    (hα : Fintype.card α = 2 * k) : ∃ T : Finset α, Stable σ T ∧ T.card = k := by
  classical
  let sets := univ.filter fun T : Finset α => Stable σ T ∧ T.card ≤ k
  have h_empty : (∅ : Finset α) ∈ sets := by
    exact mem_filter.mpr ⟨mem_univ _, by simp [Stable]⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image sets card ⟨∅, h_empty⟩
  obtain ⟨hst, hcard⟩ := (mem_filter.mp hT).2
  by_cases hTk : T.card = k
  · exact ⟨T, hst, hTk⟩
  have hcardlt : T.card < k := lt_of_le_of_ne hcard hTk
  have hTc : 0 < Tᶜ.card := by rw [card_compl, hα]; omega
  obtain ⟨a, ha⟩ := card_pos.mp hTc
  have hanot := mem_compl.mp ha
  have hadd : (T ∪ orbit σ a).card = T.card + cycleLength σ a := by
    rw [Finset.card_union_of_disjoint (hst.disjoint_orbit hanot), card_orbit]
  have hlen : k - T.card < cycleLength σ a := by
    by_contra h
    have hU : T ∪ orbit σ a ∈ sets := by
      refine mem_filter.mpr ⟨mem_univ _, hst.union (stable_orbit σ a), ?_⟩
      rw [hadd]
      omega
    have hbound := hmax (T ∪ orbit σ a) hU
    rw [hadd] at hbound
    have hpos := cycleLength_pos σ a
    omega
  exact (cannot_cut_orbit hc hσ hst hanot (r := k - T.card) (by omega) hlen (by omega)).elim

private theorem outside_cycle_le_inside (hc : Proper c) (hσ : PreservesColor c σ)
    {T : Finset α} (hst : Stable σ T) (hTk : T.card = k) {a b : α}
    (ha : a ∈ T) (hb : b ∉ T) : cycleLength σ b ≤ cycleLength σ a := by
  by_contra h
  have hlt : cycleLength σ a < cycleLength σ b := Nat.lt_of_not_ge h
  let U := T \ orbit σ a
  have hU : Stable σ U := hst.sdiff (stable_orbit σ a)
  have hbU : b ∉ U := fun hmem => hb (mem_sdiff.mp hmem).1
  have hsum : U.card + cycleLength σ a = k := by
    rw [← card_orbit σ a, card_sdiff_add_card_eq_card (hst a ha), hTk]
  exact cannot_cut_orbit hc hσ hU hbU (cycleLength_pos σ a) hlt hsum

private theorem inside_outside_cycle_eq (hc : Proper c) (hσ : PreservesColor c σ)
    (hα : Fintype.card α = 2 * k)
    {T : Finset α} (hst : Stable σ T) (hTk : T.card = k) {a b : α}
    (ha : a ∈ T) (hb : b ∉ T) : cycleLength σ a = cycleLength σ b := by
  have hTc : Tᶜ.card = k := by rw [card_compl, hα, hTk]; omega
  exact le_antisymm
    (outside_cycle_le_inside hc hσ hst.compl hTc (mem_compl.mpr hb) (by simpa using ha))
    (outside_cycle_le_inside hc hσ hst hTk ha hb)

private theorem Stable.dvd_card {T : Finset α} (hst : Stable σ T) {d : ℕ}
    (hd : ∀ x, cycleLength σ x = d) : d ∣ T.card := by
  suffices ∀ m (S : Finset α), S.card = m → Stable σ S → d ∣ m by
    exact this T.card T rfl hst
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hS
    by_cases hempty : S = ∅
    · simp [hempty] at hcard
      subst m
      exact dvd_zero _
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hempty
      let U := S \ orbit σ a
      have hU : Stable σ U := hS.sdiff (stable_orbit σ a)
      have hsum : U.card + d = m := by
        rw [← hd a, ← card_orbit σ a, card_sdiff_add_card_eq_card (hS a ha), hcard]
      have hpos : 0 < d := hd a ▸ cycleLength_pos σ a
      have hlt : U.card < m := by omega
      rw [← hsum]
      exact Nat.dvd_add (ih U.card hlt U rfl hU) dvd_rfl

/-- Every point cycle of a color-preserving permutation has length equal to
its order, and that common length divides the middle-layer size. -/
theorem uniform_cycles_of_preservesColor (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ) :
    (∀ a : α, cycleLength σ a = orderOf σ) ∧ orderOf σ ∣ k := by
  classical
  obtain ⟨T, hst, hTk⟩ := exists_stable_middle_layer hc hσ hα
  have hTc : Tᶜ.card = k := by rw [card_compl, hα, hTk]; omega
  obtain ⟨a, ha⟩ := card_pos.mp (hTk ▸ hk)
  obtain ⟨b, hb⟩ := card_pos.mp (hTc ▸ hk)
  have hbn := mem_compl.mp hb
  have hab := inside_outside_cycle_eq hc hσ hα hst hTk ha hbn
  let d := cycleLength σ a
  have hd : ∀ x, cycleLength σ x = d := by
    intro x
    by_cases hx : x ∈ T
    · exact (inside_outside_cycle_eq hc hσ hα hst hTk hx hbn).trans hab.symm
    · exact (inside_outside_cycle_eq hc hσ hα hst hTk ha hx).symm
  have hpow : σ ^ d = 1 := by
    ext x
    change (σ ^ d) x = x
    rw [← hd x, cycleLength, ← cycleOf_pow_apply_self, pow_orderOf_eq_one, one_apply]
  have horder : d = orderOf σ := Nat.dvd_antisymm (orderOf_cycleOf_dvd_orderOf σ a)
    (orderOf_dvd_of_pow_eq_one hpow)
  refine ⟨fun x => (hd x).trans horder, ?_⟩
  rw [← horder, ← hTk]
  exact hst.dvd_card hd

/-- A nonidentity symmetry of a proper middle-layer coloring moves every point. -/
theorem fixedPointFree_of_preservesColor (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ) (hσ_ne : σ ≠ 1) (a : α) : σ a ≠ a := by
  intro ha
  have h := (uniform_cycles_of_preservesColor hα hk hc hσ).1 a
  rw [(cycleLength_eq_one_iff σ a).mpr ha] at h
  exact hσ_ne (orderOf_eq_one_iff.mp h.symm)

omit [Fintype α] [DecidableEq α] in
private theorem finsetCongr_pow (σ : Perm α) (m : ℕ) :
    (σ.finsetCongr : Perm (Finset α)) ^ m = (σ ^ m).finsetCongr := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact finsetCongr_refl.symm
  | succ n ih =>
    rw [pow_succ', ih, pow_succ']
    exact finsetCongr_trans _ _

private def layerPerm (σ : Perm α) (k : ℕ) : Perm {A : Finset α // A.card = k} :=
  Equiv.Perm.subtypePerm σ.finsetCongr (by intro A; simp)

private theorem subtypePerm_pow_eq_one {X : Type*} {P : X → Prop} (f : Perm X)
    (hf : ∀ x, P (f x) ↔ P x) {m : ℕ} (hm : f ^ m = 1) : f.subtypePerm hf ^ m = 1 := by
  rw [subtypePerm_pow]
  apply Equiv.ext
  intro A
  apply Subtype.ext
  change (f ^ m) A.val = A.val
  rw [hm, one_apply]

omit [Fintype α] [DecidableEq α] in
private theorem layerPerm_pow_eq_one {σ : Perm α} {m : ℕ} (h : σ ^ m = 1) (k : ℕ) :
    layerPerm σ k ^ m = 1 := by
  unfold layerPerm
  apply subtypePerm_pow_eq_one
  rw [finsetCongr_pow, h]
  exact finsetCongr_refl

omit [Fintype α] [DecidableEq α] in
private theorem layerPerm_apply_pow (σ : Perm α) (m k : ℕ) (A : {A : Finset α // A.card = k}) :
    (layerPerm σ k ^ m) A = layerPerm (σ ^ m) k A := by
  apply Subtype.ext
  simp only [layerPerm, subtypePerm_pow, subtypePerm_apply, finsetCongr_pow]

omit [Fintype α] [DecidableEq α] in
private theorem preservesColor_pow (hσ : PreservesColor c σ) (m : ℕ) :
    PreservesColor c (σ ^ m) := by
  intro A
  change c (layerPerm (σ ^ m) k A) = c A
  rw [← layerPerm_apply_pow]
  have hstep (B : {A : Finset α // A.card = k}) : c (layerPerm σ k B) = c B := hσ B
  induction m with
  | zero => rw [pow_zero, one_apply]
  | succ m ih => rw [pow_succ', mul_apply, hstep, ih]

private theorem extension_has_fixed_set {p : ℕ} [Fact p.Prime]
    {c : {A : Finset α // A.card = k} → Fin (k + 1)} (hσ : PreservesColor c σ)
    {S : Finset α} (hS : Stable σ S) (i : Fin (k + 1)) (hσpow : σ ^ p = 1)
    (hn : ¬ p ∣ (univ.filter fun A : {A : Finset α // A.card = k} => S ⊆ A.1 ∧ c A = i).card) :
    ∃ A : {A : Finset α // A.card = k}, S ⊆ A.1 ∧ c A = i ∧ Stable σ A.1 := by
  classical
  let E := univ.filter fun A : {A : Finset α // A.card = k} => S ⊆ A.1 ∧ c A = i
  let f := layerPerm σ k
  have hf (A : {A : Finset α // A.card = k}) : f A ∈ E ↔ A ∈ E := by
    simp only [E, mem_filter, mem_univ, true_and]
    change (S ⊆ A.1.map σ.toEmbedding ∧ c (f A) = i) ↔ (S ⊆ A.1 ∧ c A = i)
    have hfc : c (f A) = c A := hσ A
    have hsub : S ⊆ A.1.map σ.toEmbedding ↔ S ⊆ A.1 := by
      simpa only [hS.map_eq] using
        (map_subset_map (f := σ.toEmbedding) (s₁ := S) (s₂ := A.1))
    simp only [hfc, hsub]
  let g : Perm E := f.subtypePerm hf
  have hg : g ^ p ^ 1 = 1 := by
    rw [pow_one]
    exact subtypePerm_pow_eq_one f hf (layerPerm_pow_eq_one hσpow k)
  have hcard : ¬ p ∣ Fintype.card E := by simpa only [Fintype.card_coe] using hn
  obtain ⟨A, hA⟩ := exists_fixed_point_of_prime hcard hg
  have hmap : A.1.1.map σ.toEmbedding = A.1.1 := congrArg (fun x : E => x.val.val) hA
  have hmem := (mem_filter.mp A.2).2
  exact ⟨A.1, hmem.1, hmem.2, stable_of_map_eq hmap⟩

/-- A prime order `p` of a point permutation fixing each color must satisfy
`p ∣ k / p + 1`, provided the color classes above each fixed `(k-p)`-set have
the uniform sizes supplied by the rainbow stars. -/
theorem prime_order_congruence_of_extension_count
    {c : {A : Finset α // A.card = k} → Fin (k + 1)}
    (hα : Fintype.card α = 2 * k) (hk : 0 < k) (hc : Proper c) (hσ : PreservesColor c σ)
    {p : ℕ} (hp : p.Prime) (horder : orderOf σ = p)
    (hcounts : ∀ (S : Finset α), S.card = k - p → ∀ i : Fin (k + 1),
      (univ.filter fun A => S ⊆ A.1 ∧ c A = i).card * (k + 1) = (k + p).choose p) :
    p ∣ (k / p + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hcycle (a : α) : cycleLength σ a = p :=
    ((uniform_cycles_of_preservesColor hα hk hc hσ).1 a).trans horder
  have hdvd : p ∣ k := horder ▸ (uniform_cycles_of_preservesColor hα hk hc hσ).2
  have hpk := Nat.le_of_dvd hk hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hdiv : k / p = m := by simp [hm, hp.pos]
  have hsum : k + p = p * (m + 1) := by rw [hm]; ring
  have hchoose : (k + p).choose p ≡ m + 1 [MOD p] := by
    calc
      (k + p).choose p = (p * (m + 1)).choose (p * 1) := by simp [hsum]
      _ ≡ (m + 1).choose 1 [MOD p] := Choose.choose_mul_mul_modEq_choose_nat
      _ = m + 1 := Nat.choose_one_right _
  rw [hdiv]
  by_contra hn
  obtain ⟨T, hT, hTk⟩ := exists_stable_middle_layer hc hσ hα
  obtain ⟨a, ha⟩ := card_pos.mp (hTk ▸ hk)
  let S := T \ orbit σ a
  have hS : Stable σ S := hT.sdiff (stable_orbit σ a)
  have hScard : S.card = k - p := by rw [card_sdiff_of_subset (hT a ha), hTk, card_orbit, hcycle]
  have hσpow : σ ^ p = 1 := horder ▸ pow_orderOf_eq_one σ
  have hfixed (i : Fin (k + 1)) :
      ∃ A : {A : Finset α // A.card = k}, S ⊆ A.1 ∧ c A = i ∧ Stable σ A.1 := by
    apply extension_has_fixed_set hσ hS i hσpow
    intro h
    have hzero : (k + p).choose p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
      (hcounts S hScard i ▸ dvd_mul_of_dvd_left h (k + 1))
    exact hn (Nat.modEq_zero_iff_dvd.mp (hchoose.symm.trans hzero))
  choose A hA_S hA_c hA_st using hfixed
  let W (i : Fin (k + 1)) := (A i).1 \ S
  have hWcard (i : Fin (k + 1)) : (W i).card = p := by
    rw [card_sdiff_of_subset (hA_S i), (A i).2, hScard]
    omega
  have hWstable (i : Fin (k + 1)) : Stable σ (W i) := (hA_st i).sdiff hS
  have hWorbits {i : Fin (k + 1)} {x : α} (hx : x ∈ W i) : orbit σ x = W i := by
    apply eq_of_subset_of_card_le (hWstable i x hx)
    rw [hWcard, card_orbit, hcycle]
  have hpw : (↑(univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint W := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hxi hxj => hij ?_
    have hW : W i = W j := (hWorbits hxi).symm.trans (hWorbits hxj)
    have heq : (A i).1 = (A j).1 := by
      rw [← sdiff_union_of_subset (hA_S i), ← sdiff_union_of_subset (hA_S j)]
      exact congrArg (· ∪ S) hW
    rw [← hA_c i, ← hA_c j, Subtype.ext heq]
  have hunion : (univ.biUnion W).card = (k + 1) * p := by
    rw [card_biUnion hpw]
    simp [hWcard]
  have hsub : univ.biUnion W ⊆ Sᶜ := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (mem_sdiff.mp hi).2
  have hbound : (k + 1) * p ≤ k + p := by
    have h := card_le_card hsub
    rw [hunion, card_compl, hα, hScard] at h
    omega
  have hTwo := hp.two_le
  nlinarith

/-- The same congruence holds for every prime divisor of the symmetry's order. -/
theorem prime_dvd_order_congruence_of_extension_count
    {c : {A : Finset α // A.card = k} → Fin (k + 1)}
    (hα : Fintype.card α = 2 * k) (hk : 0 < k) (hc : Proper c) (hσ : PreservesColor c σ)
    {p : ℕ} (hp : p.Prime) (horder : p ∣ orderOf σ)
    (hcounts : ∀ (S : Finset α), S.card = k - p → ∀ i : Fin (k + 1),
      (univ.filter fun A => S ⊆ A.1 ∧ c A = i).card * (k + 1) = (k + p).choose p) :
    p ∣ (k / p + 1) := by
  exact prime_order_congruence_of_extension_count hα hk hc
    (preservesColor_pow hσ _) hp (orderOf_pow_orderOf_div (orderOf_pos σ).ne' horder) hcounts

/-- If every prime divisor of the layer size has multiplicity at least two,
the only point permutation preserving every color is the identity. -/
theorem eq_one_of_squarefull_and_extension_count
    {c : {A : Finset α // A.card = k} → Fin (k + 1)}
    (hα : Fintype.card α = 2 * k) (hk : 0 < k) (hc : Proper c) (hσ : PreservesColor c σ)
    (hsquare : ∀ p, p.Prime → p ∣ k → p ^ 2 ∣ k)
    (hcounts : ∀ p, p.Prime → p ∣ k → ∀ (S : Finset α), S.card = k - p → ∀ i : Fin (k + 1),
      (univ.filter fun A => S ⊆ A.1 ∧ c A = i).card * (k + 1) = (k + p).choose p) :
    σ = 1 := by
  by_contra hne
  have hneorder : orderOf σ ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, horder⟩ := Nat.exists_prime_and_dvd hneorder
  have hpk := horder.trans (uniform_cycles_of_preservesColor hα hk hc hσ).2
  have hmod := prime_dvd_order_congruence_of_extension_count hα hk hc hσ hp horder
    (hcounts p hp hpk)
  obtain ⟨w, hw⟩ := hsquare p hp hpk
  have hquot : p ∣ k / p := by
    rw [hw, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub hmod hquot
  exact hp.ne_one (Nat.dvd_one.mp hone)

end

end Erdos835Symmetry
