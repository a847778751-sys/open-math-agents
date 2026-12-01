import OMAReductions.R_oeis_a179240_R1
import FormalConjectures.Wikipedia.Dickson

/-!
# Prescribed consecutive prime-gap denominators from Dickson's conjecture

The prime-pattern hypothesis is the three-form case of Dickson's conjecture
for one positive common slope. For a given denominator `d`, choose offsets
`0`, `6`, and `6 * (d + 1)`. A Chinese-remainder progression forces every
other intermediate offset to be divisible by its own fixed small factor.
The three chosen affine forms remain admissible. Hence the hypothesis gives
three consecutive primes whose adjacent gap ratio is `1 / d`.

Question source: https://oeis.org/A179240
-/

namespace FareyPrimeGaps

open Finset

private def ends (u v : ℕ) : Finset ℕ := {0, u, v}

private lemma end_le {u v i : ℕ} (huv : u ≤ v) (hi : i ∈ ends u v) : i ≤ v := by
  simp only [ends, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> omega

private lemma nonzero_residue {q i j : ℕ} (hqi : i < q) (hqj : j < q) (hij : i ≠ j) :
    ¬ q ∣ q - j + i := by
  by_cases h : j ≤ i
  · rw [show q - j + i = q + (i - j) by omega, ← Nat.dvd_add_iff_right (dvd_refl q)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma composite_progression (u v : ℕ) (huv : u ≤ v) (s : Finset ℕ)
    (valid : ∀ j ∈ s, j ≤ v ∧ j ∉ ends u v) :
    ∃ P r C : ℕ, 0 < P ∧
      (∀ q : ℕ, q.Prime → q ∣ P → ∀ i ∈ ends u v, ¬ q ∣ r + i) ∧
      ∀ x, x ≡ r [MOD P] → C < x → ∀ i ∈ s, ¬ (x + i).Prime := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, 0, by decide, ?_, by simp⟩
    exact fun q hq hdiv => False.elim (hq.not_dvd_one hdiv)
  | @insert j s hj ih =>
    obtain ⟨P, r, C, hP, held, hold⟩ := ih (fun i hi => valid i (mem_insert_of_mem hi))
    obtain ⟨hjv, hjNot⟩ := valid j (mem_insert_self j s)
    obtain ⟨q, hqLarge, hq⟩ := Nat.exists_infinite_primes (P + v + 2)
    have hco : P.Coprime q := by
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro h
      have := Nat.le_of_dvd hP h
      omega
    let r' := Nat.chineseRemainder hco r (q - j)
    refine ⟨P * q, r', max C q, Nat.mul_pos hP hq.pos, ?_, ?_⟩
    · intro p hp hdiv i hi hbad
      rcases hp.dvd_mul.mp hdiv with hPdiv | hqdiv
      · have he := (r'.property.1.of_dvd hPdiv).add (Nat.ModEq.refl i)
        apply held p hp hPdiv i hi
        exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hbad))
      · have ep : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hqdiv
        subst p
        have he := r'.property.2.add (Nat.ModEq.refl i)
        have hi' := end_le huv hi
        exact nonzero_residue (q := q) (i := i) (j := j) (by omega) (by omega) (fun e => hjNot (e ▸ hi))
          (Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hbad)))
    · intro x hx hC i hi
      rcases mem_insert.mp hi with rfl | hi
      · have he := ((hx.of_dvd (dvd_mul_left q P)).trans r'.property.2).add (Nat.ModEq.refl i)
        have hEq : q - i + i = q := by omega
        rw [hEq] at he
        have hdvd := Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
        intro hprime
        rcases (Nat.dvd_prime hprime).mp hdvd with heq | heq
        · exact hq.ne_one heq
        · have hsmall := lt_of_le_of_lt (le_max_right C q) hC
          omega
      · exact hold x ((hx.of_dvd (dvd_mul_right P q)).trans r'.property.1)
          ((le_max_left C q).trans_lt hC) i hi

/-- Every prime admits an argument avoiding its divisibility at all three shifts. -/
def Admissible (P r u v : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i ∈ ends u v, ¬ q ∣ r + P * x + i

private lemma progression_admissible {P r u v : ℕ} (hu : 6 ∣ u) (hv : 6 ∣ v)
    (havoids : ∀ q : ℕ, q.Prime → q ∣ P → ∀ i ∈ ends u v, ¬ q ∣ r + i) :
    Admissible P r u v := by
  classical
  intro q hq
  by_cases hP : q ∣ P
  · refine ⟨0, ?_⟩
    simpa using havoids q hq hP
  by_cases hqsmall : q ≤ 3
  · have hq2 := hq.two_le
    have q6 : q ∣ 6 := by interval_cases q <;> decide
    have end_dvd (i : ℕ) (hi : i ∈ ends u v) : q ∣ i := by
      simp only [ends, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact dvd_zero q
      · exact q6.trans hu
      · exact q6.trans hv
    by_cases hr : q ∣ r
    · refine ⟨1, fun i hi h => hP ?_⟩
      have hd := (Nat.dvd_add_iff_left (end_dvd i hi)).mpr h
      simp only [mul_one] at hd
      exact (Nat.dvd_add_iff_right hr).mpr hd
    · refine ⟨0, fun i hi h => hr ?_⟩
      simpa using (Nat.dvd_add_iff_left (end_dvd i hi)).mpr h
  by_contra! missing
  choose pick hmem hdvd using missing
  have cmp (a b : ℕ) (hab : a ≤ b) (hb : b < 4) (he : pick a = pick b) : a = b := by
    have eq : r + P * b + pick b = r + P * a + pick a + P * (b - a) := by
      calc
        _ = r + P * (a + (b - a)) + pick a := by rw [Nat.add_sub_of_le hab, he]
        _ = _ := by ring
    have d := hdvd b
    rw [eq] at d
    have hd := (Nat.dvd_add_iff_right (hdvd a)).mpr d
    have hsmall : b - a < q := by omega
    have := Nat.eq_zero_of_dvd_of_lt ((hq.dvd_mul.mp hd).resolve_left hP) hsmall
    omega
  have size : (range 4).card ≤ (ends u v).card := by
    apply card_le_card_of_injOn pick (fun a _ => hmem a)
    intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rcases le_total a b with hab | hba
    · exact cmp a b hab hb' he
    · exact (cmp b a hba ha' he.symm).symm
  have hends : (ends u v).card ≤ 3 := by
    unfold ends
    calc
      _ ≤ ({u, v} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({v} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = 3 := by simp
  simp at size
  omega

/-- Dickson's conjecture for three distinct affine forms with a common positive slope. -/
def DicksonThree : Prop := ∀ P r u v : ℕ, 0 < P → 0 < u → u < v → Admissible P r u v →
  ∀ C : ℕ, ∃ x, C < x ∧ ∀ i ∈ ends u v, (r + P * x + i).Prime

/-- For each `d ≥ 1`, Dickson's conjecture gives arbitrarily large starting primes
with two successive gaps of sizes `6` and `6d`. -/
theorem consecutive_from_dickson (hdickson : DicksonThree) (d N : ℕ) (hd : 1 ≤ d) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 6).Prime ∧ (p + 6 * (d + 1)).Prime ∧
      ∀ k, 0 < k → k < 6 * (d + 1) → k ≠ 6 → ¬ (p + k).Prime := by
  let v := 6 * (d + 1)
  have hlt : 6 < v := by dsimp [v]; omega
  let bad := (Ioo 0 v).erase 6
  have hb : ∀ j ∈ bad, j ≤ v ∧ j ∉ ends 6 v := by
    intro j hj
    have hn := (mem_erase.mp hj).1
    have h0 := (mem_Ioo.mp (mem_erase.mp hj).2)
    refine ⟨h0.2.le, ?_⟩
    simp only [ends, mem_insert, mem_singleton]
    omega
  obtain ⟨P, r, C, hP, hgood, hbad⟩ := composite_progression 6 v hlt.le bad hb
  have hav := progression_admissible (dvd_refl 6) (by dsimp [v]; exact dvd_mul_right 6 (d + 1)) hgood
  obtain ⟨x, hx, primeEnds⟩ := hdickson P r 6 v hP (by decide) hlt hav (max N C)
  let p := r + P * x
  have x_le : x ≤ p := (Nat.le_mul_of_pos_left _ hP).trans (Nat.le_add_left _ _)
  have pmod : p ≡ r [MOD P] := by
    dsimp [p]
    rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add
  refine ⟨p, (lt_of_le_of_lt (le_max_left N C) hx).trans_le x_le, ?_, ?_, ?_, ?_⟩
  · simpa [p] using primeEnds 0 (by simp [ends])
  · exact primeEnds 6 (by simp [ends])
  · exact primeEnds v (by simp [ends])
  · intro k hk0 hkv hne
    exact hbad p pmod ((lt_of_le_of_lt (le_max_right N C) hx).trans_le x_le) k
      (mem_erase.mpr ⟨hne, mem_Ioo.mpr ⟨hk0, hkv⟩⟩)

/-- The exact gap-denominator hypothesis in the site's A179240 reduction
follows from the three-form version of Dickson's conjecture. -/
theorem gap_ratio_from_dickson (hdickson : DicksonThree) : OMA.R_oeis_a179240_R1.H1 := by
  intro d N hd
  obtain ⟨p, hN, hp, hq, hr, hcomp⟩ := consecutive_from_dickson hdickson d N hd
  let q := p + 6
  let r := p + 6 * (d + 1)
  have hqr : q < r := by dsimp [q, r]; omega
  have qprev : Nat.findGreatest Nat.Prime (q - 1) = p := by
    let g := Nat.findGreatest Nat.Prime (q - 1)
    have hle : p ≤ q - 1 := by dsimp [q]; omega
    have hgp : g.Prime := Nat.findGreatest_spec hle hp
    have hglo : p ≤ g := Nat.le_findGreatest hle hp
    have hghi : g ≤ q - 1 := Nat.findGreatest_le _
    apply le_antisymm _ hglo
    by_contra! hgt
    have hz : p + (g - p) = g := Nat.add_sub_of_le hglo
    have hk0 : 0 < g - p := by omega
    have hksmall : g - p < 6 := by dsimp [q] at hghi; omega
    have bad := hcomp (g - p) hk0 (by omega) (by omega)
    rw [hz] at bad
    exact bad hgp
  have qnext : sInf {t : ℕ | t.Prime ∧ q < t} = r := by
    let s := {t : ℕ | t.Prime ∧ q < t}
    have hrmem : r ∈ s := ⟨hr, hqr⟩
    have hsle : sInf s ≤ r := Nat.sInf_le hrmem
    have hmin : sInf s ∈ s := Nat.sInf_mem ⟨r, hrmem⟩
    apply le_antisymm hsle
    by_contra! hlt
    have hqg : q < sInf s := hmin.2
    have hp_le : p ≤ sInf s := by dsimp [q] at hqg; omega
    have hdiff : p + (sInf s - p) = sInf s := Nat.add_sub_of_le hp_le
    have hgt : 6 < sInf s - p := by dsimp [q] at hqg; omega
    have hsmall : sInf s - p < 6 * (d + 1) := by dsimp [r] at hlt; omega
    have bad := hcomp (sInf s - p) (by omega) hsmall (by omega)
    rw [hdiff] at bad
    exact bad hmin.1
  refine ⟨q, hq, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩
  rw [qprev, qnext]
  have prevGap : (q : ℚ) - (p : ℚ) = 6 := by dsimp [q]; push_cast; ring
  have nextGap : (r : ℚ) - (q : ℚ) = 6 * (d : ℚ) := by dsimp [q, r]; push_cast; ring
  rw [prevGap, nextGap]
  have hrational : (6 : ℚ) / (6 * (d : ℚ)) = (d : ℚ)⁻¹ := by
    rw [← one_div]
    simpa using (mul_div_mul_left (1 : ℚ) (d : ℚ) (by norm_num : (6 : ℚ) ≠ 0))
  rw [hrational, Rat.inv_natCast_den_of_pos (by omega : 0 < d)]

open OMA.S_oeis_a179240

private theorem fareyRow_length_pos (m : ℕ) (hm : 0 < m) :
    0 < (fareyRow m).length := by
  unfold fareyRow
  rw [List.length_map, Finset.length_sort]
  apply Finset.card_pos.mpr
  refine ⟨0, Finset.mem_image.mpr ⟨(0, 1), ?_, by norm_num⟩⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem length_le_flatMap (rows : List ℕ) :
    rows.length ≤ (rows.flatMap (fun m => fareyRow (m + 1))).length := by
  induction rows with
  | nil => simp
  | cons m rows ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hm := fareyRow_length_pos (m + 1) (by omega)
    omega

theorem farey_denominators_positive : OMA.R_oeis_a179240_R1.H2 := by
  intro n
  let rows := List.range (n + 2)
  let ds := rows.flatMap (fun m => fareyRow (m + 1))
  have hlen : n < ds.length := by
    have h := length_le_flatMap rows
    simp only [rows, List.length_range] at h
    exact lt_of_lt_of_le (by omega) h
  change 1 ≤ ds.getD n 0
  rw [List.getD_eq_getElem ds 0 hlen]
  have hmem : ds[n] ∈ ds := List.getElem_mem hlen
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hmem
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
  rw [← hq]
  exact Rat.den_pos q

/-- The original existence conjecture follows from Dickson's three-form case. -/
theorem original_from_dickson (hdickson : DicksonThree) :
    type_of% @OMA.S_oeis_a179240.main :=
  OMA.R_oeis_a179240_R1.main (gap_ratio_from_dickson hdickson) farey_denominators_positive

private theorem dicksonThree_of_dickson (hdickson : type_of% @Dickson.dickson_conjecture) :
    DicksonThree := by
  classical
  open Polynomial in
  intro P r u v hP _ _ hav C
  let linear := fun i : ℕ => Polynomial.C (P : ℤ) * X + Polynomial.C ((r + i : ℕ) : ℤ)
  let forms := (ends u v).image linear
  have hP' : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have eval_linear (i x : ℕ) : (linear i).eval (x : ℤ) = ((r + P * x + i : ℕ) : ℤ) := by
    simp [linear, add_comm, add_left_comm, add_assoc]
  have hconditions : ∀ f ∈ forms, f.degree = 1 ∧ BunyakovskyCondition f := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    have hc : P.Coprime (r + i) := by
      by_contra h
      obtain ⟨p, hp, hd, hi'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      obtain ⟨x, hx⟩ := hav p hp
      have hdiv : p ∣ r + P * x + i := by
        rw [show r + P * x + i = (r + i) + P * x by omega]
        exact dvd_add hi' (dvd_mul_of_dvd_left hd _)
      exact hx i hi hdiv
    have deg : (linear i).degree = 1 := by dsimp [linear]; compute_degree!; exact hP.ne'
    refine ⟨deg, deg.ge, ?_, ?_⟩
    · exact Polynomial.irreducible_C_mul_X_add_C hP' hc.isCoprime.isRelPrime
    · unfold linear
      have hlt : (Polynomial.C ((r + i : ℕ) : ℤ)).degree <
          (Polynomial.C (P : ℤ) * X).degree := by
        rw [degree_C_mul_X hP']
        exact degree_C_le.trans_lt (by decide)
      rw [add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      exact_mod_cast hP
  have hschinzel : SchinzelCondition forms := by
    intro p hp
    obtain ⟨x, hx⟩ := hav p hp
    refine ⟨x, ?_⟩
    intro f hf hdiv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    rw [eval_linear] at hdiv
    exact hx i hi (Int.ofNat_dvd.mp hdiv)
  have hinf := Set.infinite_coe_iff.mp (hdickson forms hconditions hschinzel)
  obtain ⟨x, hx, hxc⟩ := hinf.exists_gt C
  refine ⟨x, hxc, ?_⟩
  intro i hi
  have hprime := hx (linear i) (mem_image_of_mem _ hi)
  simpa only [eval_linear, Int.natAbs_natCast] using hprime

/-- The exact pinned FormalConjectures statement of Dickson's conjecture
implies the exact A179240 statement. -/
theorem original_from_formal_dickson (hdickson : type_of% @Dickson.dickson_conjecture) :
    type_of% @OMA.S_oeis_a179240.main :=
  original_from_dickson (dicksonThree_of_dickson hdickson)

end FareyPrimeGaps
