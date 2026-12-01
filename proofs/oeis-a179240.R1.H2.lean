import OMAReductions.R_oeis_a179240_R1

/-!
Every Farey row of positive order contains the fraction zero, so flattening
the first `n + 2` rows gives enough entries to read index `n`. Each actual
entry is a rational denominator, which is positive.
-/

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

theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := by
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
