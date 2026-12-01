import OMAReductions.R_oeis_a391118_R1

open OMA.S_oeis_a391118

theorem OMA.disproof : ¬ (OMA.R_oeis_a391118_R1.H2) := by
  rintro ⟨C, hC⟩
  have h5 : 5 ∈ B 3 := ⟨by decide, by decide, 5, by decide, by decide, by decide⟩
  have h8 : 8 ∈ B 3 := ⟨by decide, by decide, 4, by decide, by decide, by decide⟩
  obtain ⟨b, hb, hlt, hgap⟩ := hC 3 (by decide) 5 h5 ⟨8, h8, by decide⟩
  rw [show Nat.log 3 3 = 1 by decide, one_pow] at hgap
  have heq : b = 6 := by omega
  subst b
  obtain ⟨_, _, d, hlo, hhi, hdvd⟩ := hb
  have hd : d = 4 ∨ d = 5 := by omega
  rcases hd with rfl | rfl <;> norm_num at hdvd
