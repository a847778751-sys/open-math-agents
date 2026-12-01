import A084162Counterexample
import A391118Counterexample
import A391118Repair

example : ¬ OMA.R_oeis_a391118_R1.H2 := OMA.disproof

example : OMA.A391118.CorrectedCore ↔ (type_of% @OMA.S_oeis_a391118.main) :=
  OMA.A391118.corrected_iff_original

example : ¬ OMA.R_oeis_a084162_R1.H2 := OMA.A084162.integer_core_false

#print axioms OMA.disproof
#print axioms OMA.A391118.corrected_iff_original
#print axioms OMA.A084162.integer_core_false
