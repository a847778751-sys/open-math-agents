import Erdos835ColorCount

/-! Prime-order constraints for color-preserving symmetries of Erdős problem 835. -/

namespace Erdos835Symmetry

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {k : ℕ} {c : {A : Finset α // A.card = k} → Fin (k + 1)} {σ : Equiv.Perm α}

/-- A prime divisor of the order of a color-preserving point permutation occurs
exactly once in `k`, and its complementary factor equals `-1` modulo the prime. -/
theorem prime_dvd_order_constraints (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ) {p : ℕ} (hp : p.Prime)
    (horder : p ∣ orderOf σ) : p ∣ k ∧ p ∣ (k / p + 1) ∧ ¬ p ^ 2 ∣ k := by
  have hpk := horder.trans (uniform_cycles_of_preservesColor hα hk hc hσ).2
  have hcongr := prime_dvd_order_congruence_of_extension_count hα hk hc hσ hp horder
    (fun S hS i => color_extensions_card_mul hα hp.pos (Nat.le_of_dvd hk hpk) hc S hS i)
  refine ⟨hpk, hcongr, ?_⟩
  rintro ⟨w, hw⟩
  have hquot : p ∣ k / p := by
    rw [hw, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  have hOne : p ∣ 1 := by simpa using Nat.dvd_sub hcongr hquot
  exact hp.ne_one (Nat.dvd_one.mp hOne)

/-- The order of a color-preserving point permutation is squarefree. -/
theorem squarefree_order (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ) : Squarefree (orderOf σ) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  have horder : p ∣ orderOf σ := (dvd_mul_right p p).trans h
  have hpk := (uniform_cycles_of_preservesColor hα hk hc hσ).2
  exact (prime_dvd_order_constraints hα hk hc hσ hp horder).2.2 (by
    simpa only [pow_two] using h.trans hpk)

/-- A middle layer divisible by four has no even-order symmetry preserving all colors. -/
theorem odd_order_of_four_dvd (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ) (hfour : 4 ∣ k) : Odd (orderOf σ) := by
  rcases Nat.even_or_odd (orderOf σ) with he | ho
  · exact False.elim ((prime_dvd_order_constraints hα hk hc hσ Nat.prime_two
      (even_iff_two_dvd.mp he)).2.2 (by simpa using hfour))
  · exact ho

/-- A squarefull middle-layer size forces the color-preserving symmetry group to be trivial. -/
theorem eq_one_of_squarefull (hα : Fintype.card α = 2 * k) (hk : 0 < k)
    (hc : Proper c) (hσ : PreservesColor c σ)
    (hsquare : ∀ p, p.Prime → p ∣ k → p ^ 2 ∣ k) : σ = 1 := by
  apply eq_one_of_squarefull_and_extension_count hα hk hc hσ hsquare
  intro p hp hpk S hS i
  exact color_extensions_card_mul hα hp.pos (Nat.le_of_dvd hk hpk) hc S hS i

/-- All color-preserving point symmetries are trivial when the layer size is a power of two
at least four. -/
theorem eq_one_of_pow_two {m : ℕ} (hm : 2 ≤ m) (hα : Fintype.card α = 2 * 2 ^ m)
    {c : {A : Finset α // A.card = 2 ^ m} → Fin (2 ^ m + 1)}
    (hc : Proper c) (hσ : PreservesColor c σ) : σ = 1 := by
  apply eq_one_of_squarefull hα (by positivity) hc hσ
  intro p hp hpk
  have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow hpk
  have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
  subst p
  exact pow_dvd_pow 2 hm

/-- In the first unresolved prime parameter, `k = 16`, a proper seventeen-coloring
would have no nonidentity point permutation preserving each color. -/
theorem eq_one_at_sixteen {c : {A : Finset (Fin 32) // A.card = 16} → Fin 17}
    {σ : Equiv.Perm (Fin 32)} (hc : Proper c) (hσ : PreservesColor c σ) : σ = 1 :=
  eq_one_of_pow_two (m := 4) (by decide) (by decide) hc hσ

end Erdos835Symmetry
