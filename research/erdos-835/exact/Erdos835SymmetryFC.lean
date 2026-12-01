import Erdos835PropertyBridge
import Erdos835SymmetryResults

/-! Apply the cycle obstruction to a coloring of the exact Erdős 835 statement. -/

namespace Erdos835

/-- A candidate solution has only uniform-cycle symmetries which fix each color. -/
theorem property_has_color_with_uniform_cycles (k : ℕ) (hk : 0 < k) (h : Property k) :
    ∃ c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1),
      Erdos835Symmetry.Proper c ∧
      ∀ σ : Equiv.Perm (Fin (2 * k)), Erdos835Symmetry.PreservesColor c σ →
        (∀ a, Erdos835Symmetry.cycleLength σ a = orderOf σ) ∧ orderOf σ ∣ k := by
  obtain ⟨c, hc⟩ := property_color_separates k h
  have hProper : Erdos835Symmetry.Proper c :=
    fun u v hne hcard => hc u v (fun he => hne (congrArg Subtype.val he)) hcard
  exact ⟨c, hProper, fun σ hσ =>
    Erdos835Symmetry.uniform_cycles_of_preservesColor (by simp) hk hProper hσ⟩

/-- A candidate solution satisfies the prime-order congruence for every
point permutation preserving each color. -/
theorem property_has_color_with_prime_order_constraints (k : ℕ) (hk : 0 < k) (h : Property k) :
    ∃ c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1),
      Erdos835Symmetry.Proper c ∧
      ∀ σ : Equiv.Perm (Fin (2 * k)), Erdos835Symmetry.PreservesColor c σ →
        ∀ p : ℕ, p.Prime → p ∣ orderOf σ → p ∣ k ∧ p ∣ (k / p + 1) ∧ ¬ p ^ 2 ∣ k := by
  obtain ⟨c, hc, _⟩ := property_has_color_with_uniform_cycles k hk h
  exact ⟨c, hc, fun _ hσ _ hp horder =>
    Erdos835Symmetry.prime_dvd_order_constraints (by simp) hk hc hσ hp horder⟩

/-- Any candidate solution at `k = 16` has a coloring with trivial
color-preserving point symmetry group. -/
theorem property_at_sixteen_has_trivial_color_preserving_symmetries (h : Property 16) :
    ∃ c : {s : Finset (Fin 32) // s.card = 16} → Fin 17, Erdos835Symmetry.Proper c ∧
      ∀ σ : Equiv.Perm (Fin 32), Erdos835Symmetry.PreservesColor c σ → σ = 1 := by
  obtain ⟨c, hc, _⟩ := property_has_color_with_uniform_cycles 16 (by decide) h
  exact ⟨c, hc, fun _ hσ => Erdos835Symmetry.eq_one_at_sixteen hc hσ⟩

end Erdos835
