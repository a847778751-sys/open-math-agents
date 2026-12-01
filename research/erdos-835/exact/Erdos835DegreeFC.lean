import Erdos835Degree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson

/-! Connect the polynomial-degree theorem to the Johnson graph used in the formal statement. -/

namespace Erdos835Degree

open Finset SimpleGraph

/-- The degree of every optimal Johnson coloring is exactly `k` at the prime frontier. -/
theorem minimum_degree_of_johnson_coloring (k : ℕ) [Fact (k + 1).Prime] (hk : 2 ≤ k)
    (color : (johnson (2 * k) k).Coloring (ZMod (k + 1))) :
    (∃ P : MvPolynomial (Fin (2 * k)) (ZMod (k + 1)), P.totalDegree = k ∧
      ∀ S : {S : Finset (Fin (2 * k)) // S.card = k}, evalIndicator P S.val = color S) ∧
    ∀ P : MvPolynomial (Fin (2 * k)) (ZMod (k + 1)),
      (∀ S : {S : Finset (Fin (2 * k)) // S.card = k}, evalIndicator P S.val = color S) →
      k ≤ P.totalDegree := by
  let f (S : Finset (Fin (2 * k))) : ZMod (k + 1) := if hS : S.card = k then color ⟨S, hS⟩ else 0
  have stars (S : Finset (Fin (2 * k))) (hS : S.card + 1 = k) :
      Set.InjOn (fun a => f (insert a S)) (↑Sᶜ : Set (Fin (2 * k))) := by
    intro a ha b hb hab
    by_contra! hne
    have ha' : a ∉ S := mem_compl.mp ha
    have hb' : b ∉ S := mem_compl.mp hb
    have hA : (insert a S).card = k := by rw [card_insert_of_notMem ha', hS]
    have hB : (insert b S).card = k := by rw [card_insert_of_notMem hb', hS]
    have adj : (johnson (2 * k) k).Adj ⟨insert a S, hA⟩ ⟨insert b S, hB⟩ := by
      change ((insert a S) ∩ (insert b S)).card + 1 = k
      have hnot : a ∉ insert b S := by simp [hne, ha']
      rw [insert_inter_of_notMem hnot, inter_eq_left.mpr (subset_insert _ _), hS]
    exact color.valid adj (by simpa only [f, dif_pos hA, dif_pos hB] using hab)
  obtain ⟨⟨P, hDeg, hEval⟩, hMin⟩ := minimum_degree_of_star_injective k hk (by simp) f stars
  refine ⟨⟨P, hDeg, fun S => ?_⟩, fun Q hQ => hMin Q (fun S hS => ?_)⟩
  · simpa only [f, dif_pos S.property] using hEval S.val S.property
  · simpa only [f, dif_pos hS] using hQ ⟨S, hS⟩

end Erdos835Degree
