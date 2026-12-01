import OMAStatements.S_mo_103491

/-!
# Complex density of Tutte zeros

The equal-path and parallel-bundle cycle families reduce to explicit complex
power equations. Coning and thickening the added edges produce arbitrarily
small nonzero second parameters. A final parallel replacement moves these
zeros near any parameter of norm less than one.

Original question: https://mathoverflow.net/questions/103491
Generalized theta graph formulas: https://arxiv.org/abs/cond-mat/0012369
Random-cluster coordinates: https://arxiv.org/abs/1608.08747
-/

namespace OMA.MO103491

open Finset Polynomial

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def subgraph (edge : E → V × V) (A : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ i ∈ A, edge i = (a, b)

def componentCount (edge : E → V × V) (A : Finset E) : ℕ :=
  Nat.card (subgraph edge A).ConnectedComponent

/-- The multivariate random-cluster polynomial, with one variable for the
number of available colors and a fixed complex weight for each indexed edge. -/
def fkPoly (edge : E → V × V) (w : E → ℂ) : ℂ[X] :=
  ∑ A : Finset E, monomial (componentCount edge A) (∏ i ∈ A, w i)

def weightedColorFactor {q : ℕ} (c : V → Fin q) (v w : V) (z : ℂ) : ℂ :=
  1 + if c v = c w then z else 0

def colorPartition (edge : E → V × V) (w : E → ℂ) (q : ℕ) : ℂ :=
  ∑ c : V → Fin q, ∏ i : E, weightedColorFactor c (edge i).1 (edge i).2 (w i)

private def compatible {q : ℕ} (edge : E → V × V) (A : Finset E)
    (c : V → Fin q) : Prop :=
  ∀ i ∈ A, c (edge i).1 = c (edge i).2

private instance {q : ℕ} (edge : E → V × V) (A : Finset E) (c : V → Fin q) :
    Decidable (compatible edge A c) := by
  unfold compatible
  infer_instance

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem same_color_of_adj {C : Type*} {edge : E → V × V} {A : Finset E}
    {c : V → C} (h : ∀ i ∈ A, c (edge i).1 = c (edge i).2) {a b : V}
    (hab : (subgraph edge A).Adj a b) : c a = c b := by
  rcases hab.2 with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
  · simpa only [he] using h i hi
  · simpa only [he] using (h i hi).symm

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem same_color_of_reachable {C : Type*} {edge : E → V × V} {A : Finset E}
    {c : V → C} (h : ∀ i ∈ A, c (edge i).1 = c (edge i).2) {a b : V}
    (hab : (subgraph edge A).Reachable a b) : c a = c b := by
  obtain ⟨walk⟩ := hab
  induction walk with
  | nil => rfl
  | cons e _ ih => exact (same_color_of_adj h e).trans ih

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem edge_component_eq (edge : E → V × V) (A : Finset E)
    {i : E} (hi : i ∈ A) :
    (subgraph edge A).connectedComponentMk (edge i).1 =
      (subgraph edge A).connectedComponentMk (edge i).2 := by
  by_cases h : (edge i).1 = (edge i).2
  · rw [h]
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl ⟨i, hi, (Prod.eta _).symm⟩⟩

private def compatibleEquiv (edge : E → V × V) (A : Finset E) (q : ℕ) :
    {c : V → Fin q // compatible edge A c} ≃
      ((subgraph edge A).ConnectedComponent → Fin q) where
  toFun c := SimpleGraph.ConnectedComponent.lift c.1
    (fun _ _ w _ => same_color_of_reachable c.2 ⟨w⟩)
  invFun g := ⟨fun v => g ((subgraph edge A).connectedComponentMk v),
    fun _ hi => congrArg g (edge_component_eq edge A hi)⟩
  left_inv c := by
    apply Subtype.ext
    funext _
    rfl
  right_inv g := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind
    rfl

private theorem compatible_count (edge : E → V × V) (A : Finset E) (q : ℕ) :
    ((Finset.univ : Finset (V → Fin q)).filter (compatible edge A)).card =
      q ^ componentCount edge A := by
  classical
  let _ : Fintype (subgraph edge A).ConnectedComponent := Fintype.ofFinite _
  rw [← Fintype.card_subtype, Fintype.card_congr (compatibleEquiv edge A q)]
  simp [componentCount, Nat.card_eq_fintype_card]

omit [Fintype V] [DecidableEq V] in
private theorem product_with_compatibility {q : ℕ} (edge : E → V × V) (w : E → ℂ)
    (A : Finset E) (c : V → Fin q) :
    (∏ i ∈ A, if c (edge i).1 = c (edge i).2 then w i else 0) =
      if compatible edge A c then (∏ i ∈ A, w i) else 0 := by
  classical
  by_cases h : compatible edge A c
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun i hi => if_pos (h i hi)
  · rw [if_neg h]
    unfold compatible at h
    push Not at h
    obtain ⟨i, hi, hc⟩ := h
    exact Finset.prod_eq_zero hi (if_neg hc)

/-- Expand the edge product and identify the colorings constant on each selected
edge with maps from the connected components to the available colors. -/
theorem fkPoly_eval_nat (edge : E → V × V) (w : E → ℂ) (q : ℕ) :
    (fkPoly edge w).eval (q : ℂ) = colorPartition edge w q := by
  classical
  simp only [fkPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, colorPartition,
    weightedColorFactor]
  conv_rhs =>
    enter [2, c]
    simp only [add_comm (1 : ℂ), Fintype.prod_add, prod_const_one, mul_one,
      product_with_compatibility]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_filter, Finset.sum_const, compatible_count]
  simp [nsmul_eq_mul, mul_comm]

theorem polynomial_eq_of_eval_nat (P Q : ℂ[X])
    (h : ∀ q : ℕ, P.eval (q : ℂ) = Q.eval (q : ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
  rintro _ ⟨q, rfl⟩
  exact h q

private def vertexDeltas (edge : E → V × V) (A : Finset E) :
    (V → ℂ) →ₗ[ℂ] ({i : E // i ∈ A} → ℂ) where
  toFun h := fun i => h (edge i).1 - h (edge i).2
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub]

private def componentLinearEquiv (edge : E → V × V) (A : Finset E) :
    ((subgraph edge A).ConnectedComponent → ℂ) ≃ₗ[ℂ] (vertexDeltas edge A).ker where
  toFun h := ⟨h ∘ (subgraph edge A).connectedComponentMk, by
    rw [LinearMap.mem_ker]
    funext i
    simp [vertexDeltas, edge_component_eq edge A i.2]⟩
  invFun h := SimpleGraph.ConnectedComponent.lift h.1 (fun _ _ w _ => by
    apply same_color_of_reachable _ (Nonempty.intro w)
    intro i hi
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h.2) ⟨i, hi⟩))
  left_inv h := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind
    rfl
  right_inv h := by
    apply Subtype.ext
    funext v
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq V] [DecidableEq E] in
theorem component_count_bounds (edge : E → V × V) (A : Finset E) :
    componentCount edge A ≤ Fintype.card V ∧
      Fintype.card V ≤ componentCount edge A + A.card := by
  classical
  let _ : Fintype (subgraph edge A).ConnectedComponent := Fintype.ofFinite _
  have nullity : Module.finrank ℂ (vertexDeltas edge A).ker = componentCount edge A := by
    rw [← (componentLinearEquiv edge A).finrank_eq, Module.finrank_fintype_fun_eq_card,
      componentCount, Nat.card_eq_fintype_card]
  have rank_nullity := (vertexDeltas edge A).finrank_range_add_finrank_ker
  rw [nullity, Module.finrank_fintype_fun_eq_card] at rank_nullity
  have bound := Submodule.finrank_le (vertexDeltas edge A).range
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at bound
  omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem component_count_mono {edge : E → V × V} {A B : Finset E} (h : A ⊆ B) :
    componentCount edge B ≤ componentCount edge A := by
  classical
  apply SimpleGraph.ConnectedComponent.card_le_card_of_le
  intro a b hab
  rcases hab with ⟨hne, ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩
  · exact ⟨hne, Or.inl ⟨i, h hi, he⟩⟩
  · exact ⟨hne, Or.inr ⟨i, h hi, he⟩⟩

theorem fk_eval_eq_tutte {n m : ℕ} (edge : Fin m → Fin n × Fin n) (x y : ℂ) :
    (fkPoly edge (fun _ => y - 1)).eval ((x - 1) * (y - 1)) =
      (x - 1) ^ componentCount edge Finset.univ * (y - 1) ^ n *
        OMA.S_mo_103491.tutte edge x y := by
  classical
  simp only [fkPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.prod_const,
    OMA.S_mo_103491.tutte, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  have kA := component_count_bounds edge A
  have kE := component_count_bounds edge Finset.univ
  simp only [Fintype.card_fin] at kA kE
  have hmono := component_count_mono (edge := edge) (Finset.subset_univ A)
  have e₀ : componentCount edge A = componentCount edge Finset.univ +
      (OMA.S_mo_103491.rk edge Finset.univ - OMA.S_mo_103491.rk edge A) := by
    change _ = _ + ((n - componentCount edge Finset.univ) - (n - componentCount edge A))
    omega
  have e₁ : A.card + componentCount edge A =
      n + (A.card - OMA.S_mo_103491.rk edge A) := by
    change _ = n + (A.card - (n - componentCount edge A))
    omega
  rw [mul_pow]
  calc
    _ = (x - 1) ^ componentCount edge A * (y - 1) ^ (A.card + componentCount edge A) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [e₁, pow_add]
      nth_rw 1 [e₀, pow_add]
      ring

def IsLoopless (edge : E → V × V) : Prop := ∀ i, (edge i).1 ≠ (edge i).2

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem component_count_lt_of_nonempty (edge : E → V × V) (h : IsLoopless edge)
    {A : Finset E} (ha : A.Nonempty) :
    componentCount edge A < Fintype.card V := by
  classical
  let G := subgraph edge A
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [componentCount, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective G.connectedComponentMk
  · intro C
    induction C using SimpleGraph.ConnectedComponent.ind
    exact ⟨_, rfl⟩
  · intro hi
    obtain ⟨i, hiA⟩ := ha
    exact h i (hi (edge_component_eq edge A hiA))

theorem fkPoly_monic_degree (edge : E → V × V) (w : E → ℂ) (hl : IsLoopless edge) :
    (fkPoly edge w).Monic ∧ (fkPoly edge w).natDegree = Fintype.card V := by
  classical
  have top_coeff : (fkPoly edge w).coeff (Fintype.card V) = 1 := by
    simp only [fkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (∅ : Finset E)]
    · have h := component_count_bounds edge (∅ : Finset E)
      simp only [Finset.card_empty, add_zero] at h
      simp [le_antisymm h.1 h.2]
    · intro A _ ha
      have hc := component_count_lt_of_nonempty edge hl (Finset.nonempty_iff_ne_empty.mpr ha)
      simp [hc.ne]
    · simp
  have upper : (fkPoly edge w).natDegree ≤ Fintype.card V := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [fkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro A _
    have lt := lt_of_le_of_lt (component_count_bounds edge A).1 hn
    simp [lt.ne]
  have lower := Polynomial.le_natDegree_of_ne_zero (p := fkPoly edge w)
    (n := Fintype.card V) (by rw [top_coeff]; exact one_ne_zero)
  have h := le_antisymm upper lower
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, h, top_coeff], h⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fk_eval_tendsto_weights {ι : Type*} {l : Filter ι}
    (edge : E → V × V) (q : ℂ) (w : ι → E → ℂ) (w₀ : E → ℂ)
    (h : ∀ i, Filter.Tendsto (fun t => w t i) l (nhds (w₀ i))) :
    Filter.Tendsto (fun t => (fkPoly edge (w t)).eval q) l
      (nhds ((fkPoly edge w₀).eval q)) := by
  classical
  simp only [fkPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply tendsto_finsetSum
  intro A _
  exact (tendsto_finsetProd _ (fun i _ => h i)).mul tendsto_const_nhds

theorem fk_relabel {V' E' : Type*} [Fintype V'] [DecidableEq V']
    [Fintype E'] [DecidableEq E'] (v : V ≃ V') (e : E ≃ E')
    (edge : E → V × V) (w : E → ℂ) :
    fkPoly (fun j => Prod.map v v (edge (e.symm j))) (fun j => w (e.symm j)) =
      fkPoly edge w := by
  apply polynomial_eq_of_eval_nat
  intro q
  simp only [fkPoly_eval_nat, colorPartition]
  let f : (V' → Fin q) ≃ (V → Fin q) := Equiv.arrowCongr v.symm (Equiv.refl (Fin q))
  apply Fintype.sum_equiv f
  intro g
  apply Fintype.prod_equiv e.symm
  intro i
  rfl

theorem exists_tutte_zero_of_fk_eval_zero (edge : E → V × V) (x y : ℂ)
    (hx : x ≠ 1) (hy : y ≠ 1)
    (h : (fkPoly edge (fun _ => y - 1)).eval ((x - 1) * (y - 1)) = 0) :
    ∃ (n m : ℕ) (e : Fin m → Fin n × Fin n), OMA.S_mo_103491.tutte e x y = 0 := by
  classical
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let reindexed (i : Fin (Fintype.card E)) := Prod.map v v (edge (e.symm i))
  have hz : (fkPoly reindexed (fun _ => y - 1)).eval ((x - 1) * (y - 1)) = 0 := by
    rw [fk_relabel v e edge (fun _ => y - 1)]
    exact h
  rw [fk_eval_eq_tutte] at hz
  have hn : (x - 1) ^ componentCount reindexed Finset.univ *
      (y - 1) ^ Fintype.card V ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hx)) (pow_ne_zero _ (sub_ne_zero.mpr hy))
  exact ⟨_, _, reindexed, (mul_eq_zero.mp hz).resolve_left hn⟩

end

end OMA.MO103491

namespace OMA.MO103491

open Finset Polynomial

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Keep the original indexed edges and add an edge from the new apex to each old vertex. -/
def coneEdge (edge : E → V × V) : E ⊕ V → Option V × Option V
  | .inl i => (some (edge i).1, some (edge i).2)
  | .inr v => (none, some v)

/-- New edges have weight −1 and impose different colors at their endpoints. -/
def coneWeight (w : E → ℂ) : E ⊕ V → ℂ
  | .inl i => w i
  | .inr _ => -1

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem cone_isLoopless {edge : E → V × V} (h : IsLoopless edge) :
    IsLoopless (coneEdge edge) := by
  intro i
  cases i with
  | inl e => simpa [coneEdge] using h e
  | inr v => simp [coneEdge]

private def apexColorEquiv (V C : Type*) : (Option V → C) ≃ (C × (V → C)) where
  toFun c := (c none, fun v => c (some v))
  invFun z := Option.rec z.1 z.2
  left_inv c := by funext v; cases v <;> rfl
  right_inv _ := rfl

private def allowedColoringEquiv {n : ℕ} (a : Fin (n + 1)) :
    (V → Fin n) ≃ {f : V → Fin (n + 1) // ∀ v, f v ≠ a} where
  toFun f := ⟨fun v => (finSuccAboveEquiv a (f v)).val,
    fun v => (finSuccAboveEquiv a (f v)).property⟩
  invFun f := fun v => (finSuccAboveEquiv a).symm ⟨f.1 v, f.2 v⟩
  left_inv f := by
    funext v
    exact (finSuccAboveEquiv a).symm_apply_apply (f v)
  right_inv f := by
    apply Subtype.ext
    funext v
    exact congrArg Subtype.val ((finSuccAboveEquiv a).apply_symm_apply ⟨f.1 v, f.2 v⟩)

private def edgeColorProduct {q : ℕ} (edge : E → V × V) (w : E → ℂ) (f : V → Fin q) : ℂ :=
  ∏ i : E, weightedColorFactor f (edge i).1 (edge i).2 (w i)

omit [DecidableEq V] in
private theorem apex_edge_product {q : ℕ} (a : Fin q) (f : V → Fin q) :
    (∏ v : V, (1 + (if a = f v then (-1 : ℂ) else 0))) =
      if ∀ v, f v ≠ a then 1 else 0 := by
  classical
  by_cases h : ∀ v, f v ≠ a
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro v _
    rw [if_neg (Ne.symm (h v)), add_zero]
  · rw [if_neg h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (mem_univ v) (by rw [if_pos hv.symm, add_neg_cancel])

omit [DecidableEq V] [DecidableEq E] in
private theorem cone_color_product {q : ℕ} (edge : E → V × V) (w : E → ℂ)
    (c : Option V → Fin q) :
    edgeColorProduct (coneEdge edge) (coneWeight w) c =
      edgeColorProduct edge w (fun v => c (some v)) *
        (if ∀ v, c (some v) ≠ c none then 1 else 0) := by
  classical
  rw [edgeColorProduct, Fintype.prod_sum_type]
  change edgeColorProduct edge w (fun v => c (some v)) *
    (∏ v : V, (1 + (if c none = c (some v) then (-1 : ℂ) else 0))) = _
  rw [apex_edge_product (c none) (fun v => c (some v))]

omit [DecidableEq E] in
private theorem sum_allowed_colorings {n : ℕ} (edge : E → V × V) (w : E → ℂ)
    (a : Fin (n + 1)) :
    (∑ f : V → Fin (n + 1),
      edgeColorProduct edge w f * (if ∀ v, f v ≠ a then 1 else 0)) =
      colorPartition edge w n := by
  classical
  calc
    _ = ∑ f ∈ (univ : Finset (V → Fin (n + 1))).filter (fun f => ∀ v, f v ≠ a),
        edgeColorProduct edge w f := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases h : ∀ v, f v ≠ a <;> simp [h]
    _ = ∑ f : {f : V → Fin (n + 1) // ∀ v, f v ≠ a}, edgeColorProduct edge w f.val := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset (V → Fin (n + 1))))
          (edgeColorProduct edge w) (p := fun f : V → Fin (n + 1) => ∀ v, f v ≠ a)).symm
    _ = _ := by
      unfold colorPartition
      apply Eq.symm
      refine Fintype.sum_equiv (allowedColoringEquiv a) _ _ (fun f => ?_)
      unfold edgeColorProduct
      apply Finset.prod_congr rfl
      intro i _
      have hiff :
          ((allowedColoringEquiv a f).val (edge i).1 =
            (allowedColoringEquiv a f).val (edge i).2) ↔
            (f (edge i).1 = f (edge i).2) := by
        change (finSuccAboveEquiv a (f (edge i).1)).val =
          (finSuccAboveEquiv a (f (edge i).2)).val ↔ _
        exact ⟨fun he => (finSuccAboveEquiv a).injective (Subtype.ext he),
          fun he => congrArg (fun t => (finSuccAboveEquiv a t).val) he⟩
      simp only [weightedColorFactor, hiff]

omit [DecidableEq E] in
private theorem cone_color_partition_succ (edge : E → V × V) (w : E → ℂ) (n : ℕ) :
    colorPartition (coneEdge edge) (coneWeight w) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * colorPartition edge w n := by
  classical
  calc
    _ = ∑ z : Fin (n + 1) × (V → Fin (n + 1)),
        edgeColorProduct edge w z.2 * (if ∀ v, z.2 v ≠ z.1 then 1 else 0) := by
      unfold colorPartition
      refine Fintype.sum_equiv (apexColorEquiv V (Fin (n + 1))) _ _ (fun c => ?_)
      exact cone_color_product edge w c
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_allowed_colorings]
      simp [nsmul_eq_mul]

/-- The apex can be assigned any of q colors. It removes its chosen color
from the palette of the original graph, giving the shift by one. -/
theorem fkPoly_cone (edge : E → V × V) (w : E → ℂ) :
    fkPoly (coneEdge edge) (coneWeight w) =
      Polynomial.X * (fkPoly edge w).comp (Polynomial.X - 1) := by
  apply polynomial_eq_of_eval_nat
  intro q
  rw [fkPoly_eval_nat, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  cases q with
  | zero =>
    let _ : IsEmpty (Option V → Fin 0) := ⟨fun c => Fin.elim0 (c none)⟩
    simp [colorPartition]
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) by push_cast; ring, fkPoly_eval_nat]
    exact cone_color_partition_succ edge w n

end

end OMA.MO103491

namespace OMA.MO103491

open Finset

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Replace each indexed edge with the specified number of parallel copies. -/
def parallelEdge (edge : E → V × V) (copies : E → ℕ) : (Σ i, Fin (copies i)) → V × V :=
  fun i => edge i.1

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem parallel_isLoopless {edge : E → V × V} (h : IsLoopless edge) (copies : E → ℕ) :
    IsLoopless (parallelEdge edge copies) :=
  fun i => h i.1

/-- Parallel edges all of weight y − 1 have effective edge weight y raised to
their combined multiplicity, minus one. -/
theorem fkPoly_parallel_thickening (edge : E → V × V) (copies : E → ℕ) (y : ℂ) :
    fkPoly (parallelEdge edge copies) (fun _ => y - 1) =
      fkPoly edge (fun i => y ^ copies i - 1) := by
  classical
  apply polynomial_eq_of_eval_nat
  intro q
  rw [fkPoly_eval_nat, fkPoly_eval_nat]
  unfold colorPartition
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ _ : Fin (copies i), weightedColorFactor c (edge i).1 (edge i).2 (y - 1)) =
    weightedColorFactor c (edge i).1 (edge i).2 (y ^ copies i - 1)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : c (edge i).1 = c (edge i).2
  · simp only [weightedColorFactor, if_pos h]
    rw [show 1 + (y - 1) = y by ring]
    ring
  · simp [weightedColorFactor, h]

end

end OMA.MO103491

/-!
# Root persistence for monic complex polynomials

A monic polynomial is a product of its linear root factors. If its value at
`q` is smaller in norm than the product lower bound imposed by distance
`ε` from every root, some root lies within `ε` of `q`.
-/

namespace OMA.MO103491

open Polynomial Filter
open scoped Topology

private lemma lower_norm_product (q : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (s : Multiset ℂ) (h : ∀ z ∈ s, ε ≤ ‖q - z‖) :
    ε ^ s.card ≤ ‖(s.map (fun z => q - z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h _ (Multiset.mem_cons_self _ _))
      (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))) (pow_nonneg hε _) (norm_nonneg _)

/-- A small enough evaluation of a monic polynomial guarantees a nearby root. -/
theorem exists_root_near_of_norm_eval_lt {p : ℂ[X]} (hp : p.Monic) (q : ℂ) {ε : ℝ} (hε : 0 < ε)
    (hEval : ‖p.eval q‖ < ε ^ p.natDegree) : ∃ z : ℂ, p.IsRoot z ∧ ‖z - q‖ < ε := by
  by_contra! hn
  have hs : p.Splits := IsAlgClosed.splits p
  have hl := lower_norm_product q hε.le p.roots (fun z hz => by
    rw [norm_sub_rev]
    exact hn z ((mem_roots hp.ne_zero).mp hz))
  rw [← hs.natDegree_eq_card_roots, ← hs.eval_eq_prod_roots_of_monic hp q] at hl
  exact (not_lt_of_ge hl) hEval

/-- A vanishing evaluation along a family of monic polynomials of fixed degree
forces nearby roots for all sufficiently late members of the family. -/
theorem eventually_roots_near_of_tendsto_eval {ι : Type*} {L : Filter ι}
    {p : ι → ℂ[X]} (hp : ∀ j, (p j).Monic) {n : ℕ} (hd : ∀ j, (p j).natDegree = n)
    (q : ℂ) (h : Tendsto (fun j => (p j).eval q) L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in L, ∃ z : ℂ, (p j).IsRoot z ∧ ‖z - q‖ < ε := by
  have eventual := (Metric.tendsto_nhds.mp h) (ε ^ n) (pow_pos hε _)
  filter_upwards [eventual] with j hj
  apply exists_root_near_of_norm_eval_lt (hp j) q hε
  simpa only [dist_eq_norm, sub_zero, hd j] using hj

end OMA.MO103491

/-!
# Endpoint color sums along paths

The one-edge transfer matrix is the sum of the all-ones matrix and `v`
times the identity. The two terms in the formula come from their two
eigenspaces. The proof uses finite sums and binomial algebra directly.
-/

namespace OMA.MO103491

open Finset
open scoped BigOperators

/-- The endpoint color partition function of a path with fixed endpoint colors. -/
def pathCharge (q : ℕ) (v : ℂ) : ℕ → Fin q → Fin q → ℂ
  | 0 => fun a b => if a = b then 1 else 0
  | n + 1 => fun a b => ∑ c : Fin q, (1 + if a = c then v else 0) * pathCharge q v n c b

/-- Closed form for a path with two prescribed colors. -/
theorem pathCharge_closed (q : ℕ) (v : ℂ) (s : ℕ) (a b : Fin q) :
    (q : ℂ) * pathCharge q v s a b =
      ((q : ℂ) + v) ^ s - v ^ s + if a = b then (q : ℂ) * v ^ s else 0 := by
  induction s generalizing a b with
  | zero => by_cases h : a = b <;> simp [pathCharge, h]
  | succ s ih =>
    let D := ((q : ℂ) + v) ^ s - v ^ s
    calc
      _ = ∑ c : Fin q, (1 + if a = c then v else 0) * ((q : ℂ) * pathCharge q v s c b) := by
        rw [pathCharge, mul_sum]
        refine sum_congr rfl (fun c _ => ?_)
        ring
      _ = ∑ c : Fin q, (1 + if a = c then v else 0) *
          (D + if c = b then (q : ℂ) * v ^ s else 0) := by simp_rw [ih, D]
      _ = ((q : ℂ) + v) * D + (1 + if a = b then v else 0) * ((q : ℂ) * v ^ s) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_zero]
        simp
      _ = _ := by dsimp [D]; rw [pow_succ, pow_succ]; split_ifs <;> ring

/-- The color sum for a path whose endpoints are identified into a cycle. -/
theorem pathCharge_trace (q : ℕ) (v : ℂ) (s : ℕ) :
    ∑ a : Fin q, pathCharge q v s a a = ((q : ℂ) + v)^s + ((q : ℂ) - 1) * v^s := by
  by_cases hq : q = 0
  · subst q
    simp
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  apply mul_left_cancel₀ hq'
  rw [mul_sum]
  simp only [pathCharge_closed, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The color sum for parallel paths with arbitrary endpoint colors. -/
theorem pathCharge_parallel (q : ℕ) (v : ℂ) (s p : ℕ) (hp : 2 ≤ p) :
    let D := ((q : ℂ) + v) ^ s - v ^ s
    (q : ℂ) ^ (p - 1) * (∑ a : Fin q, ∑ b : Fin q, pathCharge q v s a b ^ p) =
      (D + (q : ℂ) * v ^ s) ^ p + ((q : ℂ) - 1) * D ^ p := by
  let D := ((q : ℂ) + v) ^ s - v ^ s
  change (q : ℂ) ^ (p - 1) * (∑ a : Fin q, ∑ b : Fin q, pathCharge q v s a b ^ p) = _
  by_cases hz : q = 0
  · subst q
    have hp0 : p ≠ 0 := by omega
    simp [hp0]
  have hq1 : 1 ≤ q := by omega
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hz
  have hcount (a : Fin q) : ((univ.erase a).card : ℂ) = (q : ℂ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hq1, Nat.cast_one]
  have hinner (a : Fin q) : ∑ b : Fin q, (D + if a = b then (q : ℂ) * v ^ s else 0)^p =
      (D + (q : ℂ) * v ^ s) ^ p + ((q : ℂ) - 1) * D ^ p := by
    let term := fun b : Fin q => (D + if a = b then (q : ℂ) * v ^ s else 0)^p
    change ∑ b : Fin q, term b = _
    have diff : ∑ b ∈ univ.erase a, term b = ∑ _b ∈ univ.erase a, D^p := by
      apply sum_congr rfl
      intro b hb
      have h : a ≠ b := (mem_erase.mp hb).1.symm
      simp [term, h]
    rw [← sum_erase_add _ term (mem_univ a), diff, sum_const, nsmul_eq_mul, hcount]
    simp [term, add_comm]
  apply mul_left_cancel₀ hq'
  calc
    _ = ∑ a : Fin q, ∑ b : Fin q, ((q : ℂ) * pathCharge q v s a b)^p := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      simp_rw [mul_sum, ← mul_pow]
    _ = (q : ℂ) * ((D + (q : ℂ) * v ^ s)^p + ((q : ℂ) - 1) * D^p) := by
      have hrel (a b : Fin q) : (q : ℂ) * pathCharge q v s a b =
          D + if a = b then (q : ℂ) * v ^ s else 0 := pathCharge_closed q v s a b
      simp_rw [hrel, hinner]
      simp [mul_add]

end OMA.MO103491

namespace OMA.MO103491

open Complex

private theorem exp_div_nat_pow (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (a / (n : ℂ)) ^ n = Complex.exp a := by
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp

/-- For a suitable rounded exponent, changing the logarithm by a single period gives
two different roots, both arbitrarily close to the prescribed point. -/
private theorem two_power_roots_near {z : ℂ} (hz : z ≠ 0) (hz₁ : ‖z‖ ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ {w : ℂ}, w ≠ 0 → (N : ℝ) ≤ Real.log ‖w‖ / Real.log ‖z‖ →
        ∃ n : ℕ, N ≤ n ∧ ∃ a b : ℂ,
          dist a z < ε ∧ dist b z < ε ∧ a ≠ b ∧ a ^ n = w ∧ b ^ n = w := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let l : ℝ := Real.log ‖z‖
  have hl : l ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hzpos hz₁
  let M : ℝ := |l| + 3 * Real.pi
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max M (2 * ‖z‖ * M / ε)))
  have hN2 : 2 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN.le
  have hNM : M < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNε : 2 * ‖z‖ * M / ε < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  refine ⟨N, hN2, ?_⟩
  intro w hw hratio
  let u : ℝ := Real.log ‖w‖ / l
  let n : ℕ := ⌊u⌋₊
  have hnN : N ≤ n := Nat.le_floor hratio
  have hn2 : 2 ≤ n := hN2.trans hnN
  have hn0 : n ≠ 0 := by omega
  have hn : (0 : ℝ) < n := by positivity
  have hnNb : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hu : 0 ≤ u := (Nat.cast_nonneg N).trans hratio
  have herr₀ : 0 ≤ u - (n : ℝ) := sub_nonneg.mpr (Nat.floor_le hu)
  have herr₁ : u - (n : ℝ) ≤ 1 := by
    have ht : u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let c : ℂ := Complex.log (w / z ^ n)
  let shift : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp0 : z ^ n ≠ 0 := pow_ne_zero n hz
  have hwz : w / z ^ n ≠ 0 := div_ne_zero hw hp0
  have hlwu : Real.log ‖w‖ = u * l := (div_mul_cancel₀ _ hl).symm
  have hcRe : c.re = (u - (n : ℝ)) * l := by
    change (Complex.log (w / z ^ n)).re = _
    rw [Complex.log_re, norm_div, norm_pow, Real.log_div
      (norm_ne_zero_iff.mpr hw) (pow_ne_zero n (norm_ne_zero_iff.mpr hz)),
      Real.log_pow, hlwu]
    change u * l - (n : ℝ) * l = _
    ring
  have hc : ‖c‖ ≤ |l| + Real.pi := by
    apply (Complex.norm_le_abs_re_add_abs_im c).trans
    have hre : |c.re| ≤ |l| := by
      rw [hcRe, abs_mul, abs_of_nonneg herr₀]
      exact mul_le_of_le_one_left (abs_nonneg _) herr₁
    have him : |c.im| ≤ Real.pi := by
      simpa only [c, Complex.log_im] using Complex.abs_arg_le_pi (w / z ^ n)
    exact add_le_add hre him
  have hshift : ‖shift‖ = 2 * Real.pi := by
    simp [shift, Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  have hcM : ‖c‖ ≤ M := by dsimp [M]; linarith [Real.pi_pos]
  have hcsM : ‖c + shift‖ ≤ M := by
    apply (norm_add_le _ _).trans
    rw [hshift]
    dsimp [M]
    linarith
  have nearby (d : ℂ) (hd : ‖d‖ ≤ M) : dist (z * Complex.exp (d / (n : ℂ))) z < ε := by
    have hnorm : ‖d / (n : ℂ)‖ = ‖d‖ / (n : ℝ) := by simp
    have hsmall : ‖d / (n : ℂ)‖ ≤ 1 := by
      rw [hnorm, div_le_iff₀ hn, one_mul]
      exact hd.trans (hNM.le.trans hnNb)
    have hbound : (2 * ‖z‖ * M) / (n : ℝ) < ε := by
      apply (div_lt_iff₀ hn).2
      have ht := (div_lt_iff₀ hε).mp (hNε.trans_le hnNb)
      simpa [mul_comm ε] using ht
    rw [dist_eq_norm, show z * Complex.exp (d / (n : ℂ)) - z =
      z * (Complex.exp (d / (n : ℂ)) - 1) by ring, norm_mul]
    calc
      _ ≤ ‖z‖ * (2 * ‖d / (n : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hsmall) (norm_nonneg _)
      _ ≤ ‖z‖ * (2 * (M / (n : ℝ))) := by
        rw [hnorm]
        gcongr
      _ < ε := by
        convert hbound using 1
        ring
  let a := z * Complex.exp (c / (n : ℂ))
  let b := z * Complex.exp ((c + shift) / (n : ℂ))
  have hcpow : Complex.exp c = w / z ^ n := Complex.exp_log hwz
  have ha : a ^ n = w := by
    change (z * Complex.exp (c / (n : ℂ))) ^ n = w
    rw [mul_pow, exp_div_nat_pow _ hn0, hcpow]
    field_simp
  have hb : b ^ n = w := by
    change (z * Complex.exp ((c + shift) / (n : ℂ))) ^ n = w
    rw [mul_pow, exp_div_nat_pow _ hn0, Complex.exp_add, hcpow]
    change z ^ n * (w / z ^ n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I)) = w
    rw [Complex.exp_two_pi_mul_I, mul_one]
    field_simp
  have hrotation : Complex.exp (shift / (n : ℂ)) ≠ 1 := by
    intro he
    have hd : n ∣ 1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) hn0).mp
      (by simpa [shift] using he)
    exact (by omega : ¬ n = 1) (Nat.dvd_one.mp hd)
  have hab : a ≠ b := by
    intro he
    have hh := mul_left_cancel₀ hz he
    change Complex.exp (c / (n : ℂ)) = Complex.exp ((c + shift) / (n : ℂ)) at hh
    rw [add_div, Complex.exp_add] at hh
    have hback := mul_left_cancel₀ (Complex.exp_ne_zero (c / (n : ℂ))) ((mul_one _).trans hh)
    exact hrotation hback.symm
  exact ⟨n, hnN, a, b, nearby c hcM, nearby (c + shift) hcsM, hab, ha, hb⟩

/-- Explicit zeros of the equal-path transfer equation near an exterior point. -/
theorem power_roots_near (x q : ℂ) (hx : 1 < ‖x‖) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s p : ℕ, 2 ≤ s ∧ 2 ≤ p ∧ ∃ t : ℂ,
      dist t x < ε ∧ 1 < ‖t‖ ∧ t ≠ 1 - q ∧ (1 + q / (t ^ s - 1)) ^ p = 1 - q := by
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  let ε' : ℝ := min ε (‖x‖ - 1)
  have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hx)
  obtain ⟨N, hN, root⟩ := two_power_roots_near hx0 hx.ne' hε'
  let R : ℝ := ‖x‖ ^ N
  have hR : 0 < R := pow_pos hxpos _
  let c : ℂ := Complex.log (1 - q)
  have hqN : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  let η : ℝ := ‖q‖ / (R + 1)
  have hη : 0 < η := div_pos (norm_pos_iff.mpr hq0) (by positivity)
  obtain ⟨p, hp⟩ := exists_nat_gt (max 2 (max ‖c‖ (2 * ‖c‖ / η)))
  have hp2 : 2 ≤ p := by exact_mod_cast (le_max_left _ _).trans hp.le
  have hp0 : p ≠ 0 := by omega
  have hpR : (0 : ℝ) < p := by positivity
  have hcn : ‖c / (p : ℂ)‖ = ‖c‖ / (p : ℝ) := by simp
  let d : ℂ := Complex.exp (c / (p : ℂ)) - 1
  have hdp : Complex.exp (c / (p : ℂ)) ^ p = 1 - q := by
    rw [exp_div_nat_pow _ hp0]
    exact Complex.exp_log hqN
  have hd : d ≠ 0 := by
    intro h
    have he : Complex.exp (c / (p : ℂ)) = 1 := sub_eq_zero.mp h
    rw [he, one_pow] at hdp
    exact hq0 (by linear_combination hdp)
  have hdsmall : ‖d‖ < η := by
    have hle : ‖c / (p : ℂ)‖ ≤ 1 := by
      rw [hcn, div_le_iff₀ hpR, one_mul]
      exact (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp).le
    calc
      ‖d‖ ≤ 2 * ‖c / (p : ℂ)‖ := Complex.norm_exp_sub_one_le hle
      _ = (2 * ‖c‖) / (p : ℝ) := by rw [hcn, mul_div_assoc]
      _ < η := by
        apply (div_lt_iff₀ hpR).2
        have ht : 2 * ‖c‖ / η < (p : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp
        simpa [mul_comm η] using (div_lt_iff₀ hη).mp ht
  let w := 1 + q / d
  have hwsub : w - 1 = q / d := by ring
  have hwbig : R < ‖w‖ := by
    have hlower : R + 1 < ‖q‖ / ‖d‖ := by
      apply (lt_div_iff₀ (norm_pos_iff.mpr hd)).2
      simpa [mul_comm (R + 1)] using (lt_div_iff₀ (by positivity : 0 < R + 1)).mp hdsmall
    have hupper := norm_sub_le w 1
    rw [hwsub, norm_div, norm_one] at hupper
    linarith
  have hw : w ≠ 0 := norm_pos_iff.mp (hR.trans hwbig)
  have hquot : (N : ℝ) ≤ Real.log ‖w‖ / Real.log ‖x‖ := by
    apply (le_div_iff₀ (Real.log_pos hx)).2
    simpa [R, Real.log_pow] using (Real.log_lt_log hR hwbig).le
  obtain ⟨s, hs, a, b, ha, hb, hab, hap, hbp⟩ := root hw hquot
  have near_avoiding : ∃ t : ℂ, dist t x < ε' ∧ t ≠ 1 - q ∧ t ^ s = w := by
    by_cases h : a = 1 - q
    · exact ⟨b, hb, fun e => hab (h.trans e.symm), hbp⟩
    · exact ⟨a, ha, h, hap⟩
  obtain ⟨t, ht, htne, htRoot⟩ := near_avoiding
  have ht_norm : 1 < ‖t‖ := by
    have hdist : dist t x < ‖x‖ - 1 := ht.trans_le (min_le_right _ _)
    have hreverse : ‖x‖ - ‖t‖ ≤ dist t x := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith
  have hvalue : 1 + q / (w - 1) = Complex.exp (c / (p : ℂ)) := by
    rw [hwsub]
    have hdiv : q / (q / d) = d := by field_simp
    rw [hdiv]
    dsimp [d]
    ring
  refine ⟨s, p, hN.trans hs, hp2, t, ht.trans_le (min_le_left _ _), ht_norm, htne, ?_⟩
  rw [htRoot, hvalue, hdp]

/-- Lifting a sufficiently small nonzero value through a power places a root
arbitrarily close to any prescribed point of the punctured open unit disk. -/
theorem lift_small_power (y : ℂ) (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ < δ → ∃ r : ℕ, 0 < r ∧ ∃ z : ℂ,
      dist z y < ε ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ z ^ r = w := by
  let ε' : ℝ := min ε (1 - ‖y‖)
  have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hy1)
  obtain ⟨N, hN, root⟩ := two_power_roots_near (norm_pos_iff.mp hy0) hy1.ne hε'
  refine ⟨‖y‖ ^ N, pow_pos hy0 _, ?_⟩
  intro w hw hwsmall
  have hquot : (N : ℝ) ≤ Real.log ‖w‖ / Real.log ‖y‖ := by
    apply (le_div_iff_of_neg (Real.log_neg hy0 hy1)).2
    simpa [Real.log_pow] using (Real.log_lt_log (norm_pos_iff.mpr hw) hwsmall).le
  obtain ⟨r, hr, z, _z', hz, _, _, hroot, _⟩ := root hw hquot
  have hr0 : 0 < r := by omega
  have hz0 : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, zero_pow hr0.ne'] at hroot
    exact hw hroot.symm
  have hz1 : ‖z‖ < 1 := by
    have hdist : dist z y < 1 - ‖y‖ := hz.trans_le (min_le_right _ _)
    have hreverse : ‖z‖ - ‖y‖ ≤ dist z y := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith
  exact ⟨r, hr0, z, hz.trans_le (min_le_left _ _), hz0, hz1, hroot⟩

/-- The equal-path equation has zeros at arbitrarily small nonzero second
parameters whenever the center `1 - q` is exterior to the unit disk. -/
theorem exists_theta_root_with_small_y (q : ℂ) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hExt : 1 < ‖1 - q‖) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s p : ℕ, 2 ≤ s ∧ 2 ≤ p ∧ ∃ t : ℂ,
      1 < ‖t‖ ∧ (1 + q / (t ^ s - 1)) ^ p = 1 - q ∧
      (1 + q / (t - 1)) ≠ 0 ∧ ‖1 + q / (t - 1)‖ < δ := by
  let f : ℂ → ℂ := fun t => 1 + q / (t - 1)
  have hcenter : 1 - q - 1 = -q := by ring
  have hfzero : f (1 - q) = 0 := by
    change 1 + q / (1 - q - 1) = 0
    rw [hcenter, div_neg, div_self hq0, add_neg_cancel]
  have hf : ContinuousAt f (1 - q) :=
    continuousAt_const.add (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (by simpa only [hcenter, neg_ne_zero] using hq0))
  obtain ⟨ε, hε, heps⟩ := (Metric.continuousAt_iff.mp hf) δ hδ
  obtain ⟨s, p, hs, hp, t, ht, htNorm, htNe, htRoot⟩ :=
    power_roots_near (1 - q) q hExt hq0 hq1 ε hε
  have htOne : t ≠ 1 := by
    intro he
    simp [he] at htNorm
  have ht0 : t - 1 ≠ 0 := sub_ne_zero.mpr htOne
  have htSmall : ‖f t‖ < δ := by
    simpa only [hfzero, dist_zero_right] using (heps ht)
  have htNonzero : f t ≠ 0 := by
    intro he
    apply htNe
    change 1 + q / (t - 1) = 0 at he
    field_simp [ht0] at he
    linear_combination he
  exact ⟨s, p, hs, hp, t, htNorm, htRoot, htNonzero, htSmall⟩

end OMA.MO103491

namespace OMA.MO103491

open Set

/-- Density in the weighted graph parameters transfers to the Tutte parameters.
The approximation may omit finitely many values of the first parameter, and it only
needs to be proved away from zero and the unit circle in the second parameter. -/
theorem dense_tutte_coordinates (P : ℂ × ℂ → Prop)
    (hroot : ∀ q y : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) → y ≠ 0 → ‖y‖ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ w : ℂ × ℂ, dist w (q, y) < ε ∧ P w) :
    Dense {xy : ℂ × ℂ | xy.1 ≠ 1 ∧ xy.2 ≠ 1 ∧ P ((xy.1 - 1) * (xy.2 - 1), xy.2)} := by
  let Q : Set ℂ := {0, 1, 3, 4}
  let Y : Set ℂ := ({0} : Set ℂ)ᶜ ∩ (Metric.sphere (0 : ℂ) 1)ᶜ
  have hQfinite : Q.Finite := by simp [Q]
  have hQ : Dense Qᶜ := hQfinite.countable.dense_compl ℝ
  have hSph : Dense (Metric.sphere (0 : ℂ) 1)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (interior_sphere 0 one_ne_zero)
  have hY : Dense Y :=
    (dense_compl_singleton 0).inter_of_isOpen_right hSph Metric.isClosed_sphere.isOpen_compl
  have hP : Dense {p | P p} := by
    apply Dense.of_closure
    refine (hQ.prod hY).mono ?_
    rintro ⟨q, y⟩ ⟨hq, hy₀, hy₁⟩
    have hy0 : y ≠ 0 := by simpa using hy₀
    have hy1 : ‖y‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy₁
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨w, hw, hp⟩ := hroot q y hq hy0 hy1 ε hε
    exact ⟨w, hp, by rwa [dist_comm]⟩
  let G : Set (ℂ × ℂ) := ({0} : Set ℂ)ᶜ ×ˢ ({1} : Set ℂ)ᶜ
  let S : Set (ℂ × ℂ) := {p | P p} ∩ G
  have hG : Dense G := (dense_compl_singleton 0).prod (dense_compl_singleton 1)
  have hOpenG : IsOpen G := isOpen_compl_singleton.prod isOpen_compl_singleton
  have hS : Dense S := hP.inter_of_isOpen_right hG hOpenG
  let chart : ℂ × ℂ → ℂ × ℂ := fun p => (1 + p.1 / (p.2 - 1), p.2)
  have hChart {p : ℂ × ℂ} (hp : p.2 ≠ 1) : ContinuousAt chart p :=
    (continuousAt_const.add (continuousAt_fst.div (continuousAt_snd.sub continuousAt_const)
      (sub_ne_zero.mpr hp))).prodMk continuousAt_snd
  have hRange : Dense (chart '' S) := by
    have hStrip : Dense ((univ : Set ℂ) ×ˢ ({1} : Set ℂ)ᶜ) :=
      dense_univ.prod (dense_compl_singleton 1)
    apply Dense.of_closure
    refine hStrip.mono ?_
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have hy1 : y ≠ 1 := by simpa using hy
    let p : ℂ × ℂ := ((x - 1) * (y - 1), y)
    have hBack : chart p = (x, y) := by
      refine Prod.ext ?_ rfl
      change 1 + (x - 1) * (y - 1) / (y - 1) = x
      rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy1)]
      ring
    rw [← hBack]
    exact mem_closure_image (hChart (p := p) hy1) (hS p)
  refine hRange.mono ?_
  rintro _ ⟨⟨q, y⟩, ⟨hPq, hq, hy⟩, rfl⟩
  have hq0 : q ≠ 0 := by simpa using hq
  have hy1 : y ≠ 1 := by simpa using hy
  have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  change 1 + q / (y - 1) ≠ 1 ∧ y ≠ 1 ∧ P ((1 + q / (y - 1) - 1) * (y - 1), y)
  refine ⟨?_, hy1, ?_⟩
  · intro h
    have hzero : q / (y - 1) = 0 := by linear_combination h
    exact div_ne_zero hq0 hy0 hzero
  · rwa [add_sub_cancel_left, div_mul_cancel₀ _ hy0]

end OMA.MO103491

namespace OMA.MO103491

/-- A weighted graph zero in coordinates `(q, y)`, with edge weight `y - 1`. -/
def IsWeightedGraphZero (z : ℂ × ℂ) : Prop :=
  ∃ (n m : ℕ) (edge : Fin m → Fin n × Fin n),
    (fkPoly edge (fun _ => z.2 - 1)).eval z.1 = 0

/-- Finite vertex and edge types can be relabeled by initial segments. -/
theorem isWeightedGraphZero_of_fk {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (q y : ℂ)
    (hzero : (fkPoly edge (fun _ => y - 1)).eval q = 0) : IsWeightedGraphZero (q, y) := by
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  refine ⟨_, _, fun j => Prod.map v v (edge (e.symm j)), ?_⟩
  rw [fk_relabel v e edge (fun _ => y - 1)]
  exact hzero

/-- The exact Tutte density statement follows from the weighted-graph root
approximation on the indicated dense subset of the parameter plane. -/
theorem tutte_dense_of_fk_roots
    (hroot : ∀ q y : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) → y ≠ 0 → ‖y‖ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ w : ℂ × ℂ, dist w (q, y) < ε ∧ IsWeightedGraphZero w) :
    type_of% @OMA.S_mo_103491.main := by
  refine (dense_tutte_coordinates IsWeightedGraphZero hroot).mono ?_
  rintro ⟨x, y⟩ ⟨hx, hy, n, m, edge, hzero⟩
  exact exists_tutte_zero_of_fk_eval_zero edge x y hx hy hzero

end OMA.MO103491

namespace OMA.MO103491

/-- Approximation outside the unit circle, arbitrarily small nonzero seeds,
and lifting through integer powers give approximation throughout the generic
weighted graph parameter plane. -/
theorem weighted_roots_near (P : ℂ × ℂ → Prop)
    (outer : ∀ q y : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) → 1 < ‖y‖ →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℂ, dist t y < ε ∧ P (q, t))
    (seeds : ∀ q : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ q' w : ℂ, dist q' q < ε ∧ w ≠ 0 ∧ ‖w‖ < δ ∧ P (q', w))
    (parallel : ∀ (q y : ℂ) (r : ℕ), 0 < r → P (q, y ^ r) → P (q, y))
    (q y : ℂ) (hq : q ∉ ({0, 1, 3, 4} : Set ℂ)) (hy0 : y ≠ 0) (hy1 : ‖y‖ ≠ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ × ℂ, dist w (q, y) < ε ∧ P w := by
  rcases lt_or_gt_of_ne hy1 with hin | hout
  · obtain ⟨δ, hδ, lift⟩ := lift_small_power y (norm_pos_iff.mpr hy0) hin ε hε
    obtain ⟨q', w, hqDist, hw0, hwNorm, hseed⟩ := seeds q hq ε hε δ hδ
    obtain ⟨r, hr, t, htDist, _, _, htPower⟩ := lift w hw0 hwNorm
    refine ⟨(q', t), ?_, parallel q' t r hr ?_⟩
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hqDist, htDist⟩
    · rwa [htPower]
  · obtain ⟨t, ht, hroot⟩ := outer q y hq hout ε hε
    refine ⟨(q, t), ?_, hroot⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hε, ht⟩

end OMA.MO103491

namespace OMA.MO103491

/-- Replacing each indexed edge by the same number of parallel copies lifts
a weighted-graph zero through that power of the second parameter. -/
theorem weighted_graph_zero_parallel (q y : ℂ) (r : ℕ) (_hr : 0 < r) :
    IsWeightedGraphZero (q, y ^ r) → IsWeightedGraphZero (q, y) := by
  rintro ⟨n, m, edge, hzero⟩
  apply isWeightedGraphZero_of_fk (parallelEdge edge (fun _ => r)) q y
  rw [fkPoly_parallel_thickening]
  exact hzero

end OMA.MO103491

namespace OMA.MO103491

open Finset Polynomial

noncomputable section

private def terminalColor {I : Type} {q : ℕ} (a b : Fin q) (c : I → Fin q) :
    Bool ⊕ I → Fin q
  | .inl false => a
  | .inl true => b
  | .inr i => c i

private def terminalSum {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (edge : E → (Bool ⊕ I) × (Bool ⊕ I)) (v : ℂ) {q : ℕ} (a b : Fin q) : ℂ :=
  ∑ c : I → Fin q, ∏ i : E,
    weightedColorFactor (terminalColor a b c) (edge i).1 (edge i).2 v

private def prependVertex {n : ℕ} : Bool ⊕ Fin n → Bool ⊕ Fin (n + 1)
  | .inl false => .inr 0
  | .inl true => .inl true
  | .inr i => .inr i.succ

/-- A path with n interior vertices. The left and right terminals are false and true. -/
def pathEdges : (n : ℕ) → Fin (n + 1) → (Bool ⊕ Fin n) × (Bool ⊕ Fin n)
  | 0 => fun _ => (.inl false, .inl true)
  | n + 1 => Fin.cases (.inl false, .inr 0)
      (fun i => Prod.map prependVertex prependVertex (pathEdges n i))

private theorem path_terminal_zero (v : ℂ) {q : ℕ} (a b : Fin q) :
    terminalSum (pathEdges 0) v a b = 1 + if a = b then v else 0 := by
  simp [terminalSum, pathEdges, weightedColorFactor, terminalColor]
  rfl

private theorem terminalColor_prepend {n q : ℕ} (a b d : Fin q) (c : Fin n → Fin q)
    (i : Bool ⊕ Fin n) :
    terminalColor a b (Fin.cons d c) (prependVertex i) = terminalColor d b c i := by
  rcases i with (_ | _) | i <;> rfl

private theorem path_terminal_succ (n : ℕ) (v : ℂ) {q : ℕ} (a b : Fin q) :
    terminalSum (pathEdges (n + 1)) v a b =
      ∑ d : Fin q, (1 + if a = d then v else 0) * terminalSum (pathEdges n) v d b := by
  classical
  simp only [terminalSum]
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin q)
  rw [← Fintype.sum_equiv e _ _
    (fun z => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∏ i : Fin (n + 2),
    weightedColorFactor (terminalColor a b (Fin.cons d c))
      (pathEdges (n + 1) i).1 (pathEdges (n + 1) i).2 v) = _
  conv_lhs => rw [Fin.prod_univ_succ]
  change (1 + if a = d then v else 0) * (∏ i : Fin (n + 1),
    (1 + if terminalColor a b (Fin.cons d c) (prependVertex (pathEdges n i).1) =
      terminalColor a b (Fin.cons d c) (prependVertex (pathEdges n i).2)
      then v else 0)) = _
  simp only [terminalColor_prepend, weightedColorFactor]

private def parallelVertex {P I : Type} (j : P) : Bool ⊕ I → Bool ⊕ (P × I) :=
  Sum.map id fun i => (j, i)

/-- Parallel paths have common terminals and mutually disjoint interior vertices. -/
def thetaEdges (n p : ℕ) :
    Fin p × Fin (n + 1) → (Bool ⊕ (Fin p × Fin n)) × (Bool ⊕ (Fin p × Fin n)) :=
  fun i => Prod.map (parallelVertex i.1) (parallelVertex i.1) (pathEdges n i.2)

private theorem terminalColor_parallel {P I : Type} {q : ℕ} (a b : Fin q)
    (c : P → I → Fin q) (j : P) (i : Bool ⊕ I) :
    terminalColor a b (Function.uncurry c) (parallelVertex j i) = terminalColor a b (c j) i := by
  rcases i with (_ | _) | i <;> rfl

private theorem theta_terminal (n p : ℕ) (v : ℂ) {q : ℕ} (a b : Fin q) :
    terminalSum (thetaEdges n p) v a b = (terminalSum (pathEdges n) v a b) ^ p := by
  classical
  have hpow : (∏ _ : Fin p, terminalSum (pathEdges n) v a b) =
      (terminalSum (pathEdges n) v a b) ^ p := by simp
  rw [← hpow]
  simp only [terminalSum, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.curry (Fin p) (Fin n) (Fin q))
  intro c
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  change weightedColorFactor (terminalColor a b c)
    (parallelVertex j (pathEdges n i).1) (parallelVertex j (pathEdges n i).2) v = _
  have hc : Function.uncurry ((Equiv.curry (Fin p) (Fin n) (Fin q)) c) = c := rfl
  simp only [weightedColorFactor, ← terminalColor_parallel, hc]

private def closeVertex {I : Type} : Bool ⊕ I → Option I
  | .inl _ => none
  | .inr i => some i

/-- Identifying the two terminals of a path gives a cycle. -/
def cycleEdges (n : ℕ) : Fin (n + 1) → Option (Fin n) × Option (Fin n) :=
  fun i => Prod.map closeVertex closeVertex (pathEdges n i)

private theorem prepend_close_injective (n : ℕ) :
    Function.Injective (closeVertex ∘ @prependVertex n) := by
  intro a b h
  rcases a with (_ | _) | a <;> rcases b with (_ | _) | b <;>
    simp_all [prependVertex, closeVertex, Ne.symm (Fin.succ_ne_zero _)]

theorem path_isLoopless (n : ℕ) : IsLoopless (pathEdges n) := by
  intro i
  induction n with
  | zero => exact Bool.noConfusion ∘ Sum.inl.inj
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change Sum.inl false ≠ (Sum.inr 0 : Bool ⊕ Fin (n + 1))
      simp
    · intro eq
      exact ih j (prepend_close_injective n (congrArg closeVertex eq))

theorem theta_isLoopless (n p : ℕ) : IsLoopless (thetaEdges n p) := by
  intro i h
  have inj : Function.Injective (@parallelVertex (Fin p) (Fin n) i.1) :=
    Sum.map_injective.mpr ⟨fun _ _ h' => h', fun _ _ h' => (Prod.mk.inj h').2⟩
  exact path_isLoopless n i.2 (inj h)

theorem cycle_isLoopless (n : ℕ) : IsLoopless (cycleEdges (n + 1)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (none : Option (Fin (n + 1))) ≠ some 0
    simp
  · intro eq
    exact path_isLoopless n j (prepend_close_injective n eq)

private def terminalColorEquiv (I : Type) (q : ℕ) :
    (Fin q × (Fin q × (I → Fin q))) ≃ (Bool ⊕ I → Fin q) where
  toFun x := terminalColor x.1 x.2.1 x.2.2
  invFun c := (c (.inl false), c (.inl true), fun i => c (.inr i))
  left_inv _ := rfl
  right_inv c := by
    funext i
    rcases i with (_ | _) | i <;> rfl

private theorem colorPartition_paths (n p : ℕ) (v : ℂ) (q : ℕ) :
    colorPartition (thetaEdges n p) (fun _ => v) q =
      ∑ a : Fin q, ∑ b : Fin q, (terminalSum (pathEdges n) v a b) ^ p := by
  classical
  unfold colorPartition
  rw [← Fintype.sum_equiv (terminalColorEquiv (Fin p × Fin n) q) _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact theta_terminal n p v a b

private def closedColor {I : Type} {q : ℕ} (a : Fin q) (c : I → Fin q) :
    Option I → Fin q := fun i => i.elim a c

private theorem closedColor_close {I : Type} {q : ℕ} (a : Fin q) (c : I → Fin q)
    (i : Bool ⊕ I) : closedColor a c (closeVertex i) = terminalColor a a c i := by
  rcases i with (_ | _) | i <;> rfl

private def closedColorEquiv (I : Type) (q : ℕ) :
    (Fin q × (I → Fin q)) ≃ (Option I → Fin q) where
  toFun c := closedColor c.1 c.2
  invFun c := (c none, fun i => c (some i))
  left_inv _ := rfl
  right_inv c := by
    funext i
    cases i <;> rfl

private theorem colorPartition_cycle (n : ℕ) (v : ℂ) (q : ℕ) :
    colorPartition (cycleEdges n) (fun _ => v) q = ∑ a : Fin q, terminalSum (pathEdges n) v a a := by
  classical
  unfold colorPartition
  rw [← Fintype.sum_equiv (closedColorEquiv (Fin n) q) _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, terminalSum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro i _
  change weightedColorFactor (closedColor a c)
    (closeVertex (pathEdges n i).1) (closeVertex (pathEdges n i).2) v = _
  simp only [weightedColorFactor, closedColor_close]
private theorem path_terminal_charge (n : ℕ) (v : ℂ) {q : ℕ} (a b : Fin q) :
    terminalSum (pathEdges n) v a b = pathCharge q v (n + 1) a b := by
  induction n generalizing a b with
  | zero =>
    rw [path_terminal_zero, pathCharge]
    simp only [pathCharge, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  | succ n ih =>
    rw [path_terminal_succ, pathCharge]
    simp_rw [ih]

private theorem fk_theta_eval (n p : ℕ) (hp : 2 ≤ p) (q v : ℂ) :
    let D := (q + v) ^ (n + 1) - v ^ (n + 1)
    q ^ (p - 1) * (fkPoly (thetaEdges n p) (fun _ => v)).eval q =
      (D + q * v ^ (n + 1)) ^ p + (q - 1) * D ^ p := by
  let D : ℂ[X] := (X + C v) ^ (n + 1) - C (v ^ (n + 1))
  have polyEq : X ^ (p - 1) * fkPoly (thetaEdges n p) (fun _ => v) =
      (D + X * C (v ^ (n + 1))) ^ p + (X - 1) * D ^ p := by
    apply polynomial_eq_of_eval_nat
    intro k
    simp only [D, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      fkPoly_eval_nat, colorPartition_paths, path_terminal_charge]
    exact pathCharge_parallel k v (n + 1) p hp
  simpa only [D, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    using congrArg (Polynomial.eval q) polyEq

private theorem fk_cycle_eval (n : ℕ) (q v : ℂ) :
    (fkPoly (cycleEdges n) (fun _ => v)).eval q = (q + v) ^ (n + 1) +
      (q - 1) * v ^ (n + 1) := by
  have polyEq : fkPoly (cycleEdges n) (fun _ => v) =
      (X + C v) ^ (n + 1) + (X - 1) * C (v ^ (n + 1)) := by
    apply polynomial_eq_of_eval_nat
    intro k
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      fkPoly_eval_nat, colorPartition_cycle, path_terminal_charge]
    exact pathCharge_trace k v (n + 1)
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    using congrArg (Polynomial.eval q) polyEq

private theorem exists_fin_fk_zero {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (hl : IsLoopless edge)
    (q v : ℂ) (h : (fkPoly edge (fun _ => v)).eval q = 0) :
    ∃ n m : ℕ, ∃ edge : Fin m → Fin n × Fin n,
      IsLoopless edge ∧ (fkPoly edge (fun _ => v)).eval q = 0 := by
  classical
  let ve := Fintype.equivFin V
  let ee := Fintype.equivFin E
  refine ⟨Fintype.card V, Fintype.card E, fun i => Prod.map ve ve (edge (ee.symm i)), ?_, ?_⟩
  · intro i eq
    exact hl _ (ve.injective eq)
  · simpa only [fk_relabel ve ee edge (fun _ => v)] using h

private theorem pow_sub_one_ne_zero (s : ℕ) (hs : s ≠ 0) (t : ℂ) (ht : 1 < ‖t‖) :
    t ^ s - 1 ≠ 0 := by
  intro h
  have hnorm := congrArg norm (sub_eq_zero.mp h)
  rw [norm_pow, norm_one] at hnorm
  exact (one_lt_pow₀ ht hs).ne' hnorm

/-- Realize the theta-family root equation in an actual loopless multigraph. -/
theorem theta_fk_zero (s p : ℕ) (hs : 2 ≤ s) (hp : 2 ≤ p) (t q : ℂ)
    (ht : 1 < ‖t‖) (hq : q ≠ 0)
    (root : (1 + q / (t ^ s - 1)) ^ p = 1 - q) :
    ∃ n m : ℕ, ∃ edge : Fin m → Fin n × Fin n,
      IsLoopless edge ∧ (fkPoly edge (fun _ => q / (t - 1))).eval q = 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  let v := q / (t - 1)
  let d := t ^ (n + 1) - 1
  have hd : d ≠ 0 := pow_sub_one_ne_zero _ (by omega) t ht
  have htne : t ≠ 1 := by
    intro e
    simp [e] at ht
  have hqv : q + v = t * v := by
    dsimp [v]
    field_simp [sub_ne_zero.mpr htne]
    ring
  have hD : (q + v) ^ (n + 1) - v ^ (n + 1) = v ^ (n + 1) * d := by
    rw [hqv, mul_pow]
    dsimp [d]
    ring
  have hDv : v ^ (n + 1) * d + q * v ^ (n + 1) =
      (v ^ (n + 1) * d) * (1 + q / d) := by
    field_simp [hd]
  have hz := fk_theta_eval n p hp q v
  dsimp only at hz
  rw [hD, hDv, mul_pow, show (1 + q / d) ^ p = 1 - q from root] at hz
  have hzero : (v ^ (n + 1) * d) ^ p * (1 - q) +
      (q - 1) * (v ^ (n + 1) * d) ^ p = 0 := by ring
  rw [hzero] at hz
  exact exists_fin_fk_zero (thetaEdges n p) (theta_isLoopless n p) q v
    ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hq))

/-- Realize the same root equation using a cycle with parallel edge bundles. -/
theorem cycle_bundle_fk_zero (s p : ℕ) (hs : 2 ≤ s) (hp : 2 ≤ p) (t q : ℂ)
    (ht : 1 < ‖t‖) (_hq : q ≠ 0)
    (root : (1 + q / (t ^ s - 1)) ^ p = 1 - q) :
    ∃ n m : ℕ, ∃ edge : Fin m → Fin n × Fin n,
      IsLoopless edge ∧ (fkPoly edge (fun _ => t - 1)).eval q = 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 + 1 := ⟨p - 2, by omega⟩
  let w := t ^ s - 1
  have hw : w ≠ 0 := pow_sub_one_ne_zero s (by omega) t ht
  have hqw : q + w = w * (1 + q / w) := by
    field_simp [hw]
    ring
  have hz : (fkPoly (cycleEdges (n + 1)) (fun _ => w)).eval q = 0 := by
    rw [fk_cycle_eval, hqw, mul_pow, show (1 + q / w) ^ (n + 1 + 1) = 1 - q from root]
    ring
  apply exists_fin_fk_zero (parallelEdge (cycleEdges (n + 1)) (fun _ => s))
    (parallel_isLoopless (cycle_isLoopless n) _) q (t - 1)
  rwa [fkPoly_parallel_thickening]
end

end OMA.MO103491

/-!
# Small nonzero weights after coning

Three cones shift a root by three if all the joining edges have weight
−1. For a fixed value of y of norm less than one, replacing these edges
by parallel copies of weight y − 1 makes their effective weights
converge to −1. The loopless random-cluster polynomials stay monic
of fixed degree, so the shifted root is approximated by roots for
the uniform weight y − 1.
-/

namespace OMA.MO103491

open Filter Polynomial
open scoped Topology

noncomputable section

private abbrev ConeVertices (V : Type*) := Option (Option (Option V))
private abbrev ConeEdges (V E : Type*) := ((E ⊕ V) ⊕ Option V) ⊕ Option (Option V)

private def tripleConeEdge {V E : Type*} (edge : E → V × V) :
    ConeEdges V E → ConeVertices V × ConeVertices V :=
  coneEdge (coneEdge (coneEdge edge))

private def idealConeWeight {V E : Type*} (y : ℂ) : ConeEdges V E → ℂ :=
  coneWeight (V := Option (Option V)) (coneWeight (V := Option V)
    (coneWeight (V := V) (fun _ : E => y - 1)))

private def coneCopies {V E : Type*} (M : ℕ) : ConeEdges V E → ℕ
  | .inl (.inl (.inl _)) => 1
  | _ => M

private theorem cone_eval_succ {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (w : E → ℂ) (q : ℂ) :
    (fkPoly (coneEdge edge) (coneWeight w)).eval (q + 1) =
      (q + 1) * (fkPoly edge w).eval q := by
  rw [fkPoly_cone, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right]

private theorem tripleCone_root {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (q y : ℂ)
    (hroot : (fkPoly edge (fun _ => y - 1)).eval (q - 3) = 0) :
    (fkPoly (tripleConeEdge edge) (idealConeWeight y)).eval q = 0 := by
  unfold tripleConeEdge idealConeWeight
  nth_rw 1 [show q = (q - 3) + 1 + 1 + 1 by ring]
  rw [cone_eval_succ, cone_eval_succ, cone_eval_succ, hroot]
  ring

private theorem effective_weights_tendsto {V E : Type*} {y : ℂ} (hy : ‖y‖ < 1)
    (i : ConeEdges V E) :
    Tendsto (fun M : ℕ => y ^ coneCopies M i - 1) atTop (𝓝 (idealConeWeight y i)) := by
  have hpow : Tendsto (fun M : ℕ => y ^ M - 1) atTop (𝓝 (-1 : ℂ)) := by
    simpa only [zero_sub] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy).sub_const (1 : ℂ)
  rcases i with ((i | u) | v) | w
  · simpa only [coneCopies, idealConeWeight, coneWeight, pow_one] using
      (tendsto_const_nhds (x := y - 1) (f := (atTop : Filter ℕ)))
  · simpa only [coneCopies, idealConeWeight, coneWeight] using hpow
  · simpa only [coneCopies, idealConeWeight, coneWeight] using hpow
  · simpa only [coneCopies, idealConeWeight, coneWeight] using hpow

/-- A loopless FK root expressed with standard finite-numbered vertex and edge types. -/
def IsLooplessWeightedGraphZero (z : ℂ × ℂ) : Prop :=
  ∃ (n m : ℕ) (edge : Fin m → Fin n × Fin n), IsLoopless edge ∧
    (fkPoly edge (fun _ => z.2 - 1)).eval z.1 = 0

/-- Relabel a finite loopless witness without changing its root or weights. -/
theorem isLooplessWeightedGraphZero_of_fk {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (q y : ℂ)
    (hl : IsLoopless edge) (hz : (fkPoly edge (fun _ => y - 1)).eval q = 0) :
    IsLooplessWeightedGraphZero (q, y) := by
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let edge' (i : Fin (Fintype.card E)) := Prod.map ev ev (edge (ee.symm i))
  refine ⟨Fintype.card V, Fintype.card E, edge', ?_, ?_⟩
  · intro i hi
    exact hl (ee.symm i) (ev.injective hi)
  · change (fkPoly edge' (fun _ => y - 1)).eval q = 0
    rw [show fkPoly edge' (fun _ => y - 1) = fkPoly edge (fun _ => y - 1) from
      fk_relabel ev ee edge (fun _ => y - 1)]
    exact hz

private theorem looplessWeightedGraphZero_to_weighted {q y : ℂ}
    (h : IsLooplessWeightedGraphZero (q, y)) : IsWeightedGraphZero (q, y) := by
  obtain ⟨n, m, edge, _, hroot⟩ := h
  exact ⟨n, m, edge, hroot⟩

/-- Three cones shift an FK zero by three, in the limit of parallel copies
on the joining edges. The uniform edge weight stays fixed. -/
theorem approximate_fk_zero_after_three_cones {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (edge : E → V × V) (q y : ℂ)
    (hl : IsLoopless edge) (hy : ‖y‖ < 1)
    (hroot : (fkPoly edge (fun _ => y - 1)).eval (q - 3) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q' : ℂ, dist q' q < ε ∧ IsLooplessWeightedGraphZero (q', y) := by
  let edge₃ := tripleConeEdge edge
  let w (M : ℕ) (i : ConeEdges V E) : ℂ := y ^ coneCopies M i - 1
  let p (M : ℕ) := fkPoly edge₃ (w M)
  have hloop : IsLoopless edge₃ := cone_isLoopless (cone_isLoopless (cone_isLoopless hl))
  have hzero : (fkPoly edge₃ (idealConeWeight y)).eval q = 0 := tripleCone_root edge q y hroot
  have hlim : Tendsto (fun M => (p M).eval q) atTop (𝓝 0) := by
    rw [← hzero]
    exact fk_eval_tendsto_weights edge₃ q w (idealConeWeight y) (effective_weights_tendsto hy)
  have hnear := eventually_roots_near_of_tendsto_eval (p := p)
    (fun M => (fkPoly_monic_degree edge₃ (w M) hloop).1)
    (fun M => (fkPoly_monic_degree edge₃ (w M) hloop).2) q hlim hε
  obtain ⟨M, q', hM, hq'⟩ := hnear.exists
  refine ⟨q', by simpa only [dist_eq_norm] using hq', ?_⟩
  apply isLooplessWeightedGraphZero_of_fk (parallelEdge edge₃ (coneCopies M)) q' y
    (parallel_isLoopless hloop (coneCopies M))
  rw [fkPoly_parallel_thickening]
  exact hM

private theorem outside_one_of_two_discs (q : ℂ) : 1 < ‖1 - q‖ ∨ 1 < ‖1 - (q - 3)‖ := by
  by_contra! h
  have ht := norm_sub_le (1 - (q - 3)) (1 - q)
  rw [show (1 - (q - 3)) - (1 - q) = (3 : ℂ) by ring] at ht
  norm_num at ht
  linarith only [h.1, h.2, ht]

/-- Exact small-weight roots outside the unit disc centered at one imply
arbitrarily small nonzero-weight FK roots near every admissible q. -/
theorem smallSeeds_of_exterior
    (exteriorSeeds : ∀ q : ℂ, q ≠ 0 → q ≠ 1 → 1 < ‖1 - q‖ →
      ∀ δ : ℝ, 0 < δ → ∃ y : ℂ, y ≠ 0 ∧ ‖y‖ < δ ∧ IsLooplessWeightedGraphZero (q, y)) :
    ∀ q : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ q' y : ℂ, dist q' q < ε ∧ y ≠ 0 ∧ ‖y‖ < δ ∧ IsWeightedGraphZero (q', y) := by
  intro q hq ε hε δ hδ
  have hq' : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 3 ∧ q ≠ 4 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hq
  rcases outside_one_of_two_discs q with hext | hext
  · obtain ⟨y, hy, hnorm, hzero⟩ := exteriorSeeds q hq'.1 hq'.2.1 hext δ hδ
    exact ⟨q, y, by simpa only [dist_self] using hε, hy, hnorm,
      looplessWeightedGraphZero_to_weighted hzero⟩
  · have hq3 : q - 3 ≠ 0 := sub_ne_zero.mpr hq'.2.2.1
    have hq4 : q - 3 ≠ 1 := by
      intro h
      apply hq'.2.2.2
      linear_combination h
    obtain ⟨y, hy, hnorm, n, m, edge, hl, hroot⟩ :=
      exteriorSeeds (q - 3) hq3 hq4 hext (min δ 1) (lt_min hδ zero_lt_one)
    obtain ⟨q', hdist, hqzero⟩ := approximate_fk_zero_after_three_cones edge q y hl
      (hnorm.trans_le (min_le_right _ _)) hroot hε
    exact ⟨q', y, hdist, hy, hnorm.trans_le (min_le_left _ _),
      looplessWeightedGraphZero_to_weighted hqzero⟩

end

end OMA.MO103491

namespace OMA.MO103491

/-- There are weighted graph roots near each admissible q with arbitrarily
small nonzero y. -/
theorem smallSeeds :
    ∀ q : ℂ, q ∉ ({0, 1, 3, 4} : Set ℂ) →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ q' y : ℂ, dist q' q < ε ∧ y ≠ 0 ∧ ‖y‖ < δ ∧ IsWeightedGraphZero (q', y) := by
  apply smallSeeds_of_exterior
  intro q hq0 hq1 hExt δ hδ
  obtain ⟨s, p, hs, hp, t, ht, htheta, hy, hnorm⟩ :=
    exists_theta_root_with_small_y q hq0 hq1 hExt δ hδ
  obtain ⟨n, m, edge, hl, hroot⟩ := theta_fk_zero s p hs hp t q ht hq0 htheta
  refine ⟨1 + q / (t - 1), hy, hnorm, n, m, edge, hl, ?_⟩
  change (fkPoly edge (fun _ => (1 + q / (t - 1)) - 1)).eval q = 0
  rw [show (1 + q / (t - 1)) - 1 = q / (t - 1) by ring]
  exact hroot

end OMA.MO103491

namespace OMA.MO103491

/-- Cycles with parallel edge bundles provide nearby zeros in the exterior
second-parameter region. -/
theorem weighted_roots_near_exterior (q y : ℂ) (hq : q ∉ ({0, 1, 3, 4} : Set ℂ))
    (hy : 1 < ‖y‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℂ, dist t y < ε ∧ IsWeightedGraphZero (q, t) := by
  have hq0 : q ≠ 0 := by
    intro h
    exact hq (by simp [h])
  have hq1 : q ≠ 1 := by
    intro h
    exact hq (by simp [h])
  obtain ⟨s, p, hs, hp, t, ht, htNorm, _, htRoot⟩ := power_roots_near y q hy hq0 hq1 ε hε
  obtain ⟨n, m, edge, _, hzero⟩ := cycle_bundle_fk_zero s p hs hp t q htNorm hq0 htRoot
  exact ⟨t, ht, n, m, edge, hzero⟩

end OMA.MO103491

open OMA.MO103491

theorem OMA.solution : type_of% @OMA.S_mo_103491.main := by
  exact tutte_dense_of_fk_roots
    (weighted_roots_near IsWeightedGraphZero weighted_roots_near_exterior
      smallSeeds weighted_graph_zero_parallel)
