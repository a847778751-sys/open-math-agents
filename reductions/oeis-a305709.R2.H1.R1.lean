import OMAReductions.R_oeis_a305709_R2

-- Credit: @a847778751-sys

/-!
# Two explicit norm families for the remaining Pell cases of OEIS A305709

The existing R2 reduction narrows the square-product conjecture of Peter Kagey
to solutions of the negative Pell equation. Four auxiliary Pell orbits of
absolute norm 7 or 31 provide strict witnesses on explicit residue classes.
The other cases split according to whether the positive Pell coordinate
is divisible by 7.

Put w = 2a+1. Descent writes b+w√2 as (1+√2)(u+v√2)^2. Multiplying
u+v√2 by 1+2√2, 3+√2, 1+4√2, or 7+3√2 gives U+V√2 with the indicated
absolute norm. When an integer q satisfies the corresponding residue
condition, qU² and 2qV² lie strictly between 2a² and 2(a+1)². Multiplying
them by 2a² yields the square (2aqUV)².

Source problem: https://oeis.org/A305709
The reduction starts from the R2 construction credited to @jh005479-sudo.
-/

namespace OMA.R_oeis_a305709_R2_H1_R1

private lemma pell_coord (V : ℕ) (Vpos : 0 < V) (b : ℤ) (bpos : 0 < b)
    (norm : b^2 - 2*(V : ℤ)^2 = -1) :
    ∃ u v : ℤ, b = u^2 + 2*v^2 + 4*u*v ∧ (V : ℤ) = u^2 + 2*v^2 + 2*u*v := by
  induction V using Nat.strong_induction_on generalizing b with
  | h V ih =>
    have Vpos' : 0 < (V : ℤ) := by exact_mod_cast Vpos
    have b_lt : b < 2 * (V : ℤ) := by
      by_contra! wrong
      have hp := mul_nonneg (show 0 ≤ b - 2*(V : ℤ) by omega)
        (show 0 ≤ b + 2*(V : ℤ) by omega)
      nlinarith only [hp, norm, sq_nonneg (V : ℤ)]
    by_cases eq : V = 1
    · subst V
      have eb : b = 1 := by omega
      exact ⟨1, 0, by norm_num [eb]⟩
    have Vlarge : 3 ≤ (V : ℤ) := by
      by_contra! small
      have eV : V = 2 := by omega
      subst V
      have b_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases b_cases with rfl | rfl | rfl <;> norm_num at norm
    have strict : (V : ℤ) < b := by
      by_contra! wrong
      have hp := mul_nonneg (show 0 ≤ (V : ℤ)-b by omega) (show 0 ≤ (V : ℤ)+b by omega)
      have hv := mul_nonneg (show 0 ≤ (V : ℤ)-3 by omega) (show 0 ≤ (V : ℤ)+3 by omega)
      nlinarith only [hp, hv, norm]
    let B' := 3*b - 4*(V : ℤ)
    let V' := 3*(V : ℤ) - 2*b
    have Bpos' : 0 < B' := by
      dsimp [B']
      by_contra! wrong
      have hp := mul_nonneg (show 0 ≤ 4*(V : ℤ)-3*b by omega)
        (show 0 ≤ 4*(V : ℤ)+3*b by omega)
      have hv := mul_nonneg (show 0 ≤ (V : ℤ)-3 by omega) (show 0 ≤ (V : ℤ)+3 by omega)
      nlinarith only [hp, hv, norm]
    have Vpos'' : 0 < V' := by
      dsimp [V']
      by_contra! wrong
      have hp := mul_nonneg (show 0 ≤ 2*b-3*(V : ℤ) by omega)
        (show 0 ≤ 2*b+3*(V : ℤ) by omega)
      nlinarith only [hp, norm, sq_nonneg (V : ℤ)]
    have Vlt' : V' < V := by dsimp [V']; omega
    have cast : (V'.toNat : ℤ) = V' := Int.toNat_of_nonneg Vpos''.le
    have Vnatpos : 0 < V'.toNat := by omega
    have Vnatlt : V'.toNat < V := by omega
    have norm' : B'^2 - 2*(V'.toNat : ℤ)^2 = -1 := by
      rw [cast]
      dsimp [B', V']
      nlinarith only [norm]
    obtain ⟨u, v, hb, hv⟩ := ih V'.toNat Vnatlt Vnatpos B' Bpos' norm'
    rw [cast] at hv
    refine ⟨u+2*v, u+v, ?_, ?_⟩
    · calc
        b = 3*B' + 4*V' := by dsimp [B', V']; ring
        _ = (u+2*v)^2+2*(u+v)^2+4*(u+2*v)*(u+v) := by rw [hb,hv]; ring
    · calc
        (V : ℤ) = 2*B' + 3*V' := by dsimp [B', V']; ring
        _ = (u+2*v)^2+2*(u+v)^2+2*(u+2*v)*(u+v) := by rw [hb,hv]; ring

private lemma nat_witness {a : ℕ} {x y z : ℤ}
    (hx : 2*(a : ℤ)^2 < x) (hxy : x < y) (hy : y < 2*((a : ℤ)+1)^2)
    (hsq : 2*(a : ℤ)^2*x*y = z^2) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2 := by
  have hxp : 0 < x := by nlinarith only [hx, sq_nonneg (a : ℤ)]
  have hyp : 0 < y := hxp.trans hxy
  have cx : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hxp.le
  have cy : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hyp.le
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show 2*(a : ℤ)^2 < (x.natAbs : ℤ) by rwa [cx])
  · exact_mod_cast (show (x.natAbs : ℤ) < (y.natAbs : ℤ) by rwa [cx,cy])
  · exact_mod_cast (show (y.natAbs : ℤ) < 2*((a : ℤ)+1)^2 by rwa [cy])
  · simpa [Int.natAbs_mul, Int.natAbs_pow]
      using congrArg Int.natAbs hsq

private lemma assemble {a : ℕ} {u v d q S : ℤ} (hd : 0 < d) (hq : 0 < q)
    (sum : u^2 + 2*v^2 = S) (diff : (u^2 - 2*v^2)^2 = d^2)
    (lower : 4*(a : ℤ)^2 < q*(S-d)) (upper : q*(S+d) < 4*((a : ℤ)+1)^2) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ diff with diff | diff
  · have lo : S-d = 2*(2*v^2) := by linarith only [sum, diff]
    have hi : S+d = 2*u^2 := by linarith only [sum, diff]
    have lt := mul_pos hq hd
    rw [lo] at lower
    rw [hi] at upper
    apply nat_witness (x := q*(2*v^2)) (y := q*u^2) (z := 2*(a : ℤ)*q*u*v)
    · linarith only [lower]
    · nlinarith only [lt, congrArg (q*·) diff]
    · linarith only [upper]
    · ring
  · have lo : S-d = 2*u^2 := by linarith only [sum, diff]
    have hi : S+d = 2*(2*v^2) := by linarith only [sum, diff]
    have lt := mul_pos hq hd
    rw [lo] at lower
    rw [hi] at upper
    apply nat_witness (x := q*u^2) (y := q*(2*v^2)) (z := 2*(a : ℤ)*q*u*v)
    · linarith only [lower]
    · nlinarith only [lt, congrArg (q*·) diff]
    · linarith only [upper]
    · ring

private lemma window {a : ℕ} {M q T S D W : ℤ} (hM : 0 < M) (hS : 0 ≤ S-D) (hD : 0 ≤ D)
    (hW : W = 2*(a : ℤ)+1) {e : ℤ}
    (qlo : T-e ≤ M*q) (qhi : M*q ≤ T+e)
    (baseLo : M*(W-1)^2 < (T-e)*(S-D))
    (baseHi : (T+e)*(S+D) < M*(W+1)^2) :
    4*(a : ℤ)^2 < q*(S-D) ∧ q*(S+D) < 4*((a : ℤ)+1)^2 := by
  constructor
  · apply (mul_lt_mul_iff_right₀ hM).mp
    calc
      M * (4*(a : ℤ)^2) = M*(W-1)^2 := by rw [hW]; ring
      _ < (T-e)*(S-D) := baseLo
      _ ≤ (M*q)*(S-D) := mul_le_mul_of_nonneg_right qlo hS
      _ = M*(q*(S-D)) := by ring
  · apply (mul_lt_mul_iff_right₀ hM).mp
    calc
      M * (q*(S+D)) = (M*q)*(S+D) := by ring
      _ ≤ (T+e)*(S+D) := mul_le_mul_of_nonneg_right qhi (by omega)
      _ < M*(W+1)^2 := baseHi
      _ = M*(4*((a : ℤ)+1)^2) := by rw [hW]; ring

private lemma close_mul_98 (T e : ℤ) (h : (T+e)%98 ≤ 2*e) :
    ∃ q : ℤ, T-e ≤ 98*q ∧ 98*q ≤ T+e := by
  use (T+e)/98
  omega

private lemma close_mul_1922 (T e : ℤ) (h : (T+e)%1922 ≤ 2*e) :
    ∃ q : ℤ, T-e ≤ 1922*q ∧ 1922*q ≤ T+e := by
  use (T+e)/1922
  omega

/-- Pell orbits of absolute norm seven and thirty-one yield square-product triples. -/
private theorem witnesses_of_covered {a b : ℕ} (ha : 3 ≤ a) (h : 8*a*(a+1)+1=b^2)
    (residue : let W : ℤ := 2*(a : ℤ)+1
      let bZ : ℤ := b
      (10*W+bZ+13)%98 ≤ 26 ∨ (10*W-bZ+11)%98 ≤ 22 ∨
        (50*W+17*bZ+58)%1922 ≤ 116 ∨ (50*W-17*bZ+40)%1922 ≤ 80) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2 := by
  let W : ℤ := 2*(a : ℤ)+1
  let B : ℤ := b
  have hW : W = 2*(a : ℤ)+1 := rfl
  have norm : B^2 - 2*W^2 = -1 := by
    have eq : 8*(a : ℤ)*((a : ℤ)+1)+1 = (b : ℤ)^2 := by exact_mod_cast h
    dsimp [B, W]
    nlinarith only [eq]
  have Wlarge : 7 ≤ W := by dsimp [W]; omega
  have Bnonneg : 0 ≤ B := by dsimp [B]; omega
  have WB : 7*W ≤ 5*B := by
    by_contra! wrong
    have p := mul_nonneg (show 0 ≤ 7*W-5*B by omega) (show 0 ≤ 7*W+5*B by omega)
    have w := mul_nonneg (show 0 ≤ W-7 by omega) (show 0 ≤ W+7 by omega)
    nlinarith only [p, w, norm]
  have BW : 2*B ≤ 3*W := by
    by_contra! wrong
    have p := mul_nonneg (show 0 ≤ 2*B-3*W by omega) (show 0 ≤ 2*B+3*W by omega)
    nlinarith only [p, sq_nonneg W, norm]
  let N := 2*a+1
  obtain ⟨u, v, hb, hw⟩ := pell_coord N (by dsimp [N]; omega) B (by omega)
    (by simpa [N, W] using norm)
  change W = u^2 + 2*v^2 + 2*u*v at hw
  have unit : (u^2 - 2*v^2)^2 = 1 := by
    rw [hb, hw] at norm
    linear_combination -norm
  change (10*W+B+13)%98 ≤ 26 ∨ (10*W-B+11)%98 ≤ 22 ∨
    (50*W+17*B+58)%1922 ≤ 116 ∨ (50*W-17*B+40)%1922 ≤ 80 at residue
  rcases residue with plus | minus | plus | minus
  · obtain ⟨q, qlo, qhi⟩ := close_mul_98 (10*W+B) 13 (by omega)
    have qpos : 0 < q := by omega
    have Spos : 0 ≤ 10*W-B-7 := by omega
    have eqLo : ((10*W+B)-13)*((10*W-B)-7) =
        98*(W-1)^2 + (6*B-4*W-6) := by linear_combination -norm
    have eqHi : 98*(W+1)^2 - ((10*W+B)+13)*((10*W-B)+7) =
        6*B-4*W+6 := by linear_combination norm
    have ⟨low, high⟩ := window (by norm_num : 0 < (98 : ℤ)) Spos
      (by norm_num : 0 ≤ (7 : ℤ)) hW qlo qhi (by rw [eqLo]; omega) (by omega)
    apply assemble (u := u+4*v) (v := 2*u+v) (by decide : 0 < (7 : ℤ)) qpos
      (by rw [hb, hw]; ring) ?_ low high
    linear_combination 49*unit
  · obtain ⟨q, qlo, qhi⟩ := close_mul_98 (10*W-B) 11 (by omega)
    have qpos : 0 < q := by omega
    have Spos : 0 ≤ 10*W+B-7 := by omega
    have eqLo : ((10*W-B)-11)*((10*W+B)-7) =
        98*(W-1)^2 + (16*W-4*B-20) := by linear_combination -norm
    have eqHi : 98*(W+1)^2 - ((10*W-B)+11)*((10*W+B)+7) =
        16*W-4*B+20 := by linear_combination norm
    have ⟨low, high⟩ := window (by norm_num : 0 < (98 : ℤ)) Spos
      (by norm_num : 0 ≤ (7 : ℤ)) hW qlo qhi (by rw [eqLo]; omega) (by omega)
    apply assemble (u := 3*u+2*v) (v := u+3*v) (by decide : 0 < (7 : ℤ)) qpos
      (by rw [hb, hw]; ring) ?_ low high
    linear_combination 49*unit

  · obtain ⟨q, qlo, qhi⟩ := close_mul_1922 (50*W+17*B) 58 (by omega)
    have qpos : 0 < q := by omega
    have Spos : 0 ≤ 50*W-17*B-31 := by omega
    have eqLo : ((50*W+17*B)-58)*((50*W-17*B)-31) =
        1922*(W-1)^2 + (459*B-606*W+165) := by linear_combination -289*norm
    have eqHi : 1922*(W+1)^2 - ((50*W+17*B)+58)*((50*W-17*B)+31) =
        459*B-606*W-165 := by linear_combination 289*norm
    have ⟨low, high⟩ := window (by norm_num : 0 < (1922 : ℤ)) Spos
      (by norm_num : 0 ≤ (31 : ℤ)) hW qlo qhi (by rw [eqLo]; omega) (by omega)
    apply assemble (u := u+8*v) (v := 4*u+v) (by decide : 0 < (31 : ℤ)) qpos
      (by rw [hb, hw]; ring) ?_ low high
    linear_combination 961*unit
  · obtain ⟨q, qlo, qhi⟩ := close_mul_1922 (50*W-17*B) 40 (by omega)
    have qpos : 0 < q := by omega
    have Spos : 0 ≤ 50*W+17*B-31 := by omega
    have eqLo : ((50*W-17*B)-40)*((50*W+17*B)-31) =
        1922*(W-1)^2 + (294*W-153*B-393) := by linear_combination -289*norm
    have eqHi : 1922*(W+1)^2 - ((50*W-17*B)+40)*((50*W+17*B)+31) =
        294*W-153*B+393 := by linear_combination 289*norm
    have ⟨low, high⟩ := window (by norm_num : 0 < (1922 : ℤ)) Spos
      (by norm_num : 0 ≤ (31 : ℤ)) hW qlo qhi (by rw [eqLo]; omega) (by omega)
    apply assemble (u := 7*u+6*v) (v := 3*u+7*v) (by decide : 0 < (31 : ℤ)) qpos
      (by rw [hb, hw]; ring) ?_ low high
    linear_combination 961*unit

def H1 : Prop :=
  ∃ A : ℕ, ∀ a b : ℕ, A < a → 8*a*(a+1)+1=b^2 → b%4=1 →
    (7 ∣ b) → ¬ (let W : ℤ := 2*(a : ℤ)+1
      let bZ : ℤ := b
      (10*W+bZ+13)%98 ≤ 26 ∨ (10*W-bZ+11)%98 ≤ 22 ∨
        (50*W+17*bZ+58)%1922 ≤ 116 ∨ (50*W-17*bZ+40)%1922 ≤ 80) →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2

def H2 : Prop :=
  ∃ A : ℕ, ∀ a b : ℕ, A < a → 8*a*(a+1)+1=b^2 → b%4=1 →
    (¬ 7 ∣ b) → ¬ (let W : ℤ := 2*(a : ℤ)+1
      let bZ : ℤ := b
      (10*W+bZ+13)%98 ≤ 26 ∨ (10*W-bZ+11)%98 ≤ 22 ∨
        (50*W+17*bZ+58)%1922 ≤ 116 ∨ (50*W-17*bZ+40)%1922 ≤ 80) →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y = z^2

theorem main : H1 → H2 → OMA.R_oeis_a305709_R2.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max 2 (max C D), ?_⟩
  intro a b ha eq hb
  have h2 : 2 < a := (le_max_left 2 (max C D)).trans_lt ha
  have hC' : C < a := ((le_max_left C D).trans (le_max_right 2 (max C D))).trans_lt ha
  have hD' : D < a := ((le_max_right C D).trans (le_max_right 2 (max C D))).trans_lt ha
  by_cases cover : let W : ℤ := 2*(a : ℤ)+1
      let bZ : ℤ := b
      (10*W+bZ+13)%98 ≤ 26 ∨ (10*W-bZ+11)%98 ≤ 22 ∨
        (50*W+17*bZ+58)%1922 ≤ 116 ∨ (50*W-17*bZ+40)%1922 ≤ 80
  · exact witnesses_of_covered (by omega) eq cover
  by_cases div7 : 7 ∣ b
  · exact hC a b hC' eq hb div7 cover
  · exact hD a b hD' eq hb div7 cover

end OMA.R_oeis_a305709_R2_H1_R1
