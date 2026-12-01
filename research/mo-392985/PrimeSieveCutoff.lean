import Mathlib

/-!
# Cutoff parameters for the uniform prime-pair sieve
-/

namespace PrimeRemainderDescents

open Filter
open scoped Topology

private theorem sieve_cutoff_at {x : ℕ} (hx : 2 ≤ x)
    (hlarge : 64 * Real.log 2 ≤ Real.log x) :
    ∃ n z : ℕ, 2 ≤ n ∧ 1 ≤ z ∧ n^2 ≤ z ∧
      (16 * ((x : ℝ) + 1) / (Real.log (((n / 2 : ℕ) : ℝ) + 1))^2 +
          ((((z : ℝ)^2 + 1)^4 + (z : ℝ) + 1))) ≤
        131360 * (x : ℝ) / (Real.log (x : ℝ))^2 := by
  let X := Real.log (x : ℝ)
  let a := Real.exp (X / 32)
  let n := ⌊a⌋₊
  let z := n^2
  let y : ℝ := ((n / 2 : ℕ) : ℝ) + 1
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hxreal : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hXpos : 0 < X := Real.log_pos (by linarith)
  have ha : 0 < a := Real.exp_pos _
  have hy : 0 < y := by dsimp [y]; positivity
  have hn : 2 ≤ n := by
    apply (Nat.le_floor_iff ha.le).2
    change (2 : ℝ) ≤ Real.exp (X / 32)
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    apply Real.exp_le_exp.mpr
    change 64 * Real.log 2 ≤ X at hlarge
    linarith
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hz₁ : 1 ≤ z := one_le_pow₀ (by omega : 1 ≤ n)
  refine ⟨n, z, hn, hz₁, le_rfl, ?_⟩
  have hnUp : (n : ℝ) ≤ a := Nat.floor_le ha.le
  have hnLo : a < (n : ℝ) + 1 := Nat.lt_floor_add_one a
  have hhalf : (n : ℝ) + 1 ≤ 2 * y := by
    have hnat : n + 1 ≤ 2 * (n / 2 + 1) := by omega
    change (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1)
    exact_mod_cast hnat
  have hlogy := Real.log_le_log (show 0 < a / 2 by positivity)
    (show a / 2 ≤ y by linarith)
  rw [Real.log_div ha.ne' (by norm_num)] at hlogy
  change Real.log (Real.exp (X / 32)) - Real.log 2 ≤ Real.log y at hlogy
  rw [Real.log_exp] at hlogy
  have hL : X / 64 ≤ Real.log y := by
    change 64 * Real.log 2 ≤ X at hlarge
    linarith
  have hmain : 16 * ((x : ℝ) + 1) / (Real.log y)^2 ≤
      131072 * (x : ℝ) / X^2 := by
    calc
      _ ≤ 16 * (2 * (x : ℝ)) / (Real.log y)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith
      _ ≤ 16 * (2 * (x : ℝ)) / (X / 64)^2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hL _
      _ = _ := by ring
  have hz : (z : ℝ) = (n : ℝ)^2 := Nat.cast_pow _ _
  have hn16 : (n : ℝ)^16 ≤ Real.exp (X / 2) := by
    calc
      _ ≤ a^16 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnUp _
      _ = _ := by
        change Real.exp (X / 32)^16 = Real.exp (X / 2)
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        ring
  have hpoly : (((z : ℝ)^2 + 1)^4 + (z : ℝ) + 1) ≤ 18 * Real.exp (X / 2) := by
    rw [hz, show ((n : ℝ)^2)^2 = (n : ℝ)^4 by ring]
    have hn4 : 1 ≤ (n : ℝ)^4 := one_le_pow₀ hn₁
    have hn216 : (n : ℝ)^2 ≤ (n : ℝ)^16 := pow_le_pow_right₀ hn₁ (by decide)
    have hn116 : 1 ≤ (n : ℝ)^16 := one_le_pow₀ hn₁
    calc
      _ ≤ (2 * (n : ℝ)^4)^4 + (n : ℝ)^16 + (n : ℝ)^16 := by
        exact add_le_add (add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) hn216) hn116
      _ = 18 * (n : ℝ)^16 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn16 (by norm_num)
  have hlogSq : X^2 ≤ 16 * Real.exp (X / 2) := by
    have h := Real.add_one_le_exp (X / 4)
    calc
      _ = 16 * (X / 4)^2 := by ring
      _ ≤ 16 * (Real.exp (X / 4))^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 2
        norm_num
        ring
  have hExpSq : (Real.exp (X / 2))^2 = x := by
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 2 * (X / 2) = X by ring]
    exact Real.exp_log hxpos
  have herror : 18 * Real.exp (X / 2) ≤ 288 * (x : ℝ) / X^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hXpos)).mpr
    calc
      _ ≤ (18 * Real.exp (X / 2)) * (16 * Real.exp (X / 2)) :=
        mul_le_mul_of_nonneg_left hlogSq (by positivity)
      _ = 288 * (Real.exp (X / 2))^2 := by ring
      _ = _ := by rw [hExpSq]
  change 16 * ((x : ℝ) + 1) / (Real.log y)^2 +
    (((z : ℝ)^2 + 1)^4 + (z : ℝ) + 1) ≤ 131360 * (x : ℝ) / X^2
  calc
    _ ≤ 131072 * (x : ℝ) / X^2 + 288 * (x : ℝ) / X^2 :=
      add_le_add hmain (hpoly.trans herror)
    _ = _ := by ring

/-- A cutoff whose main term and elementary sieve error are both bounded by
a constant times x divided by the square of its logarithm. -/
theorem chooseSieveCutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∃ n z : ℕ, 2 ≤ n ∧ 1 ≤ z ∧ n^2 ≤ z ∧
      (16 * ((x : ℝ) + 1) / (Real.log (((n / 2 : ℕ) : ℝ) + 1))^2 +
          ((((z : ℝ)^2 + 1)^4 + (z : ℝ) + 1))) ≤
        C * (x : ℝ) / (Real.log (x : ℝ))^2 := by
  refine ⟨131360, by norm_num, ?_⟩
  have hlog : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually (eventually_ge_atTop (64 * Real.log 2))]
    with x hx hlarge
  exact sieve_cutoff_at hx hlarge

end PrimeRemainderDescents
