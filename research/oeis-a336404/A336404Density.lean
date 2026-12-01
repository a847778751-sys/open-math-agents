import OMAReductions.R_oeis_a336404_R1
import PrimeNumberTheoremAnd.Consequences
import PrimeGapLogCube

open Asymptotics Filter Real

namespace OMA.A336404

/-- A sequence tending to infinity with vanishing upper increments passes through
every open subinterval modulo one. The sequence may have downward jumps. -/
private theorem exists_fract_near (u : ℕ → ℝ) (hu : Tendsto u atTop atTop)
    (hstep : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, u (n + 1) - u n < δ)
    (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ |x - Int.fract (u k)| < ε := by
  let δ := min ε (1 - x)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hx')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hstep δ hδ)
  let N := max 2 N₀
  let m : ℤ := ⌈u N⌉
  let y : ℝ := (m : ℝ) + x
  have hyN : u N < y := by
    dsimp [y, m]
    linarith [Int.le_ceil (u N)]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hu.eventually_ge_atTop y)
  have hw : ∃ k : ℕ, y ≤ u (N + k) := ⟨M, hM (N + M) (by omega)⟩
  let k := Nat.find hw
  have hk : y ≤ u (N + k) := Nat.find_spec hw
  have hkpos : 0 < k := by
    by_contra! h
    have hkzero : k = 0 := by omega
    rw [hkzero, Nat.add_zero] at hk
    exact hyN.not_ge hk
  have hbefore : u (N + (k - 1)) < y :=
    lt_of_not_ge (Nat.find_min hw (show k - 1 < k by omega))
  have hstep' := hN₀ (N + (k - 1)) (by
    have hN : N₀ ≤ N := le_max_right _ _
    omega)
  rw [show N + (k - 1) + 1 = N + k by omega] at hstep'
  have hupper : u (N + k) < y + δ := by linarith
  have hm : ⌊u (N + k)⌋ = m := by
    apply Int.floor_eq_iff.mpr
    have hδ' : δ ≤ 1 - x := min_le_right _ _
    dsimp [y] at hk hupper
    exact ⟨by linarith, by linarith⟩
  refine ⟨N + k, (le_max_left 2 N₀).trans (Nat.le_add_right _ _), ?_⟩
  rw [Int.fract, hm, abs_lt]
  have hδε : δ ≤ ε := min_le_left _ _
  dsimp [y] at hk hupper
  exact ⟨by linarith, by linarith⟩

private noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

private noncomputable def primeRatio (n : ℕ) : ℝ :=
  (p n : ℝ) / (Nat.primeCounting n : ℝ)

private lemma lt_p (n : ℕ) : n < p n := by
  unfold p
  have h := Nat.add_two_le_nth_prime (n - 1)
  omega

private lemma primeCounting_p {n : ℕ} (hn : 0 < n) : Nat.primeCounting (p n) = n := by
  simpa only [p, show n - 1 + 1 = n by omega] using pi_nth_prime (n - 1)

private lemma primeCounting_bounds :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / log n ≤ 2 * (Nat.primeCounting n : ℝ) ∧
      (Nat.primeCounting n : ℝ) ≤ 2 * ((n : ℝ) / log n) := by
  have heq : ((fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) - (fun x : ℝ => x / log x))
      =o[atTop] (fun x : ℝ => x / log x) := pi_alt'
  have h := heq.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  have hd : 0 ≤ (n : ℝ) / log n := div_nonneg (by positivity) hlog.le
  simp only [Pi.sub_apply, Nat.floor_natCast, Real.norm_eq_abs, abs_of_nonneg hd] at hn
  obtain ⟨hlo, hhi⟩ := abs_le.mp hn
  exact ⟨by linarith, by linarith⟩

private lemma eventually_p_gap :
    ∀ᶠ n : ℕ in atTop,
      (p (n + 1) : ℝ) - (p n : ℝ) ≤ 4 * ((p n : ℝ) / log (p n) ^ 3) := by
  have hp : Tendsto (fun n : ℕ => (p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (lt_p n).le) tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually eventually_prime_short_interval,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  obtain ⟨r, hrprime, hpr, hbound⟩ := hn
  have hpr' : p n < r := by exact_mod_cast hpr
  have hre : p (n + 1) ≤ r := by
    by_contra! h
    have hidx : n - 1 + 1 = n := by omega
    have hh : r < Nat.nth Nat.Prime (n - 1 + 1) := by simpa [p, hidx] using h
    exact hpr'.not_ge (Nat.le_nth_of_lt_nth_succ hh hrprime)
  have hre' : (p (n + 1) : ℝ) ≤ r := by exact_mod_cast hre
  linarith

private lemma eventually_ratio_increment (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, primeRatio (n + 1) - primeRatio n < δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 primeCounting_bounds
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_p_gap, eventually_ge_atTop (max N 2),
    ht.eventually_ge_atTop (17 / δ)] with n hgap hn hlogbig
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn₂ : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hpR : (n : ℝ) ≤ p n := by exact_mod_cast (lt_p n).le
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  have hlogp' : log (n : ℝ) ≤ log (p n) := log_le_log (by linarith) hpR
  have hlogp : 0 < log (p n) := hlog.trans_le hlogp'
  have hπ : 0 < (Nat.primeCounting n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by
      have := Nat.primeCounting_eq_zero_iff.1 h
      omega)
  have hπstep : (Nat.primeCounting n : ℝ) ≤ (Nat.primeCounting (n + 1) : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.le_succ n)
  have hcountP := (hN (p n) (hnN.trans (lt_p n).le)).1
  rw [primeCounting_p (by omega)] at hcountP
  have hprimeTerm : (p n : ℝ) / log (p n) ^ 3 ≤ 2 * ((n : ℝ) / log n ^ 2) := by
    calc
      _ = ((p n : ℝ) / log (p n)) / log (p n) ^ 2 := by ring
      _ ≤ (2 * (n : ℝ)) / log (p n) ^ 2 :=
        div_le_div_of_nonneg_right hcountP (by positivity)
      _ ≤ (2 * (n : ℝ)) / log n ^ 2 := by gcongr
      _ = _ := by ring
  have hcountTerm : ((n : ℝ) / log n ^ 2) / (Nat.primeCounting n : ℝ) ≤ 2 / log n := by
    rw [div_le_iff₀ hπ]
    calc
      _ = ((n : ℝ) / log n) / log n := by ring
      _ ≤ (2 * (Nat.primeCounting n : ℝ)) / log n :=
        div_le_div_of_nonneg_right (hN n hnN).1 hlog.le
      _ = _ := by ring
  calc
    primeRatio (n + 1) - primeRatio n
        ≤ ((p (n + 1) : ℝ) - (p n : ℝ)) / (Nat.primeCounting n : ℝ) := by
      rw [primeRatio, primeRatio, sub_div]
      exact sub_le_sub_right
        (div_le_div_of_nonneg_left (by positivity) hπ hπstep) _
    _ ≤ 4 * ((p n : ℝ) / log (p n) ^ 3) / (Nat.primeCounting n : ℝ) :=
      div_le_div_of_nonneg_right hgap hπ.le
    _ ≤ 4 * (2 * ((n : ℝ) / log n ^ 2)) / (Nat.primeCounting n : ℝ) := by gcongr
    _ = 8 * (((n : ℝ) / log n ^ 2) / (Nat.primeCounting n : ℝ)) := by ring
    _ ≤ 8 * (2 / log n) := by gcongr
    _ < δ := by
      have h17 := (div_le_iff₀ hδ).mp hlogbig
      rw [← mul_div_assoc, div_lt_iff₀ hlog]
      nlinarith

private lemma indexRatio_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting n : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [primeCounting_bounds, eventually_ge_atTop (2 : ℕ),
    ht.eventually_ge_atTop (2 * b)] with n hcount hn hlogb
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  have hπ : 0 < (Nat.primeCounting n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by
      have := Nat.primeCounting_eq_zero_iff.1 h
      omega)
  have hupper := hcount.2
  rw [← mul_div_assoc] at hupper
  have hprod := (le_div_iff₀ hlog).1 hupper
  calc
    b ≤ log (n : ℝ) / 2 := by linarith
    _ ≤ (n : ℝ) / (Nat.primeCounting n : ℝ) := by
      rw [le_div_iff₀ hπ, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa [mul_comm] using hprod

private lemma primeRatio_tendsto : Tendsto primeRatio atTop atTop :=
  tendsto_atTop_mono (fun n => div_le_div_of_nonneg_right
    (by exact_mod_cast (lt_p n).le) (by positivity)) indexRatio_tendsto

/-- Once the denominator exceeds one, the integer remainder of the prime cannot vanish. -/
theorem floor_index_div_primeCounting_le_a {n : ℕ} (hc : 1 < Nat.primeCounting n) :
    ⌊(n : ℚ) / (Nat.primeCounting n : ℚ)⌋₊ ≤ OMA.S_oeis_a336404.a n := by
  have hn : 0 < n := by
    by_contra! h
    have hzero : n = 0 := by omega
    simp [hzero] at hc
  have hcp : Nat.primeCounting n < p n := by
    have hcn := Nat.monotone_primeCounting (lt_p n).le
    rw [primeCounting_p hn] at hcn
    exact hcn.trans_lt (lt_p n)
  have hmod : 1 ≤ p n % Nat.primeCounting n := by
    by_contra! h
    have hdvd : Nat.primeCounting n ∣ p n := Nat.dvd_of_mod_eq_zero (by omega)
    exact hcp.ne ((Nat.dvd_prime_two_le (Nat.prime_nth_prime (n - 1)) hc).mp hdvd)
  change ⌊(n : ℚ) / (Nat.primeCounting n : ℚ)⌋₊ ≤
    ⌊(n : ℚ) * Int.fract ((p n : ℚ) / (Nat.primeCounting n : ℚ))⌋₊
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  apply Nat.floor_mono
  calc
    (n : ℚ) / (Nat.primeCounting n : ℚ) = n * (1 / (Nat.primeCounting n : ℚ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast hmod) (by positivity)) (by positivity)

/-- Every fixed value of `a` can occur at only finitely many indices. -/
theorem tendsto_a : Tendsto OMA.S_oeis_a336404.a atTop atTop := by
  have hf : Tendsto (fun n : ℕ => ⌊(n : ℚ) / (Nat.primeCounting n : ℚ)⌋₊) atTop atTop := by
    convert (tendsto_nat_floor_atTop (α := ℝ)).comp indexRatio_tendsto using 1 with n
    funext n
    rw [Function.comp_apply, ← Int.floor_toNat, ← Int.floor_toNat]
    congr 1
    rw [← Rat.floor_cast (α := ℝ), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  apply tendsto_atTop_mono' atTop _ hf
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 1] with n hn
  exact floor_index_div_primeCounting_le_a hn

theorem density : OMA.R_oeis_a336404_R1.H2 := by
  intro x ε hx hx' hε
  obtain ⟨k, hk, hclose⟩ :=
    exists_fract_near primeRatio primeRatio_tendsto eventually_ratio_increment x ε hx hx' hε
  refine ⟨k, hk, ?_⟩
  simpa only [OMA.S_oeis_a336404.fr, Rat.cast_fract, Rat.cast_div, Rat.cast_natCast,
    primeRatio, p] using hclose

end OMA.A336404

theorem OMA.solution : OMA.R_oeis_a336404_R1.H2 := OMA.A336404.density
