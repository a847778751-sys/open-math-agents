import PrimeNumberTheoremAnd.MediumPNT

open Asymptotics Filter Real Set
open scoped Chebyshev

namespace OMA.A336404

private lemma expLogError_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => x * exp (-c * log x ^ ((1 : ℝ) / 10))) =o[atTop]
      (fun x : ℝ => x / log x ^ 3) := by
  have hlim : Tendsto (fun x : ℝ => log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-30)).comp_tendsto hlim
  have hmul := (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO h
  refine hmul.congr' EventuallyEq.rfl ?_
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  change x * (log x ^ ((1 : ℝ) / 10)) ^ (-30 : ℝ) = x / log x ^ 3
  rw [← rpow_mul hx.le, show (1 : ℝ) / 10 * (-30) = -3 by norm_num,
    rpow_neg hx.le, rpow_ofNat]
  exact (div_eq_mul_inv ..).symm

private lemma sqrt_isLittleO_logCube :
    (fun x : ℝ => sqrt x) =o[atTop] (fun x : ℝ => x / log x ^ 3) := by
  have h := isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ) / 2) 3 (by norm_num)
  have hmul := (isBigO_refl (fun x : ℝ => sqrt x / log x ^ 3) atTop).mul_isLittleO h
  refine hmul.congr' ?_ ?_
  · filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with x hx
    rw [rpow_ofNat, div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← sqrt_eq_rpow, div_mul_eq_mul_div, mul_self_sqrt hx]

private lemma thetaError_isLittleO :
    (θ - id) =o[atTop] (fun x : ℝ => x / log x ^ 3) := by
  obtain ⟨c, hc, h⟩ := MediumPNT
  have hψ := h.trans_isLittleO (expLogError_isLittleO hc)
  have hdiff := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO_logCube
  refine (hψ.sub hdiff).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp only [Pi.sub_apply, id_eq]
  ring

private lemma exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : θ x < θ y) : ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  classical
  by_contra! h
  suffices heq : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime by
    exact hθ.ne (by rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, heq])
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp, hpx⟩, hprime⟩
    exact ⟨⟨hp, hpx.trans (Nat.floor_mono hxy)⟩, hprime⟩
  · rintro ⟨⟨hp, hpy⟩, hprime⟩
    have hpy' : (p : ℝ) ≤ y := (Nat.cast_le.mpr hpy).trans (Nat.floor_le (hx.trans hxy))
    have hpx : (p : ℝ) ≤ x := le_of_not_gt (fun hxp => (h p hprime hxp).not_ge hpy')
    exact ⟨⟨hp, Nat.le_floor hpx⟩, hprime⟩

/-- Eventually every interval of length `4x/(log x)^3` contains a prime above its left endpoint. -/
theorem eventually_prime_short_interval : ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 4 * (x / log x ^ 3) := by
  have herror := thetaError_isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 herror
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 2] with x hx hxpos hxlog
  let d := x / log x ^ 3
  let y := x + 4 * d
  have hlog : 0 < log x := by linarith
  have hd : 0 < d := div_pos hxpos (pow_pos hlog _)
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hy2x : y ≤ 2 * x := by
    have hpow : (4 : ℝ) ≤ log x ^ 3 := by
      calc
        (4 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ log x ^ 3 := pow_le_pow_left₀ (by norm_num) hxlog _
    dsimp [y, d]
    have : 4 * (x / log x ^ 3) ≤ x := by
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos hlog _)]
      nlinarith
    linarith
  have hylog := log_le_log hxpos hxy
  have hyerr : y / log y ^ 3 ≤ 2 * d := by
    dsimp [d]
    calc
      y / log y ^ 3 ≤ y / log x ^ 3 := by gcongr
      _ ≤ 2 * x / log x ^ 3 := by gcongr
      _ = 2 * (x / log x ^ 3) := by ring
  have hxc := hM x hx
  have hyc := hM y (hx.trans hxy)
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, one_mul] at hxc hyc
  rw [abs_of_pos hd] at hxc
  rw [abs_of_nonneg (div_nonneg (hxpos.le.trans hxy)
    (pow_nonneg (hlog.le.trans hylog) 3))] at hyc
  have hθ : θ x < θ y := by
    have hupper := (abs_le.mp hxc).2
    have hlower := (abs_le.mp hyc).1
    dsimp [y] at *
    linarith
  exact exists_prime_of_theta_lt hxpos.le hxy hθ

end OMA.A336404
