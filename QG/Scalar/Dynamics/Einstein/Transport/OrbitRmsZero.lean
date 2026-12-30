import QG.Scalar.Dynamics.Einstein.Transport.VanishingReadings

/-! Recovering a vanishing centre by pairing the physical energy graphs. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral
open private VanishingGraph.energy from QG.Scalar.Dynamics.Einstein.Transport.VanishingReadings

set_option autoImplicit false

/-- RMS about a squared centre on a nearby unit column detects a vanishing energy graph. -/
theorem orbit_rms_zero {H : Hilbert} {E : Spectrum H} {L b : ℕ → ℝ} {u v : ℕ → H.E}
    (hL : Tendsto L atTop atTop) (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1)
    (hClose : Tendsto (fun n => ‖u n - v n‖) atTop (𝓝 0)) (h : VanishingGraph E L u)
    (hRms : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, rms E (v n) (L n * b n^2) (L n * ε)) :
    Tendsto b atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε^2 / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [VanishingGraph.energy h hu hL δ hδ, hRms δ hδ, hL.eventually_gt_atTop (0 : ℝ),
    hClose.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with n hEnergy hRmsN hPos hNear
  obtain ⟨w, hw, hwNorm⟩ := hEnergy
  obtain ⟨z, hz, hzNorm⟩ := hRmsN
  have hOverlap : (1/2 : ℝ) ≤ ‖⟪u n,v n⟫_ℂ‖ := by
    have hDiff : ‖⟪u n - v n,v n⟫_ℂ‖ ≤ ‖u n - v n‖ := by
      simpa only [hv n, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (u n - v n) (v n)
    have hSelf : (⟪v n,v n⟫_ℂ).re = 1 := calc
      _ = ‖v n‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v n)
      _ = 1 := by rw [hv n, one_pow]
    have hRe := (Complex.abs_re_le_norm _).trans hDiff
    rw [inner_sub_left, Complex.sub_re, hSelf] at hRe
    have hLower := (neg_le_abs ((⟪u n,v n⟫_ℂ).re - 1)).trans hRe
    linarith only [hLower, hNear, Complex.re_le_norm ⟪u n,v n⟫_ℂ]
  let a := L n * b n^2
  have ha : 0 ≤ a := mul_nonneg hPos.le (sq_nonneg _)
  have hPair : ⟪u n,a • v n⟫_ℂ = ⟪w,v n⟫_ℂ - ⟪u n,z - a • v n⟫_ℂ := by
    rw [symmetricPair (symmetricOfSelfAdjoint (E.real id measurable_id)) hw hz,
      inner_sub_right, sub_sub_cancel]
  have hBound : a / 2 < L n * (2 * δ) := calc
    _ ≤ a * ‖⟪u n,v n⟫_ℂ‖ := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hOverlap ha
    _ = ‖⟪u n,a • v n⟫_ℂ‖ := by
      rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ha]
    _ ≤ ‖w‖ + ‖z - a • v n‖ := by
      rw [hPair]
      exact (norm_sub_le _ _).trans (by
        simpa only [hu n, hv n, mul_one, one_mul] using
          add_le_add (norm_inner_le_norm (𝕜 := ℂ) w (v n))
            (norm_inner_le_norm (𝕜 := ℂ) (u n) (z - a • v n)))
    _ < L n * δ + L n * δ := add_lt_add_of_le_of_lt hwNorm hzNorm
    _ = L n * (2 * δ) := by ring
  have hSquare : b n^2 / 2 < 2 * δ := by
    have hScaled : L n * (b n^2 / 2) < L n * (2 * δ) := by
      simpa only [a, mul_div_assoc] using hBound
    exact lt_of_mul_lt_mul_left hScaled hPos.le
  rw [Real.dist_eq, sub_zero]
  by_contra! hLarge
  have hLargeSquare := pow_le_pow_left₀ hε.le hLarge 2
  rw [sq_abs] at hLargeSquare
  dsimp only [δ] at hSquare
  linarith only [hSquare, hLargeSquare]

end QG.Scalar.Dynamics.Einstein
