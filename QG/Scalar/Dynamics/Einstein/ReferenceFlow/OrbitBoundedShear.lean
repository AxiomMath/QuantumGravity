import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo

/-! Broad-entry bounds for the physical shear and its inverse at unit strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (legEnergy)
open private opening_shear_drift_interval from QG.Scalar.Dynamics.Einstein.Opening.OpeningShearIntervals
open private broad_energy_amplitude from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadShearIntervals
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The physical shear preserves the weighted and thin-interval bounds
of a bounded broad entry. -/
theorem orbit_bounded_shear {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) :
    BroadEntry c L (fun _ => 1) (fun n => scaleKickCentre A (L n) (x n)) := by
  have hCentre : (fun n => scaleKickCentre A (L n) (x n)) =
      (fun n => responseLargeKickCenterLabel A (hl n) (x n)) := by
    funext n
    rw [scaleKickCentre, dite_eq_left (hl n)]
  rw [hCentre]
  have hValid (n : ℕ) :=
    newtonFittedCenter_amplitudes A (hl n) (hx.input.valid n) (hx.input.weighted n)
  refine ⟨⟨fun n => (hValid n).1, fun n => (hValid n).2.2.1, ?_⟩, ?_⟩
  · intro m
    obtain ⟨D, hD, hLow⟩ := hx.input.size m
    obtain ⟨E, _, hHigh⟩ := hx.input.size (m + 2)
    obtain ⟨K, hK, hWeighted⟩ := newtonFittedCenter_weighted A m
    refine ⟨D + K * E ^ 2, by positivity, ?_⟩
    filter_upwards [hLow, hHigh] with n hnLow hnHigh
    simp only [abs_one, mul_one] at hnLow hnHigh ⊢
    exact (hWeighted (hl n) (hx.input.valid n) (hx.input.weighted n m)
      (hx.input.weighted n (m + 2))).2.trans
      (add_le_add hnLow (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnHigh 2) hK))
  · obtain ⟨D, hD, hWeight⟩ := hx.input.size 1
    obtain ⟨K, hK, hInterval⟩ := hx.intervals
    obtain ⟨C, hC, hDrift⟩ := opening_shear_drift_interval A
    refine ⟨K + C * D ^ 2, by positivity, ?_⟩
    filter_upwards [hL.eventually (opening_interval_volume c), hL.eventually_ge_atTop 1,
      hWeight, hInterval] with n hVol hOne hWeight hIncident
    intro lo hi hlo hOrder hHi hWidth
    let S := (legEnergy c) ⁻¹' Icc lo hi
    let f := x n
    let q := (L n)⁻¹ • (dilationFrame (hl n)).symm
      ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar))
    let y := toEnergy c (responseLargeKickCenterLabel A (hl n) f)
    change normAmp (S.indicator y) ≤ _
    have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
    have hEven (k : Space3) : k ∈ S ↔ -k ∈ S := by simp [S, legEnergy, norm_neg]
    have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    have hBound : ∃ R, ∀ k ∈ S, ‖k‖ ≤ R := by
      refine ⟨hi * c.mass / c.hbar, fun k hk => ?_⟩
      have h := (div_le_iff₀ hm).mp (show c.hbar * ‖k‖ / c.mass ≤ hi from hk.2)
      exact (le_div_iff₀ c.quantum).mpr (by simpa only [mul_comm ‖k‖] using h)
    obtain ⟨hFin, hSmall⟩ := hVol lo hi hlo hOrder hHi hWidth
    obtain ⟨hq, hqNorm⟩ := hDrift (hl n) (hx.input.valid n) (hx.input.weighted n 1)
      hS hFin hEven hBound
    change Amplitude (S.indicator (toEnergy c (configuration q))) at hq
    change normAmp (S.indicator (toEnergy c (configuration q))) ≤ _ at hqNorm
    have hy : S.indicator y =ᵐ[volume]
        S.indicator (toEnergy c f) + S.indicator (toEnergy c (configuration q)) := by
      filter_upwards [config_smul (L n)⁻¹ ((dilationFrame (hl n)).symm
        ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar)))] with k hk
      by_cases hkS : k ∈ S
      · simp only [indicator_of_mem hkS, y, toEnergy, weightedAmp, responseLargeKickCenterLabel,
          Pi.add_apply, smul_add, q, hk, Complex.ofReal_inv]
      · simp only [indicator_of_notMem hkS, Pi.add_apply, add_zero]
    have hf := amplitude_indicator (broad_energy_amplitude c (hx.input.valid n)
      (hx.input.weighted n 1)) hS
    have hRoot : Real.sqrt (volume.real S) ≤ L n ^ (-1/200 : ℝ) := by
      refine (Real.sqrt_le_sqrt hSmall).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hl n).le]
      exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
    have hD₁ : normAmp (weightAmp (labelWeight 1) f) ≤ D := by
      simpa only [abs_one, mul_one] using hWeight
    calc
      _ ≤ K * L n ^ (-1/200 : ℝ) +
          C * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f) ^ 2 := by
        rw [normAmp_congr hy]
        exact (normAmp_add_bound hf hq).trans (add_le_add (hIncident lo hi hlo hOrder hHi hWidth) hqNorm)
      _ ≤ K * L n ^ (-1/200 : ℝ) + C * L n ^ (-1/200 : ℝ) * D ^ 2 := by
        apply add_le_add le_rfl
        exact mul_le_mul (mul_le_mul_of_nonneg_left hRoot hC)
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hD₁ 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring

/-- Subtracting the fitted drift preserves the bounded broad-entry data. -/
theorem orbit_bounded_undo {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) :
    BroadEntry c L (fun _ => 1) (fun n => responseUndo A (L n) (x n)) :=
  hx.sub ((orbit_bounded_shear A hL hl hx).sub hx)

end QG.Scalar.Dynamics.Einstein
