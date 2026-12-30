import QG.Scalar.Fields.Newton.Profiles.NewtonPulsePower
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseOutside
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExcluded
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut

/-! The radial pulse difference and its fitted energy graph at a moving
broad centre. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open private orbit_lab_moment from QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The pulse fixes the column that avoids the radial windows. A second
free-energy moment then controls the fitted first graph of the difference. -/
theorem high_pulse_graph {c : Constants} {σ : Comparison completedHilbert}
    {pack : Packets (before c σ)} {collision : CollisionData} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack collision F)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (hI : BroadIntervals c R₀.d.windows L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := R₀.pulse.apply u - u
      ‖d‖ ≤ (L n^k)⁻¹ * D n ∧
        ∃ t, Graph (R₀.upper.fit.flat.mult fun p => (p.1:ℂ)) d t ∧
          ‖t‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨A, hA, hPower⟩ := newton_pulse_power R₀
  obtain ⟨C, hC, hMoment⟩ := orbit_lab_moment completedSectors rfl hL hy h 2
  let p : ℕ := 2*k+3
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  filter_upwards [hL.eventually_ge_atTop 2, hL.eventually_ge_atTop (2*A*C),
    hy.excluded hL hI h 0 hp, hMoment, h.1] with n hLarge hCost hExcluded hSecond hInput
  intro u d
  let l := L n
  have hl : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hLarge
  have hl₀ := zero_lt_one.trans_le hl
  have hD := (norm_nonneg (v n)).trans hInput.2.2
  obtain ⟨b, hb, hSupport⟩ := hExcluded
  change (before c σ).H.E at b
  have hb' : ‖u-b‖ ≤ (l^p)⁻¹ * D n := by
    change ‖u-b‖ ≤ l^(-(p : ℝ))*D n at hb
    rwa [Real.rpow_neg hl₀.le, Real.rpow_natCast] at hb
  have hFixed : R₀.pulse.apply b = b := by
    apply rareReturn_outgoing_pulse_fixes_off_windows R₀.pulse
    intro m
    filter_upwards [hSupport m] with w hw hWindow
    by_contra hNonzero
    exact hw hNonzero (Or.inl hWindow)
  have hTail : ‖d‖ ≤ 2 * ((l^p)⁻¹ * D n) := by
    change ‖R₀.pulse.apply u-u‖ ≤ _
    have hDiff : R₀.pulse.apply u-u = R₀.pulse.apply (u-b)-(u-b) := by
      rw [map_sub, hFixed]
      abel
    rw [hDiff]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, ← two_mul]
    exact mul_le_mul_of_nonneg_left hb' (by norm_num)
  have hNorm : ‖d‖ ≤ (l^k)⁻¹ * D n := calc
    _ ≤ 2 * ((l^p)⁻¹ * D n) := hTail
    _ ≤ l * ((l^p)⁻¹ * D n) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = (l^(2*k+2))⁻¹ * D n := by
      rw [show p = (2*k+2)+1 by rfl, pow_succ, mul_inv_rev]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hl (by omega))) hD
  obtain ⟨z, hz, hzNorm⟩ := hSecond
  obtain ⟨t, ht, htNorm⟩ := hPower hz
  have hSquared : ‖t‖^2 ≤ ((l^k)⁻¹ * D n)^2 := calc
    _ ≤ A * ‖d‖ * ‖z‖ := htNorm
    _ ≤ A * (2 * ((l^p)⁻¹ * D n)) * (C * D n * l^2) := by
      gcongr
    _ = (2*A*C) * ((l^p)⁻¹ * l^2 * (D n)^2) := by ring
    _ ≤ l * ((l^p)⁻¹ * l^2 * (D n)^2) :=
      mul_le_mul_of_nonneg_right hCost (by positivity)
    _ = _ := by
      rw [show p = k*2+3 by dsimp [p]; omega, pow_add, pow_mul]
      field_simp
  exact ⟨hNorm, t, newton_pulse_outside R₀ u t ht, le_of_sq_le_sq hSquared (by positivity)⟩

end QG.Scalar.Fields
