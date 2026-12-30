import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Radial.Evolution.RadialWeakAmplitudeEndpoint
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentDifference
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

/-! Physical amplitudes and kick tangent comparison at a limiting centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (AmpCore lower_X xNorm_add_le)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open QG.Scalar.Geometry.Dirichlet (radial_amplitude_of_energy_limit x_sub)
open private coordinates_dist_le from QG.Scalar.Fields.Reconstruction.ReadingOrbit
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

set_option autoImplicit false

/-- Uniform amplitude bounds at the unit entry give a physical amplitude
representative of the smooth limiting centre. -/
theorem orbit_limit_core {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp} {u : Amp}
    (hy : FittedCentre c L y)
    (hb : BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)))
    (hu : SmoothEnergy u) (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0)) :
    AmpCore c u := by
  have hCoordinates : Tendsto (fun n => coordinates 0 (y n)) atTop (𝓝 (coordinates 0 u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    exact (coordinates_dist_le (hy.smooth n 0) (hu 0)).trans
      (lower_X (n := 0) (by decide) (x_sub (hy.smooth n 2) (hu 2))).2
  have hInput := orbit_bounded_input hb
  obtain ⟨M, _, hMoment⟩ := orbit_moment_bounds hInput 0
  have hAmplitude (n : ℕ) : Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ M :=
    ⟨hy.valid n, (bare_norm_le_weighted (hy.valid n) 0 (hInput.weighted n 0)).trans (hMoment n)⟩
  exact ⟨hu, (radial_amplitude_of_energy_limit c (fun n => hy.smooth n 0) (hu 0)
    hCoordinates hAmplitude).1⟩

/-- Comparing at the same scale, moving centres and probes can be replaced
by their limits in the order-two and physical amplitude norms. -/
theorem orbit_kick_limit {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y : ℕ → Amp} {u : Amp} (hy : FittedCentre c L y) (hu : AmpCore c u)
    (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0))
    {v : ℕ → Amp} {g : Amp} (hv : ∀ n, Amplitude (v n)) (hg : Amplitude g)
    (hvg : Tendsto (fun n => normAmp (v n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp ((kickTangent A (hl n) (toAmp c (y n))).direct (v n) -
      (kickTangent A (hl n) (toAmp c u)).direct g)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hBound⟩ := kick_tangent_bound A
  obtain ⟨D, _, hDifference⟩ := kick_tangent_difference A
  let Y (n : ℕ) := kickTangent A (hl n) (toAmp c (y n))
  let Z (n : ℕ) := kickTangent A (hl n) (toAmp c u)
  let K (n : ℕ) := 1 + C * (xNorm 2 (y n - u) + xNorm 2 u)
  have hK : Tendsto K atTop (𝓝 (1 + C * xNorm 2 u)) := by
    simpa only [zero_add] using ((h.add_const (xNorm 2 u)).const_mul C).const_add 1
  have hUpper : Tendsto (fun n => K n * normAmp (v n - g) +
      D * xNorm 2 (y n - u) * normAmp g) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using (hK.mul hvg).add ((h.const_mul D).mul_const _)
  change Tendsto (fun n => normAmp ((Y n).direct (v n) - (Z n).direct g)) atTop (𝓝 0)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hUpper
  have hSize : xNorm 2 (y n) ≤ xNorm 2 (y n - u) + xNorm 2 u := by
    simpa only [sub_add_cancel] using xNorm_add_le (x_sub (hy.smooth n 2) (hu.1 2)) (hu.1 2)
  have hProbe : normAmp ((Y n).direct (v n) - (Y n).direct g) ≤ K n * normAmp (v n - g) := by
    rw [← normCongr (mapSub (Y n).continuous.1 (hv n) hg)]
    have hLocal := ((hBound (hl n) (hy.smooth n 2) (hy.valid n)).1.2 _ (amplitude_sub (hv n) hg)).1
    exact hLocal.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSize hC)) (Real.sqrt_nonneg _))
  have hCentre : normAmp ((Y n).direct g - (Z n).direct g) ≤
      D * xNorm 2 (y n - u) * normAmp g :=
    hDifference (hl n) (hy.smooth n 2) (hu.1 2) (hy.valid n) hu.2 hg
  have hYv := mapValid (Y n).continuous.1 (hv n)
  have hYg := mapValid (Y n).continuous.1 hg
  have hZg := mapValid (Z n).continuous.1 hg
  calc
    _ = normAmp (((Y n).direct (v n) - (Y n).direct g) + ((Y n).direct g - (Z n).direct g)) :=
      congrArg normAmp (sub_add_sub_cancel _ _ _).symm
    _ ≤ _ := (norm_add_le_amp (amplitude_sub hYv hYg) (amplitude_sub hYg hZg)).trans
      (add_le_add hProbe hCentre)

end QG.Scalar.Dynamics.Einstein
