import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealShear
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneRemoval

/-! The selected normalized drift represents the polarized shear integral. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.BH.RegularFlow (pair_congr_left)
open QG.Scalar.Integration (selectedCutCenter_ae_responseLargeKickCenter)
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private pulseShear_plane_smul from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealShearDensity

set_option autoImplicit false

variable {c : Constants} {L : ℝ} {f g : Amp}

/-- The increment of the actual scaled kick center gives the polarization of
the comoving cubic primitive with the laboratory cutoff. -/
theorem orbit_drift_pair (A : Shear c) (hL : 0 < L) (hf : Amplitude f) (hg : Amplitude g) :
    2 * c.hbar * (pairAmp (scaleKickCentre A L f - f) g).im =
      pulsePolar (pulsePlaneIntegral (rareShearFilter A.cut L) (pulseShearVertex c)) f g := by
  have hLab : dilate L (L • f) = pulseLab L f := dilate_smul_amp L (L : ℂ) f
  have hIdeal : idealImpulseDrift A (pulseLab L f) 0 =
      configuration ((A.form (shift (pulseLab L f))).drift (-1 / c.hbar)) := by
    simp [idealImpulseDrift, WickForm.drift, WickForm.translated]
  have hCentre := (selectedCutCenter_ae_responseLargeKickCenter A hL f).symm
  rw [selectedCutCenter_eq_add_drift A hL f, hLab, ← hIdeal] at hCentre
  have hDrift : scaleKickCentre A L f - f =ᵐ[volume]
      L⁻¹ • dilate L⁻¹ (idealImpulseDrift A (pulseLab L f) 0) := by
    simpa only [scaleKickCentre, dite_eq_left hL, add_sub_cancel_left] using
      hCentre.sub (EventuallyEq.rfl (f := f))
  have hPrimitive (u : Amp) : pulseShearPrimitive c A.cut L u =
      pulsePlaneIntegral (rareShearFilter A.cut L) (pulseShearVertex c) u := by
    simp only [pulseShearPrimitive, pulseShearDensity, pulsePlaneIntegral, rareShearFilter,
      pulseShear_plane_smul, pulseShearVertex]
  rw [pair_congr_left hDrift g]
  simpa only [pulsePolar, hPrimitive] using pulseShearPrimitive_polarization A hL hf hg

/-- For a fixed annular input, the cutoff error tends to zero uniformly
over annular probes of bounded amplitude norm. -/
theorem orbit_drift_removal (A : Shear c) (hf : Annular f) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ L, 0 < L → 0 ≤ ε L ∧ ∀ g, Annular g →
      |pulsePolar (pulsePlaneIntegral (fun _ => 1) (pulseShearVertex c)) f g -
        2 * c.hbar * (pairAmp (scaleKickCentre A L f - f) g).im| ≤ ε L * normAmp g := by
  obtain ⟨r, R, hr, hR, hSupport⟩ := hf.2.2
  have hExpansion : PulsePlaneExpansion (pulseShearVertex c) := by
    change PulsePlaneExpansion (fun u p => cubicKernel c (white c.hbar (shiftAmp u)) (planeTriple p))
    simpa only [freeFlight_zero] using pulsePlaneExpansion_shear c 0
  have hIntegrable (u : Amp) (hu : Annular u) : Integrable (pulseShearVertex c u) := by
    simpa only [freeFlight_zero] using pulseShearVertex_integrable c 0 hu
  obtain ⟨ε, hε, hRemoval⟩ := pulsePlaneIntegral_filter_removal hExpansion hIntegrable
    hf hr hR hSupport (rareShearFilter A.cut) (rareShearFilter_measurable A.cut)
    (rareShearFilter_contract A.cut) (rareShearFilter_tendsto_ae A.cut)
  refine ⟨ε, hε, fun L hL => ⟨(hRemoval L).1, fun g hg => ?_⟩⟩
  rw [orbit_drift_pair A hL hf.1 hg.1]
  have hWeight : weightedAmp g (fun _ => 1) = g := by
    funext k
    simp [weightedAmp]
  have hCap : pulseCapNorm (4 * R) g ≤ normAmp g := by
    simpa only [hWeight, one_mul] using
      pulseCapNorm_le (R := 4 * R) (w := fun _ => 1) (B := 1)
        hg.1 (hWeight.symm ▸ hg.1) zero_le_one (fun _ _ => abs_one.le)
  exact ((hRemoval L).2 g hg).trans (mul_le_mul_of_nonneg_left hCap (hRemoval L).1)

end QG.Scalar.Dynamics.Einstein
