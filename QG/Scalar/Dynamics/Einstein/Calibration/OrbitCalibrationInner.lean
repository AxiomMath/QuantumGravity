import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFive
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairing
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCoordinates
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTaylor
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMasked
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGram
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-! Integrate the inner pair and each polarized slot against its actual
annular input. Only the outgoing band enters the Taylor column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private spinDelta from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitInnerGram (c : Constants) (t : Index j) (ℓ : ℝ) (f : Amp) (p : Space3)
    (a b : Component) : ℂ :=
  ∫ z, orbitGramDensity c t ℓ f p a b z

def orbitInnerColumn (c : Constants) (t : Index j) (ℓ : ℝ) (f : Amp) (p : Space3)
    (a : Component) : TrialColumnSpace :=
  ∫ k, ((annulus t).indicator f k a * cis ⟪p,k⟫_ℝ) •
    trialTaylorColumn (patch_measurable ℓ) (measurable_const (a := (1 : ℝ))) (bandMask_measurable j)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (bandMask_bounds j) (bandMask_compact j) c a k

def orbitInnerEnergy (t : Index j) (ℓ : ℝ) (z : Amp) (p : Space3) : ℝ :=
  normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p z)^2

def orbitBandWave (t : Index j) (ℓ : ℝ) (z : Amp) (p : Space3) : Amp :=
  trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (bandMask j) p z

theorem orbit_calibration_gram_energy (t : Index j) (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) (p : Space3) :
    (∑ a : Component, ∑ b : Component, orbitInnerGram c t ℓ f p a b) =
      (orbitInnerEnergy t ℓ (toEnergy c f) p : ℂ) := by
  have hcut := orbit_calibration_masked_amplitude t hf
  have hS := orbit_calibration_masked_support t f
  have hX := orbit_calibration_masked_X t c hE hℓ (pairTaper_measurable t) (pairTaper_bounds t)
    (fun _ h => indicator_of_notMem (fun h' => h (annulus_subset_unitBand t h')) _) p
  have hC := orbit_calibration_column_integrable (patch_measurable ℓ) (pairTaper_measurable t)
    (pairTaper_bounds t) (pairTaper_compactSupport t) (patch_integrable hℓ) c p hcut hS
  have h := orbit_calibration_gram (patch_measurable ℓ) (pairTaper_measurable t)
    (pairTaper_bounds t) (pairTaper_compactSupport t) c (f := (annulus t).indicator f) p hC
  refine h.2.trans ?_
  have ha := (amplitude_norm_of_X (X_translate hX (-p))).1
  rw [orbit_calibration_coordinates (patch_measurable ℓ) (pairTaper_measurable t)
    (pairTaper_bounds t) (pairTaper_compactSupport t) (patch_integrable hℓ) c p hcut hS hX,
    trialFreeColumnEnergy_physical ha, pair_norm_sq ha, ← Complex.ofReal_pow, Complex.ofReal_re,
    normAmp_translate_exact, orbit_calibration_masked_wave_eq]
  rfl

theorem orbit_calibration_inner_column (t : Index j) (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) (p : Space3) :
    (∑ a, orbitInnerColumn c t ℓ f p a) =
      coordinates 0 (DS.translate (-p) (orbitBandWave t ℓ (toEnergy c f) p)) := by
  have hX := orbit_calibration_masked_X t c hE hℓ (bandMask_measurable j) (bandMask_bounds j)
    (fun _ h => indicator_of_notMem h _) p
  refine (orbit_calibration_coordinates (patch_measurable ℓ) (bandMask_measurable j)
    (bandMask_bounds j) (bandMask_compact j) (patch_integrable hℓ) c p
    (orbit_calibration_masked_amplitude t hf) (orbit_calibration_masked_support t f) hX).trans ?_
  rw [orbit_calibration_masked_wave_eq]
  rfl

theorem orbit_calibration_inner_phase (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f) (p : Space3)
    (a : Spins (o+2)) (b : Spins (i+2)) :
    orbitInteriorPhase B e ℓ f a b p =
      spinDelta (a 0) (b 0) * (orbitInnerGram c B.2.1 ℓ f p (a 1) (b 1) *
        e.val.2 (fun t => orbitInnerColumn c (B.2.2 t) ℓ f p (trialSignedTail e.val.1 a b t))) := by
  let d := trialSignedTail e.val.1 a b
  let x (t : Fin 3) (k : Space3) := (annulus (B.2.2 t)).indicator f k (d t)
  have hC (t : Fin 3) := orbit_calibration_column_integrable (patch_measurable ℓ)
    (bandMask_measurable j) (bandMask_bounds j) (bandMask_compact j) (patch_integrable hℓ) c p
    (orbit_calibration_masked_amplitude (B.2.2 t) hf)
    (orbit_calibration_masked_support (B.2.2 t) f) (d t)
  have ht : e.val.2 (fun t => orbitInnerColumn c (B.2.2 t) ℓ f p (d t)) =
      ∫ k, orbitTaylorDensity B e ℓ f p d k :=
    orbit_calibration_taylor_position (patch_measurable ℓ) (bandMask_measurable j)
      (bandMask_bounds j) (bandMask_compact j) c d ((terms_spec c B).1 e.val e.property) x p hC
  rw [ht, orbitInnerGram, orbit_five_integral e.val.1, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => orbit_calibration_five B e f p a b z.1 z.2)

end QG.Scalar.Dynamics.Einstein
