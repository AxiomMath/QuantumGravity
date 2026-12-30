import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInner
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSpins
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCut

/-! Recover the two real squares and the commuting trilinear form
at a single common position. The annular projection on each outgoing
cubic leg is enforced by the original plane mask. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private spinDelta from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitLocalWave (t : Index j) (ℓ : ℝ) (z : Amp) (p : Space3) : Amp :=
  let χ := responseCalibrationChi (radius t)
  trialLocalizedWave (patch ℓ) χ χ p z

def orbitPlaneValue (c : Constants) (s : Fin 3 → Index j) (ℓ : ℝ) (z : Amp) (p : Space3) : ℝ :=
  (((assignedMask s).term c).form (fun t => coordinates 0 (orbitLocalWave (s t) ℓ z p))).re

def orbitAssignmentValue (c : Constants) (B : Assignment j) (ℓ : ℝ) (f : Amp) (p : Space3) : ℝ :=
  orbitCalibrationIntensity c B.1 f p * orbitInnerEnergy B.2.1 ℓ (toEnergy c f) p *
    orbitPlaneValue c B.2.2 ℓ (toEnergy c f) p

theorem orbit_local_wave (t : Index j) (hℓ : 0 < ℓ) {z : Amp} (hz : Amplitude z) (p : Space3) :
    Amplitude (orbitLocalWave t ℓ z p) ∧
      normAmp (orbitLocalWave t ℓ z p) ≤ normAmp ((annulus t).indicator z) := by
  have hG (k : Space3) : |patch ℓ k| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
  have hc : orbitLocalWave t ℓ z p = orbitLocalWave t ℓ ((annulus t).indicator z) p := by
    funext k a
    unfold orbitLocalWave trialLocalizedWave
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply integral_congr_ae
    exact .of_forall fun l => by
      by_cases hl : l ∈ annulus t
      · simp only [indicator_of_mem hl]
      have hx : responseCalibrationChi (radius t) l = 0 := indicator_of_notMem hl _
      simp [hx]
  rw [hc]
  exact responseCalibration_localize_bound (patch_measurable ℓ) hG (patch_integrable hℓ)
    p (radius t) (orbit_calibration_masked_amplitude t hz)

theorem orbit_calibration_position_term (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) (p : Space3) :
    orbitPositionTerm B e ℓ f p =
      ((orbitCalibrationIntensity c B.1 f p * orbitInnerEnergy B.2.1 ℓ (toEnergy c f) p : ℝ) : ℂ) *
        e.val.2 (fun t => coordinates 0 (DS.translate (-p)
          (orbitBandWave (B.2.2 t) ℓ (toEnergy c f) p))) := by
  let U (a b : Component) := orbitExteriorPair c B.1 f p a b * spinDelta a b
  let V := orbitInnerGram c B.2.1 ℓ f p
  let W (t : Fin 3) := orbitInnerColumn c (B.2.2 t) ℓ f p
  have hu : (∑ a, ∑ b, U a b) = (orbitCalibrationIntensity c B.1 f p : ℂ) :=
    orbit_calibration_delta c B.1 f p
  have hv : (∑ a, ∑ b, V a b) = (orbitInnerEnergy B.2.1 ℓ (toEnergy c f) p : ℂ) :=
    orbit_calibration_gram_energy B.2.1 hℓ hf hE p
  have hw (t : Fin 3) : ∑ a, W t a =
      coordinates 0 (DS.translate (-p) (orbitBandWave (B.2.2 t) ℓ (toEnergy c f) p)) :=
    orbit_calibration_inner_column (B.2.2 t) hℓ hf hE p
  have h := orbit_calibration_spin_sum e.val.1 e.val.2 U V W
  simp only [hu,hv,hw,← Complex.ofReal_mul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [orbitPositionSpin,orbit_calibration_inner_phase B e hℓ hf]
  simp only [U, V, W, mul_assoc]

theorem orbit_calibration_position_plane (s : Fin 3 → Index j) (hℓ : 0 < ℓ)
    {f : Amp} (hE : Amplitude (toEnergy c f)) (p : Space3) :
    (((assignedMask s).term c).form (fun t => coordinates 0
      (DS.translate (-p) (orbitBandWave (s t) ℓ (toEnergy c f) p)))).re =
      orbitPlaneValue c s ℓ (toEnergy c f) p := by
  let y (t : Fin 3) := orbitBandWave (s t) ℓ (toEnergy c f) p
  let z (t : Fin 3) := orbitLocalWave (s t) ℓ (toEnergy c f) p
  have hy (t : Fin 3) : Amplitude (y t) := by
    have h := orbit_calibration_masked_X (s t) c hE hℓ (bandMask_measurable j)
      (bandMask_bounds j) (fun _ h => indicator_of_notMem h _) p
    rw [orbit_calibration_masked_wave_eq] at h
    exact (amplitude_norm_of_X h).1
  have hz (t : Fin 3) : Amplitude (z t) := (orbit_local_wave (s t) hℓ hE p).1
  have h (t k) (hk : k ∈ annulus (s t)) : y t k = z t k := by
    have hB : bandMask j k = 1 := indicator_of_mem (annulus_subset_unitBand _ hk) _
    have hT : responseCalibrationChi (radius (s t)) k = 1 := indicator_of_mem hk _
    funext a
    simp only [y,z,orbitBandWave,orbitLocalWave,trialLocalizedWave,hB,hT]
  exact congrArg Complex.re ((orbit_calibration_plane_cut_translate s c y hy (-p)).trans
    (orbit_calibration_plane_cut_congr s c y z hy hz h))

theorem orbit_calibration_position_sum (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) (p : Space3) :
    ((terms c B).attach.map (fun e => 2 * (orbitPositionTerm B e ℓ f p).re)).sum =
      orbitAssignmentValue c B ℓ f p := by
  let v (t : Fin 3) := coordinates 0 (DS.translate (-p) (orbitBandWave (B.2.2 t) ℓ (toEnergy c f) p))
  let m := orbitCalibrationIntensity c B.1 f p * orbitInnerEnergy B.2.1 ℓ (toEnergy c f) p
  have h (e : {e // e ∈ terms c B}) : 2 * (orbitPositionTerm B e ℓ f p).re =
      m * (2 * (e.val.2 v).re) := by
    rw [orbit_calibration_position_term B e hℓ hf hE, Complex.re_ofReal_mul]
    exact mul_left_comm 2 m _
  simp_rw [h]
  rw [List.sum_map_mul_left, orbit_calibration_terms]
  exact congrArg (m * ·) (orbit_calibration_position_plane B.2.2 hℓ hE p)

end QG.Scalar.Dynamics.Einstein
