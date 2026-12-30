import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRaw
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWindow
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMask
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProject
import QG.Scalar.Scattering.RadialRegistration

/-! The physical left gate and the enclosing energy projection
evaluate the same pair of spin series. Both the kernel and the reverse
are measured on the original carrier. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxRecDepth 8192

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {j j' d : ℕ} {start D : ℝ}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

def OrbitSpinProjection (c : Constants) (r : ℝ) (j' : ℕ)
    {m n : ℕ} (U : NewtonSpin n →L[ℂ] NewtonSpin m) (G Z : Op completedHilbert) : Prop :=
  let hV := trialPhysicalAnnulus_measurable c j' 1
  let β := ((r:ℂ)⁻¹)^(m+n)
  ∀ {t : ℝ} (ht : 0 < t) (v : movingEnergyCore (completedSectors.jointEnergy t 1)),
    G (Z (completedSectors.scaling r v.val)) = G (completedSectors.scaling r (β • (newtonSpinSeries S c.hbar ht hV U v +
      newtonSpinSeries S c.hbar ht hV U.adjoint v)))

def orbitCalibrationSpin (P : BandKernel c j) : NewtonSpin (P.i+2) →L[ℂ] NewtonSpin (P.o+2) :=
  newtonSpinRow c (width_pos j).le P.measurable P.bound P.radius

theorem orbit_calibration_project (start D : ℝ) (hd : Late c W d)
    (P : BandKernel c (W.stage (2^d)))
    (hAnn : unitBand (W.stage (2^d)) ⊆ trialPhysicalAnnulus c j' 1) :
    let G : Op completedHilbert := gate (base c) W start D d
    let X : Op completedHilbert := P.lab (base c) d
    ∃ Z : Op completedHilbert, ‖Z‖ ≤ BandKernel.pairedPrice P ∧ G * X * G = G * Z * G ∧
      OrbitSpinProjection c (2^d) j' (orbitCalibrationSpin P) G Z := by
  intro G X
  let r := (2:ℝ)^d
  let j := W.stage r
  let hV := unitBand_measurable j
  let T : Op completedHilbert := trialCartesianFockSeries (base c).F hV c (width_pos j).le
    P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j) 0
  let Z := carry (completedSectors.scaling r) (T + T.adjoint)
  obtain ⟨hZ,hEq,hAbsorb⟩ := orbit_calibration_raw (base c) start D hd P
  refine ⟨Z,hZ,hEq,?_⟩
  unfold OrbitSpinProjection
  intro hV' β t ht v
  let U := orbitCalibrationSpin P
  let Y : Op completedHilbert := trialAnnularCountWindow (base c).F hV (countSwitch c j) r
  let b := ((r:ℂ)⁻¹)^7
  have he : β = b := by
    unfold β b
    rw [show P.o+2+(P.i+2) = 7 by have := P.degree; omega]
  have hw : Y ((T+T.adjoint) v.val) = Y (b • (newtonSpinSeries S c.hbar ht hV U v +
      newtonSpinSeries S c.hbar ht hV U.adjoint v)) :=
    orbit_calibration_window (base c) S rfl P d ht v
  have hY (u : completedHilbert.E) : G (completedSectors.scaling r (Y u)) = G (completedSectors.scaling r u) := hAbsorb u
  obtain ⟨hU,hAdj⟩ := orbit_calibration_mask P hAnn ht v
  change G (carry (completedSectors.scaling r) (T+T.adjoint) (completedSectors.scaling r v.val)) =
    G (completedSectors.scaling r (β • (newtonSpinSeries S c.hbar ht hV' U v +
      newtonSpinSeries S c.hbar ht hV' U.adjoint v)))
  rw [carryAt, ← hY, hw, hY, he]
  exact congrArg (fun y => G (completedSectors.scaling r (b • y))) (congrArg₂ (·+·) hU hAdj)

/-- Use a larger cutoff to bound the coefficient forms. The estimate
is uniform in the dyadic radius and independent of the incident curve. -/
theorem orbit_calibration_energy (P : BandKernel c j) (j' : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∀ d : ℕ, ∃ Z : Op completedHilbert, ‖Z‖ ≤ C ∧
      OrbitSpinProjection c (2^d) j' (orbitCalibrationSpin P)
        ((completedSectors.fock c.hbar).energy.P (Iic (c.mass*(4*a*(2:ℝ)^d)))) Z := by
  let B := trialAnnularEnergyBudget j' a + 1
  have hB : 0 ≤ B := by unfold B trialAnnularEnergyBudget; positivity
  have hSupp (y : ℝ) (hy : B < y) : trialAnnularEnergyWindow j' a y = 0 :=
    trialAnnularEnergyWindow_zero j' hy.le
  let C := 2 * trialAnnularRowPrice B (P.o+2) (P.i+2)
    (trialCartesianSpinPrice P.o P.i (width j) P.C)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro d
  obtain ⟨hZ,_,hP⟩ := newton_spin_project (base c) S rfl (width_pos j).le P.measurable
    P.bound P.radius j' a (scale_ge_one d) hB hSupp
  exact ⟨_,hZ.trans (le_max_right _ _),hP⟩

end QG.Scalar.Dynamics.Einstein
