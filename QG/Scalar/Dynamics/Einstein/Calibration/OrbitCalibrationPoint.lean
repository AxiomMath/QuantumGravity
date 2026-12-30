import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCut
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTransfer
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRead
import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedPowers
import QG.Scalar.Dynamics.Einstein.Transport.OrbitIncident
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearLimit

/-! The finite-generator and smooth-reading comparisons on
displaced joint columns along either partial calibration path. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open scoped Classical
set_option maxRecDepth 4096
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre)
open private gate_norm_le from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : ℕ → completedHilbert.E}

/-- Positive-energy, bounded moving labels. The size bound is in physical
energy variables, while the displacement uses the amplitude representative. -/
structure OrbitCalibrationPoint (c : Constants) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop where
  entry : BroadEntry c L (fun _ => 1) x
  positive : ∃ η > (0:ℝ), ∀ᶠ n in atTop, η ≤ xNorm 0 (toEnergy c (x n))^2
  cap : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n)) ≤ 1

theorem orbit_calibration_exit (A : Shear c) (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < L n) (hx : BroadEntry c L (fun _ => 1) x) (hg : OrbitGap c x)
    {y : Amp} (hy : X 2 y) (hCap : xNorm 2 (newtonStrongCentre c y) ≤ 1/4)
    (hClose : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (x n)) - y))
      atTop (𝓝 0)) : OrbitCalibrationPoint c L x := by
  obtain ⟨η,hη,hGap⟩ := hg
  refine ⟨hx,⟨η,hη,hGap.mono fun _ hn => hn.trans (sub_le_self _ (norm_nonneg _))⟩,?_⟩
  have hLimit := orbit_unshear_limit A hL hl hx hy hClose
  have hY := ((newton_strong_centre c).choose_spec.2 hy).1
  filter_upwards [hLimit.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  have hX := (QG.Scalar.Laboratory.newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
  have h := xNorm_add_le (x_sub hX hY) hY
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add hn hCap).trans (by norm_num))

theorem OrbitCalibrationPoint.generator (hx : OrbitCalibrationPoint c L x)
    (cal : Calibration c W start D first F) (i : ℕ) (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hL : Tendsto L atTop atTop) (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ y : completedHilbert.E, Graph (cal.colour i).spectrum.operator u y ∧
        ‖y - orbitCalibrationSum c W start D first F i (L n) u‖ ≤ (L n)^(-p) := by
  have hu := fitted_displacement_powers (x := base c) hL (orbit_entry_labels W hL hx.entry).1 hv
  simp only [fittedDisplacement, one_pow, mul_one, inv_one, one_smul] at hu
  let U (n : ℕ) : completedHilbert.E :=
    pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
  refine orbit_calibration_transfer cal i (u := U) hL hu ?_ hp
  intro a ha
  obtain ⟨η,hη,hPos⟩ := hx.positive
  filter_upwards [orbit_calibration_cut W start hL hx.entry hη hPos hx.cap hD hLarge hv ha,
    hL.eventually (orbit_calibration_finite cal i (half_pos hη))] with n hn hFinite
  obtain ⟨z,hz,hCut⟩ := hn
  exact ⟨z,hz,hCut.energy,hFinite hCut⟩

/-- The sharp exclusions can be removed at every dyad of the same
bank, uniformly in the choice of the dyad. -/
theorem OrbitCalibrationPoint.read (hx : OrbitCalibrationPoint c L x)
    (cal : Calibration c W start D first F) (i : ℕ) (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hL : Tendsto L atTop atTop) (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∀ d ∈ orbitCalibrationBank W first i (L n),
        let G : Op completedHilbert := gate (base c) W start D d
        ‖G u - orbitCalibrationRead c d (W.stage (2^d)) u‖ ≤ (L n)^(-p) := by
  obtain ⟨η,hη,hPos⟩ := hx.positive
  filter_upwards [hL.eventually_gt_atTop 0,orbit_calibration_cut W start hL hx.entry hη hPos
    hx.cap hD hLarge hv (show 0 < p+2 by positivity)] with n hl hn
  intro u d hd G
  obtain ⟨z,hz,hCut⟩ := hn
  obtain ⟨hf,_,hRange⟩ := (orbitCalibrationBank.mem cal).mp hd
  have hLate := cal.late d hf
  let j := W.stage ((2:ℝ)^d)
  let T := orbitCalibrationRead c d j
  have hG : ‖G‖ ≤ (j:ℝ)^128 := gate_norm_le (base c) W start D d
  have hPrice : ‖G-T‖ ≤ L n ^ 2 :=
    (norm_sub_le _ _).trans ((add_le_add hG (orbit_calibration_read_norm c d j)).trans
      ((two_mul _).symm.le.trans (hLate.small.trans
        ((pow_le_pow_right₀ (by norm_num) (Nat.sqrt_le_self d)).trans
          (hRange.bounds hLate).1))))
  have hEq : G z = T z := hCut.gate_eq d
  change ‖G u - T u‖ ≤ _
  calc
    _ = ‖(G-T) (u-z)‖ := by rw [map_sub, sub_apply, sub_apply, hEq, sub_self, sub_zero]
    _ ≤ L n^2 * L n^(-(p+2)) := ((G-T).le_opNorm _).trans
      (mul_le_mul hPrice hz (norm_nonneg _) (sq_nonneg _))
    _ = _ := by rw [← Real.rpow_two, ← Real.rpow_add hl,show (2:ℝ)+ -(p+2) = -p by ring]

end QG.Scalar.Dynamics.Einstein
