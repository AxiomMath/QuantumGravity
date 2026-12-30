import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore

/-! The calibrated moving-frame derivative on the joint core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private broad_arc_cancel from QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "CoreJ" => movingEnergyCore (completedSectors.jointEnergy c.hbar 1)
local notation "EndJ" => Module.End ℂ CoreJ
local notation "κ" => (-1 / c.hbar : ℝ)

/-- The scalar, linear and quadratic coefficients in the original Hamiltonian
units, acting on the same joint-core vector. -/
def orbitCalibrationLeading (l b : ℝ) (B Q : EndJ) (z : CoreJ) : completedHilbert.E :=
  ((l^2*b : ℝ) : ℂ) • z.val + (l : ℂ) • (B z).val + (Q z).val

/-- Differentiate the moving-frame orbit with the calibrated scalar phase
and Stone direction. The resulting derivative is the laboratory defect
relative to the retained coefficients. -/
theorem orbit_calibration_derivative
    {l q s C : ℝ} {y : ℝ → Amp} {θ : ℝ → ℝ} {τ : Amp → ℝ} {g : Amp}
    {B Q : EndJ} {z : CoreJ} {v : ℝ → completedHilbert.E}
    {G : Spectrum completedHilbert}
    {W : ℝ → Unitary completedHilbert completedHilbert} {x : completedHilbert.E}
    (hW : Stone G W)
    (hLine : NewtonJetLine completedSectors (toAmp c (y q)) τ g B C)
    (hf : ∀ u, Amplitude (broadLabel c l y u))
    (hd : HasDerivAt (fun u => ampLp (broadLabel c l y u)) (ampLp ((κ*l) • g)) q)
    (hw : ∀ u, Amplitude (weightAmp (labelWeight 1) (broadLabel c l y u - broadLabel c l y q)))
    (hdw : HasDerivAt
      (fun u => ampLp (weightAmp (labelWeight 1) (broadLabel c l y u - broadLabel c l y q)))
      (ampLp (weightAmp (labelWeight 1) ((κ*l) • g))) q)
    (hθ : HasDerivAt θ
      (κ*l^2*τ (toAmp c (y q)) - (pairAmp (broadLabel c l y q) ((κ*l) • g)).im) q)
    (he : v q = z.val)
    (hv : HasDerivAt v ((Complex.I * (κ : ℂ)) • (Q z).val) q)
    (hG : let T := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
          Graph G.operator (T z.val) (T x)) :
    HasDerivAt (fun u => broadArcFlow c l y θ W u s (v u))
      (broadArcFlow c l y θ W q s ((-(Complex.I * (κ : ℂ))) •
        (x - orbitCalibrationLeading l (τ (toAmp c (y q))) B Q z))) q := by
  let f := broadLabel c l y
  let w := (κ*l) • g
  let b := τ (toAmp c (y q))
  let E := (completedSectors.fock c.hbar).energy
  let zE := newtonJointToFree completedSectors c z
  have hE := movingCorePower_graph E 1 zE
  rw [Nat.cast_one] at hE
  change Graph (E.power 1) z.val (movingCorePower E 1 zE) at hE
  have hwValid : Amplitude w := line_valid hLine.valid _
  have hwWeight : Amplitude (weightAmp (labelWeight 1) w) := by
    dsimp only [w]
    rw [weightAmp_real_smul]
    exact line_valid (hLine.weighted 1) _
  obtain ⟨A, hA⟩ := ordinaryStone_exists completedSectors hLine.valid
  obtain ⟨Aw, hAw⟩ := ordinaryStone_exists completedSectors hwValid
  have hStone := ordinary_graph_real_smul completedSectors (κ*l) hA hAw (hLine.stone A hA z)
  have hD := broad_moving_differential (base c) completedSectors (completedSectors.scaling l)
    hW κ s q (f := f) (g := w) hf hwValid hwWeight hd hw hdw hθ hv (a := x)
    hAw (he.symm ▸ hE) (he.symm ▸ hStone) (he.symm ▸ hG)
  have hPart : κ • (orbitCalibrationLeading l b B Q z - (Q z).val) =
      (κ*l) • (B z).val + (κ*l^2*b) • z.val := by
    rw [orbitCalibrationLeading, add_sub_cancel_right]
    simp only [← Complex.coe_smul, Complex.ofReal_mul]
    module
  dsimp only at hD
  rw [he] at hD
  erw [broad_arc_cancel (x := x) (d := (pairAmp (f q) w).im) hPart] at hD
  let F := broadPhased (pulseLabFrame (base c) completedSectors l (f s)) (θ s)
  exact (F.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    q hD

end QG.Scalar.Dynamics.Einstein
