import QG.Scalar.Dynamics.Einstein.Rotations.MiddleHamiltonian
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseShellWeight
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStagePrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseQuadraticShell

/-! `sp:II:dy:medium`. A variation of the quadratic in the comoving equation costs one
incident radius. Each graph order uses three extra input orders at that same radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul bound_sum)

variable {c : Constants} {N : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


/-- Summing the dilated quadratic shells leaves only a subpower
loss and the indicated weighted norm. The coefficient includes
the physical Stone factor at the prescribed positive ℏ. -/
theorem response_kernel_price (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ (I : Finset ℕ), (∀ i ∈ I, r (w.d+i) ≤ l^(W.stage l)) →
      ∀ (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f),
        Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))) →
        Amplitude (weightAmp (labelWeight (m+2)) f) →
        ∀ A : EndJ, MiddleKernel C w I hl hf A →
        ∀ {R D : ℝ}, 1 ≤ R → R ≤ l → ∀ v : CoreJ, ‖v.1‖ ≤ D →
        (Ec).graphBound ((m+3 : ℕ) : ℝ) v.1 (D*R^(m+3)) →
        (Ec).graphBound m ((Complex.I * ((-1/c.hbar:ℝ) : ℂ)) • (A v).1)
          (l^ε * normAmp (weightAmp (labelWeight (m+2)) f) * (D*R^(m+1))) := by
  let κ := Complex.I * ((-1/c.hbar:ℝ) : ℂ)
  obtain ⟨K,hK,hShell⟩ := response_quadratic_shell C w m
  let k := 122+(m+2)
  let B : ℝ := 144^(m+2)
  filter_upwards [response_stage_price W w k (half_pos hε),
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop (‖κ‖ * K * B)] with l hI hLarge
  intro I hRange hl f hf hS hW A hA R D hR hRl v hv hP
  let u := fun i => wickVertexDyadicStageLength (w.J i)
  let F := normAmp (weightAmp (labelWeight (m+2)) f)
  let G := D*R^(m+1)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  have hD := (norm_nonneg _).trans hv
  have hG : 0 ≤ G := by unfold G; positivity
  have hl₀ := zero_lt_one.trans_le hl
  have hP' := bound_enlarge hP (show D*R^(m+3) ≤ 2*D*R^(m+3) by gcongr; linarith)
  let y := fun i => (completedSectors.scaling l).symm (newtonCubicQuadratic C w i hl hf
    (newtonCubicScaled c hl (newtonJointToFree completedSectors c v)))
  have hSum := bound_sum I y (fun i => K * (B * u i^k * F) * G) (fun i _ =>
    bound_enlarge (hShell hl hR hRl i hf hS (newtonJointToFree completedSectors c v) hv hP')
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (response_shell_weight w i m hl₀ hf hW) hK) hG))
  rw [hA v]
  apply bound_enlarge (bound_smul κ hSum)
  calc
    _ = (‖κ‖ * K * B) * (∑ i ∈ I, u i^k) * F * G := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ l^(ε/2) * l^(ε/2) * F * G := by
      have hStage : 0 ≤ ∑ i ∈ I, u i^k := Finset.sum_nonneg fun i _ =>
        pow_nonneg (zero_le_one.trans (idealColourCut_stage w i).1) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hLarge (hI I hRange) hStage (Real.rpow_nonneg hl₀.le _)) hF) hG
    _ = _ := by rw [← Real.rpow_add hl₀,add_halves]

end QG.Scalar.Dynamics.Einstein
