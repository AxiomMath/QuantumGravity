import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointSandwich
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadUncut
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadProjectedFar
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFarUncut
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadInterior

/-! The registered masked row on the two retained ranges. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

variable (Y : NewtonRows Z visible E₀ δ a)

/-- Inside the unshifted energy window both physical faces contain the same
carrier exclusion. Close to the meeting radius they retain the two profiles. -/
def BroadJointFaces (L : ℕ → ℝ) (j i : ℕ → ℕ) (H : ℕ → Op completedHilbert) : Prop :=
  ∀ᶠ n in atTop, NewtonColourMask c (H n) ∧
    ∀ (hD : 0 ≤ 2*L n^(201/200:ℝ)) (P : Op completedHilbert), NewtonColourMask c P →
      (∀ m v, ∀ᵐ k ∂volume, completedSectors.wave m (P v) k =
        ((newtonColourExclusion c W E₀ (r (j n))).value m k : ℂ) • completedSectors.wave m v k) →
      broadMaskedShell Y (L n) (j n) (i n) =
        P * (H n * broadReference C Z.window hD (i n) * H n) * P

theorem broad_joint_near_faces (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a)
    (hi : ∀ᶠ n in atTop, L n^(98/100:ℝ) ≤ r (Z.window.d+i n) ∧
      r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i n)) :
    BroadJointFaces Y L j i (fun n =>
      newtonGlobalSmooth c δ a (r (j n)) (idealColourCutRadius Z.window (i n)) (Z.window.J (i n))) := by
  filter_upwards [hi, hj.eventually (broad_factor_uncut Y hδ ha),
    hL.eventually (broad_reference_ceiling c)] with n hRadius hFaces hCeil
  refine ⟨newton_global_smooth_mask c δ a _ _ _, ?_⟩
  intro hD P _ wave
  simpa only [broadMaskedShell, mul_assoc, idealColourCutRadius, r] using
    hFaces (i n) hRadius.2 hD (hCeil.2 hRadius.1) P wave

theorem broad_joint_far_faces (hL : Tendsto L atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a)
    (hi : ∀ᶠ n in atTop, L n^(102/100:ℝ) ≤ r (Z.window.d+i n)) :
    BroadJointFaces Y L j i (fun _ => 1) := by
  filter_upwards [hi,hL.eventually (broad_far_full Y hδ ha),
    hL.eventually (broad_far_uncut Y)] with n hs hFaces hUncut
  refine ⟨NewtonColourMask.one c, ?_⟩
  intro hD P hP wave
  rw [broadMaskedShell, hFaces (j n) P hP wave hD le_rfl (i n) hs, one_mul, mul_one,
    hUncut (i n) hs hD le_rfl]

end QG.Scalar.Dynamics.Radiation
