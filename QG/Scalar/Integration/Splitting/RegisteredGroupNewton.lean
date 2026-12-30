import QG.Scalar.Integration.Splitting.RegisteredGroupShell
import QG.Scalar.Integration.Splitting.RegisteredGroupSum
import QG.Scalar.Integration.Splitting.RegisteredGroupMasks
import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily

/-! The guarded actions of the three physical colour rows, with the
same projected shell and energy windows throughout. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering Fields Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open ColourSeries (groupInput)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- Hidden, local and globally masked rows for both orientations at
the same fitted scale. All input counts and both ends are allowed. -/
theorem newton_group_actions {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}
    {W : Windows} {Ec δ a : ℝ} {B : ℕ → ℕ → Op completedHilbert}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {A : Bool → Bool → ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    (hB : ∀ j i, NewtonColourMask c (B j i)) (hm : NewtonColourProfiles w W Ec δ a B)
    (hK : ∀ b j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j)
      (fun n => K b n j))
    (h₀ : ∀ b j, NewtonColourAt w U (fun _ => 1) (newtonRawKeep w.d b j)
      (fun n => A false b n j))
    (hg : ∀ b j, NewtonColourAt w U (B j) (newtonRawKeep w.d b j)
      (fun n => A true b n j)) (out : Bool) :
    let act := FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
    (∀ b j n, act (K b n j * groupInput c)) ∧
      ∀ t b j n, act (A t b n j * groupInput c) := by
  have shell := groupShell_action hU out
  have one := FieldAction.one out (groupFamilies (base c))
  refine ⟨fun b j n => groupRow_action (fun _ => NewtonColourMask.one c)
    (hK b j) n out (fun _ => one) shell, ?_⟩
  rintro (_ | _) b j n
  · exact groupRow_action (fun _ => NewtonColourMask.one c) (h₀ b j) n out (fun _ => one) shell
  · exact groupRow_action (hB j) (hg b j) n out (fun i => groupMask_action hm j i out) shell

end QG.Scalar.Integration.RegisteredSplitting
