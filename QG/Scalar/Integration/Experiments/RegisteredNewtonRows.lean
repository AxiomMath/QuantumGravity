import QG.Scalar.Integration.Splitting.RegisteredGroupNewton
import QG.Scalar.Fields.Newton.Profiles.NewtonColourRaw
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh

/-! The local rotation, physical windows and three rows used at the
same splitting choice. The visible floor precedes the trial clock. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {N j₀ visible : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W} {Ec δ a : ℝ}

/-- Preserve the literal series at every count. In particular the rows used for the ray sum
and for scattering are the same operators. -/
structure NewtonRows (Z : Choice c cube 25 ε j₀ W) (visible : ℕ) (Ec δ a : ℝ) where
  U : ℝ → ℕ → Op completedHilbert
  mask : ℕ → ℕ → Op completedHilbert
  K : Bool → ℕ → ℕ → Op completedHilbert
  A : Bool → Bool → ℕ → ℕ → Op completedHilbert
  windows : NewtonColourWindows cube (ramp c) (profile c) Z.window U
  masks : ∀ j i, NewtonColourMask c (mask j i)
  profiles : NewtonColourProfiles Z.window W Ec δ a mask
  common : ∀ b j, NewtonColourAt Z.window U (fun _ => 1) (newtonHiddenKeep Z.window.d b j)
    (fun n => K b n j)
  unmasked : ∀ b j, NewtonColourAt Z.window U (fun _ => 1) (newtonRawKeep Z.window.d b j)
    (fun n => A false b n j)
  masked : ∀ b j, NewtonColourAt Z.window U (mask j) (newtonRawKeep Z.window.d b j)
    (fun n => A true b n j)
  ray : QG.Scalar.Laboratory.NewtonRaySum Z (A false)
  hidden : ∀ b, Hidden c visible (K b) 1
  hiddenClips : ∀ b, NewtonColourClips c (K b)
  clips : ∀ t b, NewtonColourClips c (A t b)
  raw : ∀ᶠ first : ℕ in atTop, ∀ t b,
    Raw c visible first (fun j => W.stage (r j)) (K b) (A t b) 1

/-- Both directions are available independently of every position test
and of the start selected for the visible subtraction. -/
theorem NewtonRows.actions (Y : NewtonRows Z visible Ec δ a) (out : Bool) :
    let act := FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
    (∀ b j n, act (Y.K b n j * groupInput c)) ∧
      ∀ t b j n, act (Y.A t b n j * groupInput c) :=
  newton_group_actions Y.windows Y.masks Y.profiles Y.common Y.unmasked Y.masked out

/-- The common cube fixes a visible threshold. For every later visible
floor there is a tail of trial stages carrying both the local Stone
groups and the three actual colour rows. -/
theorem newton_rows (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {ε : ℝ} {W : Windows}, TrialOnsets W → ∀ Z : Choice c cube 25 ε j₀ W,
      (∃ F, QG.Scalar.Laboratory.NewtonLocalRotation Z F) ∧
      ∀ (Ec : ℝ) {δ a : ℝ}, 0 < δ → 0 < a → Nonempty (NewtonRows Z visible Ec δ a) := by
  filter_upwards [newton_colour_choice c cube] with visible stage
  filter_upwards [stage, QG.Scalar.Laboratory.newton_local_groups c cube] with j₀ chooseRows rotation
  intro ε W hW Z
  refine ⟨rotation Z, ?_⟩
  intro Ec δ a hδ ha
  obtain ⟨U, B, K, A, hw, hm, hp, hk, h₀, hg, ray, hidden, hc, clips, raw⟩ :=
    chooseRows hW.step Z Ec hδ ha
  exact ⟨⟨U, B, K, A, hw, hm, hp, hk, h₀, hg, ray, hidden, hc, clips, raw⟩⟩

end QG.Scalar.Integration.RegisteredNearby
