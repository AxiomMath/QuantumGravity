import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFlatShortCut
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMeeting

/-! Unmasked short shells and a meeting index at linear scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The unmasked dated short shell is rapid on the full displaced column. -/
theorem broad_flat_missed_rapid {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a)
    {L : ℕ → ℝ} {g : ℕ → Amp} {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hg : BroadCentre c L g) (h : BroadInputs (base c) L (fun _ => 1) L v) (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ i, r (Z.window.d+i) ≤ L n^(98/100 : ℝ) →
      let U := pulseLabFrame (base c) completedSectors (L n) (g n)
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200 : ℝ))) i
      ‖S (U (v n))‖ ≤ L n^(-p) := by
  refine broad_dated_missed_rapid Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 ?_ hL hg h p hp
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_dated_wide Y] with l hl hWide
  intro i hi
  have hiWide : r (Z.window.d+i) ≤ l^32 := hi.trans (by
    rw [← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  exact hWide (by positivity) le_rfl i hiWide

/-- At the linear start the meeting dyad tends to infinity and stays
within the stated factors of the dilation scale. -/
theorem broad_linear_meeting (c : Constants) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop,
      L n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n := by
  obtain ⟨j, hMeet⟩ := broad_meeting_exists c hL
  have hUpper : ∀ᶠ n in atTop, L n ≤ (1 : ℝ)*L n :=
    Eventually.of_forall fun n => by rw [one_mul]
  exact ⟨j, (broad_meeting_radii hL hL one_pos hUpper hMeet).1, hMeet⟩

end QG.Scalar.Dynamics.Radiation
