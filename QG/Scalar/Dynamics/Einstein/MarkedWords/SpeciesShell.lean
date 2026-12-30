import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchRegular

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.RadialDelay (Bump)
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredNearby (speciesTest)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The installed species map and its inverse satisfy both shell steps
using exact fixation on the filling shell and hard propagation on the marked shell. -/
theorem species_shell_motion {c : Constants} {g : Bump} {D' : ℕ → ℝ}
    {scale : ℝ} {ha : 0 < scale} {s : Schedule} {stage : ℕ → ℕ}
    {B H : ℝ} {first : ℕ} {R : Unitary completedHilbert completedHilbert}
    (hR : RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
      c s stage ha (speciesTest c g D') B first R)
    (hB : 0 < B) (hHard : ShiftOuterHardPropagation c H R) (sign : Bool) :
    ShiftShellMotion c (fun _ _ => if sign then R else R.symm) := by
  have hFill : ShiftRegularFillingPropagation c H R := by
    intro C ρ θ θ' α β η hC hρ hρθ hθ hGap hθ' hα hα' hβ' hβ hη
    have hFixed := sharp_shift_shell_conversion hR hB hC hα
      (show α ≤ 247/1000 by linarith only [hα', hη])
      (show 143/1000 ≤ β by linarith only [hβ', hη]) hβ hρ
      (show ρ < θ'/10 by linarith only [hρθ, hGap]) (hθ.trans hGap) hθ'
    refine ⟨C, le_rfl, fun {_} _ => ⟨0, le_rfl, ?_⟩⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hFixed] with d hd hFixed t
    rw [zero_mul]
    refine (ShiftOuterStep.of_fixed (P := ShiftOuterFilling c C C d ρ θ' α β) ?_).to_weaker ?_
    · intro v hv
      have h := hFixed v hv
      cases t
      · exact h.2
      · exact h.1
    · exact fun _ hv => shiftOuterFilling_widen hd (zero_le_one.trans hC)
        (zero_le_one.trans hC) le_rfl hGap.le (le_add_of_nonneg_right hη.le) (sub_le_self _ hη.le) hv
  exact ⟨H, ShiftNormalStep.regular hHard hFill sign,
    hHard.marked (sharp_patch_species c g D' ha hB hR) sign⟩

end QG.Scalar.Dynamics.Radiation
