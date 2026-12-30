import QG.Scalar.Integration.LocalTests.RegisteredColourGates
import QG.Scalar.Integration.Splitting.RegisteredConversionStarts
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Splitting.RegisteredSpeciesGates

/-! Common conversion windows on the actual five factors. A change of
the polygon floor below the first retained row preserves both ordered
pairs and both species, including the corrected boundaries. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open RegisteredSplitting RegisteredSplitting.ColourSeries
open RegisteredConversionWindow (narrow)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {s : Schedule} {first : ℕ} {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}

/-- Both colours use precisely the same hidden series. Only the near
and species masks see the two different physical distances. -/
def PhysicalWord.Windows (W : PhysicalWord S Y motion s first D D' shell)
    (s' : Schedule) : Prop :=
  let stage := fun j => S.design.windows.stage (r j)
  let edge := c.mass * r visible / 2
  let near := nearTest c S.design.g D
  (∀ j ≥ first, narrow c s j = narrow c s' j) ∧
  FromRows c s' visible first stage Y.K (Y.A false) near W.T₀ 1 edge W.U₀.map ∧
  FromRows c s' visible first stage Y.K (Y.A true) near W.Tg 1 edge W.Ug.map ∧
  RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer S.fit.region.a_pos)
    c s' stage S.fit.region.a_pos (speciesTest c S.design.g D') edge first W.R.map

theorem PhysicalWord.common_windows {J : ℝ} {a : Canonical.BH.Pair J}
    {I : ScheduleInputs} {extra : StageSchedule I → ScheduleInputs}
    (clock : RegisteredClockStarts a I extra) {N : ℕ} (hN : N ≤ first)
    (W : PhysicalWord S Y motion (clock.schedule N) first D D' shell)
    (n' : ℕ) (hn : n' ≤ first) : W.Windows (clock.schedule n') := by
  have same (j : ℕ) (hj : first ≤ j) :
      narrow c (clock.schedule N) j = narrow c (clock.schedule n') j :=
    (clock.conversionGate c (hN.trans hj)).trans (clock.conversionGate c (hn.trans hj)).symm
  exact ⟨same, W.localRows.of_gates same, W.globalRows.of_gates same, W.conversion.of_gates same⟩

end QG.Scalar.Integration.RegisteredNearby
