import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
import QG.Scalar.Integration.Calibration.CalibrationSchedule

/-! Place fixed receiver requirements on the existing common calibration
schedule while retaining all physical active dyads. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

/-- A fixed receiver requirement concerns the actual active indices,
not a reindexing of the dyadic partition. -/
def radialReceiverMeshTest (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j) (radius width chart : ℕ → ℝ)
    (n : ℕ) (R : ℝ) : Prop :=
  ∀ j, active R j →
    2 / s.band j * xNorm 7 (toEnergy units (scalar (native R j (A.y t)))) < chart n ∧
    ∀ a ∈ closedBall (0 : Space3) (radius n),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ width n / 2

/-- Before the common scale is selected, any fixed receiver ball and
positive width and chart budget admit a full tail of actual active
native mesh estimates. -/
theorem radialReceiverMeshTest_eventually (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (radius width chart : ℕ → ℝ) (n : ℕ) (hw : 0 < width n) (hc : 0 < chart n) :
    ∀ᶠ R in atTop, radialReceiverMeshTest A t S radius width chart n R :=
  eventually_active_stage_of_eventually
    (continuation_active_native_band_mesh_tail A t S hconv (radius n) (width n) hw hc)

/-- Select one later calibration scale after the fixed receiver
requirements have been specified. At every late outer scale the new
test holds on the originally indexed active stages for the whole
selected receiver prefix and its successor. -/
theorem exists_radialMesh_calibration_refinement {B : QG.Scalar.Integration.ScheduleInputs}
    (C : QG.Scalar.Integration.StageSchedule B) (pace : ℕ → ℕ)
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (radius width chart : ℕ → ℝ) (hw : ∀ n, 0 < width n) (hc : ∀ n, 0 < chart n) :
    ∃ T : QG.Scalar.Integration.StageSchedule
      (C.withTests pace (radialReceiverMeshTest A t S radius width chart)
        (fun n => radialReceiverMeshTest_eventually A t S hconv radius width chart n (hw n) (hc n))),
      ∀ᶠ R in atTop, pace (T.calibrationLadder.index R) ≤ C.calibrationLadder.index R ∧
        ∀ n ≤ T.calibrationLadder.index R + 1,
          B.test n R ∧ B.overlap n R ∧ radialReceiverMeshTest A t S radius width chart n R :=
  C.existsCalibrationRefinement pace _ (fun n =>
    radialReceiverMeshTest_eventually A t S hconv radius width chart n (hw n) (hc n))

/-- If a subset contains all actual active dyads at every large outer
scale, it contains every sufficiently large dyad. -/
theorem eventually_mem_of_covers_active_dyads (I : Set ℕ)
    (h : ∀ᶠ R in atTop, ∀ j, active R j → j ∈ I) :
    ∀ᶠ j in atTop, j ∈ I := by
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hr.eventually h] with j hj
  have hpos : 0 < r j := by unfold r; positivity
  exact hj j ⟨by linarith, by linarith⟩

end QG.Scalar.Geometry
