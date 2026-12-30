import QG.Scalar.Measurements.Laboratory.ProjectionBinding
import QG.Scalar.Measurements.Laboratory.ElementaryPlacement

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Boson

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- One marked floor works on both orientations of each later laboratory
projection, for every choice of calendar and physical binding. -/
theorem eventually_binding_fixed (c : Constants) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
        (T : QG.Scalar.Binding.PrivateBinding.Table sched N) {P Q : ℕ → JointPrice}
        (Y : ElementaryPlan c P Q) (r : Registration c),
        r.F.binding.map = (QG.Scalar.Binding.PrivateBinding.bind T).map →
        r.F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
        r.F.occupied.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
        r.F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
        Y.fixed r := by
  filter_upwards [eventually_projection_binding c] with N hBinding
  intro τ sched T P Q Y r hBind hClock hOccupied hEmission
  unfold ElementaryPlan.fixed
  filter_upwards [eventually_ge_atTop Y.start] with j hj
  refine ⟨fun v => DFunLike.congr_fun hEmission (Y.cut j v),
    fun v => DFunLike.congr_fun hOccupied (Y.cut j v),
    fun v => DFunLike.congr_fun hClock (Y.cut j v), ?_⟩
  intro v
  exact (DFunLike.congr_fun hBind (Y.cut j v)).trans
    (hBinding T (Y.ready j hj).1.1 (Y.tests hj).1 v).1

end QG.Scalar.Measurements.Laboratory
