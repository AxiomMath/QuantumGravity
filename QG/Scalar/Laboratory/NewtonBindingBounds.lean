import QG.Scalar.Integration.Placement.RegisteredCountRows
import QG.Scalar.Integration.Placement.RegisteredJointNumber
import QG.Scalar.Integration.Placement.RegisteredLatePowers
import QG.Scalar.Integration.Experiments.RegisteredSquareRows
import QG.Scalar.Laboratory.NewtonPlacementBounds

/-! Placement bounds for the actual marked-table binding. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Scalar.Integration

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- On every sufficiently late marked table, the binding has both graph
orders and the joint powers, and fixes the strict response-square projection. -/
theorem newton_binding_bounds (c : Constants) {J₀ : ℝ} (hJ : 0 ≤ J₀) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N),
      NewtonPlacementBounds c (QG.Scalar.Binding.PrivateBinding.bind T).map J₀ := by
  filter_upwards [SquareCap.eventually_markedSquareProjection c hJ] with N hProjection
  intro τ sched T
  let U := (QG.Scalar.Binding.PrivateBinding.bind T).map
  let K := max 6 (1 / ExcessCount.rowSlope c ^ 5)
  have h₆ : 6 ≤ K := le_max_left _ _
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 6).trans h₆
  have hFixed (v : completedHilbert.E) (hv : ExcessCount (elementaryInputs c).witness 5 K v) :
      U v = v := ExcessCount.markedBinding T hv le_rfl (le_max_right _ _) h₆
  have hGrowth := CutGrowth.binding T.chains
  have hEnergy := (elementaryBoundary c).free.positive
  refine ⟨fun _ hq => hGrowth.forward.same hEnergy hq,
    fun _ hq => hGrowth.inverse.raised hEnergy hq, ?_, fun v => (hProjection T v).2.2.2⟩
  exact ⟨CutGrowth.number (x := (elementaryInputs c).witness) hGrowth.forward
      (by norm_num) (by decide) hK hFixed,
    CutGrowth.number (x := (elementaryInputs c).witness) hGrowth.inverse
      (by norm_num) (by decide) hK (fun v hv => U.symm_apply_eq.mpr (hFixed v hv).symm)⟩

end QG.Scalar.Laboratory
