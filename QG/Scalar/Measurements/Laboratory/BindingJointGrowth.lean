import QG.Scalar.Integration.Placement.RegisteredBindingGrowth
import QG.Scalar.Integration.Placement.RegisteredCountRows

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson QG.Scalar.Integration

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The two binding estimates for the laboratory price. On the sector
where the count exceeds the fifth-power threshold the binding fixes
the input, so the same threshold works in both directions. -/
theorem binding_joint_growth {c : Constants} {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N) :
    CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (QG.Scalar.Binding.PrivateBinding.bind T).map) 5 ∧
      CutGrowth (completedSectors.jointEnergy c.hbar 1)
        (unitaryOp (QG.Scalar.Binding.PrivateBinding.bind T).map.symm) (5/3 * 5) := by
  let x := (elementaryInputs c).witness
  let U := (QG.Scalar.Binding.PrivateBinding.bind T).map
  let K := max (6 : ℝ) (1 / ExcessCount.rowSlope c ^ (5 : ℕ))
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left _ _)
  have hFixed (v : completedHilbert.E) (hv : ExcessCount x 5 K v) : U v = v :=
    ExcessCount.markedBinding T hv le_rfl (le_max_right _ _) (le_max_left _ _)
  have hGrowth := CutGrowth.binding T.chains
  have hForward : CutGrowth x.F.energy (unitaryOp U) 1 := hGrowth.forward
  have hInverse : CutGrowth x.F.energy (unitaryOp U.symm) (5/3) := hGrowth.inverse
  have hOrder : (1 : ℕ) ≤ 5 := by decide
  refine ⟨?_, ?_⟩
  · have h := CutGrowth.joint (x := x) hForward le_rfl hOrder hK hFixed
    rw [one_mul] at h
    exact h
  · exact CutGrowth.joint (x := x) hInverse (by norm_num) hOrder hK
      (fun v hv => U.symm_apply_eq.mpr (hFixed v hv).symm)

end QG.Scalar.Measurements.Laboratory
