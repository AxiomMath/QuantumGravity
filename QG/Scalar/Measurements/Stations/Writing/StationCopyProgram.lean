import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Canonical.StationFlags

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Witness QG.Recognition QG.Canonical.StationFlags

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- The flag tune is the lift of its equipment rotation. -/
theorem stationCopyTune {L : ℝ} {B : Flag lab R key L}
    {cut program : Op lab.H} (P : ProgramFlip lab R B F cut program) :
    unitaryOp P.tune = lab.split.right.pull (unitaryOp
      (QG.Scalar.Integration.splitUnitary B.split P.rotation (LinearIsometryEquiv.refl ℂ _))) := by
  let V : Unitary lab.equipment lab.equipment :=
    QG.Scalar.Integration.splitUnitary B.split P.rotation (LinearIsometryEquiv.refl ℂ _)
  apply onTotal (pairTotal lab.split)
  rintro ⟨a, b⟩
  let E := pairWith (Records.swapLegs lab.split) a
  have hPair : (unitaryOp P.tune).comp E = (lab.split.right.pull (unitaryOp V)).comp E := by
    apply onTotal (pairTotal B.split)
    rintro ⟨u, v⟩
    change P.tune (lab.split.pair a (B.split.pair u v)) =
      lab.split.right.pull (unitaryOp V) (lab.split.pair a (B.split.pair u v))
    rw [P.action, lab.split.second]
    exact congrArg (lab.split.pair a) (QG.Scalar.Integration.splitUnitary_pair B.split P.rotation
      (LinearIsometryEquiv.refl ℂ _) u v).symm
  exact DFunLike.congr_fun hPair b

/-- Equipment retuning preserves commutation with the returned cut. -/
theorem stationCopyProgram {L : ℝ} {B : Flag lab R key L}
    {cut program : Op lab.H} (P : ProgramFlip lab R B F cut program)
    (D : Return lab T I G) (W : Op lab.H)
    (hw : ∀ X, Commute W (lab.split.right.pull X))
    (hc : Commute W (pullOp D.identify cut)) :
    Commute W (pullOp D.identify program) := by
  let V : Unitary lab.equipment lab.equipment :=
    QG.Scalar.Integration.splitUnitary B.split P.rotation (LinearIsometryEquiv.refl ℂ _)
  have hTune : unitaryOp P.tune = lab.split.right.pull (unitaryOp V) :=
    stationCopyTune P
  have hTuneSymm : unitaryOp P.tune.symm = lab.split.right.pull (unitaryOp V.symm) := calc
    _ = (unitaryOp P.tune).adjoint := P.tune.adjoint_eq_symm.symm
    _ = (lab.split.right.pull (unitaryOp V)).adjoint := congrArg _ hTune
    _ = lab.split.right.pull (unitaryOp V).adjoint :=
      (pullAdjoint lab.split.right.toOperation _).symm
    _ = _ := congrArg lab.split.right.pull V.adjoint_eq_symm
  have hMul (A C : Op lab.H) :
      pullOp D.identify (A * C) = pullOp D.identify A * pullOp D.identify C := by
    apply ContinuousLinearMap.ext
    intro v
    change D.identify.symm (A (C (D.identify v))) =
      D.identify.symm (A (D.identify (D.identify.symm (C (D.identify v)))))
    rw [D.identify.apply_symm_apply]
  rw [P.cutLaw]
  change Commute W (pullOp D.identify (unitaryOp P.tune * cut * unitaryOp P.tune.symm))
  simp only [hMul, hTune, hTuneSymm, D.equipment]
  exact ((hw (unitaryOp V)).mul_right hc).mul_right (hw (unitaryOp V.symm))

end QG.Scalar.Measurements.Stations
