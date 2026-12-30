import QG.Scalar.Integration.Placement.RegisteredClockOrbit
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

/-! Momentum support of the actual registered clock blocks in stopped
coordinates, before the relative field map and the two-column expansion. -/

noncomputable section

namespace QG.Scalar.Integration

open MeasureTheory ScalarModel ScalarModel.BH ScalarModel.Null Witness Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

private theorem registeredLateInput_eq (u : completedHilbert.E) :
    let f := registeredFactors F p o
    ScalarModel.BH.IdleLaw.lateInput f u = f.occupied ((stoppedCut F q s).J.symm u) := by
  intro f
  have hInv : f.occupied.symm (ScalarModel.BH.IdleLaw.lateInput f u) = f.stopped.symm u :=
    f.stopped.injective ((QG.Scalar.Microscopic.stopped_occupied_inverse (f := f) u).trans
      (f.stopped.apply_symm_apply u).symm)
  exact f.occupied.symm.injective (hInv.trans (f.occupied.symm_apply_apply _).symm)

variable {C : RegisteredCollapseChoices F p o}

section Placement

variable {radius : Radius} {cal : Body.Calibration radius}
    {M : Body.Assignment (registeredFactors F p o) cal}
    {T : Canonical.BH.IdleLaw.Table C.collapse}

/-- The exact old clock blocks sum in stopped coordinates. Each is supported
in the closed momentum event from the full high-clock placement. -/
theorem registeredOldClockMomentumOnPlacement (D : Canonical.BH.IdleLaw.Placement M T)
    (high : ∀ j ≥ C.collapse.clock.s.floor, ∀ u : (C.collapse.clock.H j).E,
      QG.Scalar.Binding.RowMomentum.cut (finalCut F p o) (Metric.closedBall 0 (r j / 50))
        (C.collapse.clock.put j u) = C.collapse.clock.put j u)
    (u : completedHilbert.E) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    let a : completedHilbert.E := (stoppedCut F q s).J.symm u
    let old := fun j => f.occupied.symm (D.Q j (f.occupied a))
    HasSum old (D.oldImage.image a) ∧
      ∀ j, QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) (old j) = old j := by
  intro x f a old
  have hSum := registeredLateProjection_hasSumOnPlacement F p o D (f.occupied a)
  simp only [← registeredLateProjection_eqOnPlacement F p o D] at hSum
  change HasSum (fun j => D.Q j (f.occupied a))
    (f.occupied (D.oldImage.image (f.occupied.symm (f.occupied a)))) at hSum
  have hOld := hSum.mapL (unitaryOp f.occupied.symm)
  change HasSum old
    (f.occupied.symm (f.occupied (D.oldImage.image (f.occupied.symm (f.occupied a))))) at hOld
  have hTarget : f.occupied.symm
      (f.occupied (D.oldImage.image (f.occupied.symm (f.occupied a)))) =
        D.oldImage.image a :=
    (f.occupied.symm_apply_apply _).trans
      (congrArg D.oldImage.image (f.occupied.symm_apply_apply a))
  refine ⟨hTarget ▸ hOld, ?_⟩
  intro j
  let U := Metric.closedBall (0 : Space3) (r j / 50)
  let v := D.Q j (f.occupied a)
  have hv : QG.Scalar.Binding.RowMomentum.cut x U v = v := by
    simp only [v, D.fullLate]
    exact QG.Scalar.Microscopic.lateBlock_momentumCut C.collapse.clock j Metric.isClosed_closedBall.measurableSet
      (high j) _
  have hOcc : x.θ.boundary.symmetry.equivariant f.occupied := f.symmetries _ (by simp)
  change QG.Scalar.Binding.RowMomentum.cut x U (f.occupied.symm v) = f.occupied.symm v
  apply f.occupied.injective
  rw [QG.Scalar.Microscopic.momentumCut_equivariant f.occupied hOcc Metric.isClosed_closedBall.measurableSet,
    f.occupied.apply_symm_apply, hv]

/-- Either exact emission reserve momentum test fixes every stopped clock
block. Applying the registered relative map to these tested blocks gives the
installed final components and preserves their exact sum and remainder. -/
theorem registeredClockEmissionOrbitOnPlacement (D : Canonical.BH.IdleLaw.Placement M T)
    (high : ∀ j ≥ C.collapse.clock.s.floor, ∀ u : (C.collapse.clock.H j).E,
      QG.Scalar.Binding.RowMomentum.cut (finalCut F p o) (Metric.closedBall 0 (r j / 50))
        (C.collapse.clock.put j u) = C.collapse.clock.put j u)
    (side i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (t : ℝ) (v : Letters.E) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    let u : completedHilbert.E := Canonical.BH.IdleLaw.actualAt C.A i hR t v
    let a : completedHilbert.E := (stoppedCut F q s).J.symm u
    let b : completedHilbert.E := D.oldImage.image a
    let old := fun j => f.occupied.symm (D.Q j (f.occupied a))
    let tested := fun j =>
      QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (side, j))) (old j)
    (∀ j, tested j = old j ∧
      F.relative.map (tested j) = Canonical.BH.IdleLaw.component D C.A i hR j t v) ∧
    HasSum (fun j => F.relative.map (tested j)) (F.relative.map b) ∧
    ‖Sub.sub u (x.J (F.relative.map b))‖ = ‖Sub.sub a b‖ := by
  intro x f u a b old tested
  have hClosed := (registeredOldClockMomentumOnPlacement F p q o s D high u).2
  have hInput : ScalarModel.BH.IdleLaw.lateInput f u = f.occupied a :=
    registeredLateInput_eq F p q o s u
  have hBlocks (j : ℕ) : tested j = old j ∧
      F.relative.map (tested j) = Canonical.BH.IdleLaw.component D C.A i hR j t v := by
    have hFixed : tested j = old j :=
      QG.Scalar.Microscopic.momentumCut_of_subset Metric.isClosed_closedBall.measurableSet Metric.isOpen_ball.measurableSet
        (QG.Scalar.Microscopic.EmissionBanks.closedClockBall_subset (side, j)) (hClosed j)
    refine ⟨hFixed, ?_⟩
    rw [hFixed]
    let late := D.Q j (f.occupied a)
    have hRelative : F.relative.map (old j) =
        (x.J.symm (f.stopped (f.occupied.symm late)) : completedHilbert.E) :=
      (registeredStoppedToFinal F p q o s (old j)).1.symm
    refine hRelative.trans ?_
    have hLate : Canonical.BH.IdleLaw.late D C.A i hR j t v = late :=
      congrArg (D.Q j) hInput
    have hProj : D.Q j late = late := DFunLike.congr_fun (D.late j).2 (f.occupied a)
    change x.J.symm (f.stopped (f.occupied.symm late)) =
      f.occupied.symm (D.cosine j (Canonical.BH.IdleLaw.late D C.A i hR j t v)) +
        D.second j (D.sine j (Canonical.BH.IdleLaw.late D C.A i hR j t v))
    rw [hLate]
    exact (congrArg (fun w => x.J.symm (f.stopped (f.occupied.symm w))) hProj).symm.trans
      (D.assigned j late)
  have hOrbit := registeredClockOrbitOnPlacement F p q o s D i hR t v
  exact ⟨hBlocks, hOrbit.1.congr_fun (fun j => (hBlocks j).2), hOrbit.2⟩

end Placement

theorem registeredOldClockMomentum (D : InstalledChoices C)
    (high : ∀ j ≥ C.collapse.clock.s.floor, ∀ u : (C.collapse.clock.H j).E,
      QG.Scalar.Binding.RowMomentum.cut (finalCut F p o) (Metric.closedBall 0 (r j / 50))
        (C.collapse.clock.put j u) = C.collapse.clock.put j u)
    (u : completedHilbert.E) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    let a : completedHilbert.E := (stoppedCut F q s).J.symm u
    let old := fun j => f.occupied.symm (D.placement.Q j (f.occupied a))
    HasSum old (D.placement.oldImage.image a) ∧
      ∀ j, QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) (old j) = old j :=
  registeredOldClockMomentumOnPlacement F p q o s D.placement high u

theorem registeredClockEmissionOrbit (D : InstalledChoices C)
    (high : ∀ j ≥ C.collapse.clock.s.floor, ∀ u : (C.collapse.clock.H j).E,
      QG.Scalar.Binding.RowMomentum.cut (finalCut F p o) (Metric.closedBall 0 (r j / 50))
        (C.collapse.clock.put j u) = C.collapse.clock.put j u)
    (side i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (t : ℝ) (v : Letters.E) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    let u : completedHilbert.E := Canonical.BH.IdleLaw.actualAt C.A i hR t v
    let a : completedHilbert.E := (stoppedCut F q s).J.symm u
    let b : completedHilbert.E := D.placement.oldImage.image a
    let old := fun j => f.occupied.symm (D.placement.Q j (f.occupied a))
    let tested := fun j =>
      QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (side, j))) (old j)
    (∀ j, tested j = old j ∧
      F.relative.map (tested j) = Canonical.BH.IdleLaw.component D.placement C.A i hR j t v) ∧
    HasSum (fun j => F.relative.map (tested j)) (F.relative.map b) ∧
    ‖Sub.sub u (x.J (F.relative.map b))‖ = ‖Sub.sub a b‖ :=
  registeredClockEmissionOrbitOnPlacement F p q o s D.placement high side i hR t v

end QG.Scalar.Integration
