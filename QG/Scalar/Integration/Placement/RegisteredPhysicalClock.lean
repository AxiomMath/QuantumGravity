import QG.Scalar.Integration.Placement.RegisteredClockRecoil
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry

/-! The signed clock placement on the actual paired registered maps. -/

noncomputable section

namespace QG.Scalar.Integration

open MeasureTheory ScalarModel ScalarModel.BH ScalarModel.Null Witness Boson QG.Approximation
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs factorUnitary)

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

variable {S : PhysicalSources (finalCut F p o)} {E : FactorInputs S}
    (A : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs E (registeredFactors F p o))

/-- The physical clock map can be used on the original registered boundary.
The image bands come from the same emission and occupied data in `A`. -/
def registeredPhysicalClockFactor (actions : QG.Scalar.Microscopic.PhysicalClockFactor.Actions A)
    (low : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.lowNumber (finalCut F p o) (QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (bands : ∀ j v, (finalCut F p o).F.energy.P (Set.Icc (a * r j) (b * r j))
      (QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) = QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) :
    FactorMap (elementaryBoundary c) :=
  QG.Scalar.Microscopic.PhysicalClockFactor.factorMapOfSourceBands A (elementaryBoundary c) actions rfl low ha hab bands

/-- Selecting this factor selects the original physical clock unitary. -/
theorem registeredPhysicalClockFactor_map (actions : QG.Scalar.Microscopic.PhysicalClockFactor.Actions A)
    (low : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.lowNumber (finalCut F p o) (QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (bands : ∀ j v, (finalCut F p o).F.energy.P (Set.Icc (a * r j) (b * r j))
      (QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) = QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v) :
    (registeredPhysicalClockFactor F p o A actions low ha hab bands).map = QG.Scalar.Microscopic.PhysicalClockFactor.unitary A :=
  rfl

include q s in
/-- The paired relative map acts on both clock columns through the exact
registered inverses of emission and occupation. -/
theorem registeredPhysicalClock_relativeColumns
    (emission : (registeredFactors F p o).emission = factorUnitary E)
    (clock : (registeredFactors F p o).clockRotation = QG.Scalar.Microscopic.PhysicalClockFactor.unitary A)
    (j : ℕ) (v w : completedHilbert.E) :
    let f := registeredFactors F p o
    let z := QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v + QG.Scalar.Microscopic.PhysicalClockFactor.image A j w
    F.relative.map (f.occupied.symm z) =
      f.occupied.symm (QG.Scalar.Microscopic.PhysicalClockFactor.cosine A j v - QG.Scalar.Microscopic.PhysicalClockFactor.sine A j w) +
        (A.defect j).second (QG.Scalar.Microscopic.PhysicalClockFactor.sine A j v + QG.Scalar.Microscopic.PhysicalClockFactor.cosine A j w) ∧
    f.emission.symm (f.occupied.symm (f.clockRotation.symm z)) =
      f.occupied.symm (QG.Scalar.Microscopic.PhysicalClockFactor.cosine A j v + QG.Scalar.Microscopic.PhysicalClockFactor.sine A j w) +
        (A.defect j).second (-QG.Scalar.Microscopic.PhysicalClockFactor.sine A j v + QG.Scalar.Microscopic.PhysicalClockFactor.cosine A j w) := by
  intro f z
  have h := QG.Scalar.Microscopic.PhysicalClockFactor.relative_columns A j v w
  have hRel := (registeredStoppedToFinal F p q o s (f.occupied.symm z)).2
  change F.relative.map (f.occupied.symm z) =
    f.emission.symm (f.occupied.symm (f.clockRotation (f.occupied (f.occupied.symm z)))) at hRel
  have hEmission : f.emission = factorUnitary E := emission
  have hClock : f.clockRotation = QG.Scalar.Microscopic.PhysicalClockFactor.unitary A := clock
  rw [f.occupied.apply_symm_apply, hEmission, hClock] at hRel
  refine ⟨hRel.trans h.1, ?_⟩
  rw [hEmission, hClock]
  exact h.2

variable {C : RegisteredCollapseChoices F p o}
    {radius : Radius} {cal : Body.Calibration radius}
    {M : Body.Assignment (registeredFactors F p o) cal}
    {T : Canonical.BH.IdleLaw.Table C.collapse}

/-- The paired registration supplies the final identification. The other
inputs name the original full late projectors, old image, enclosure and
shift data on the same occupied and emission factors. -/
def registeredPhysicalClockPlacementInputs
    (fullLate : ∀ j, QG.Scalar.Microscopic.PhysicalClockFactor.Q A j = QG.Scalar.Microscopic.lateProjection C.collapse.clock j)
    (oldImage : Canonical.LateRanges.OldImage M (QG.Scalar.Microscopic.PhysicalClockFactor.Q A))
    (oldTrim : ∀ j v, QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v = v → Canonical.LateRanges.pastTrim C.collapse.clock j v →
      M.moving ((registeredFactors F p o).occupied.symm v) = 0)
    (oldChains : Canonical.BindingRanges.Moving oldImage)
    (labels : ∀ j v, QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v = v → ∀ᵐ y ∂(A.resolution j).law v, y.1.1 = j)
    (allowed : ∀ j v, ScalarModel.BH.IdleLaw.allowed (finalCut F p o) (r j) (QG.Scalar.Microscopic.PhysicalClockFactor.admitted A j v))
    (activated : ∀ y, A.angle y = Canonical.BH.IdleLaw.activated C.collapse T y.1 y.2)
    (emission : (registeredFactors F p o).emission = factorUnitary E)
    (clock : (registeredFactors F p o).clockRotation = QG.Scalar.Microscopic.PhysicalClockFactor.unitary A)
    (shifts : QG.Scalar.Microscopic.PhysicalClockFactor.ShiftInputs A) :
    QG.Scalar.Microscopic.PhysicalClockFactor.PlacementInputs A M T where
  fullLate j v := (DFunLike.congr_fun (fullLate j) v).trans (QG.Scalar.Microscopic.lateProjection_apply _ _ _)
  oldImage := oldImage
  oldTrim := oldTrim
  oldChains := oldChains
  labels := labels
  allowed := allowed
  activated := activated
  emission := emission
  clock := clock
  final := (registerPair F p q o s).1.2.2.2.1
  shifts := shifts

/-- The reference-date chart inputs are stated on the same resolution and
its positive original-band refinement. -/
structure RegisteredPhysicalClockChartInputs
    {C : RegisteredCollapseChoices F p o}
    (A : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs E (registeredFactors F p o)) where
  actions : QG.Scalar.Microscopic.PhysicalClockFactor.Actions A
  referenceDate : ℝ
  reduces : ∀ j U, MeasurableSet U →
    Commute (QG.Scalar.Microscopic.signedLateProjection C.collapse true j) ((A.resolution j).P U)
  negativeMate : ∀ j v, QG.Scalar.Microscopic.signedLateProjection C.collapse false j v =
    ScalarModel.BH.IdleLaw.mate (finalCut F p o)
      (QG.Scalar.Microscopic.signedLateProjection C.collapse true j (ScalarModel.BH.IdleLaw.mate (finalCut F p o) v))
  diagonal : ∀ j ≥ C.collapse.clock.s.floor, ∀ v U, MeasurableSet U →
    ((A.resolution j).law (QG.Scalar.Microscopic.initialLateProjection C.collapse j
      (ScalarModel.BH.IdleLaw.lateInput (registeredFactors F p o) v))).real U =
    (C.collapse.Y.μ referenceDate v).real {l | l.1 = j ∧
      (ScalarModel.BH.IdleLaw.key l, referenceDate - shift l) ∈ U}

/-- The installed chart uses the physical placement and extends the input
law from the reference date on that same resolution. -/
def registeredPhysicalClockChart (D : QG.Scalar.Microscopic.PhysicalClockFactor.PlacementInputs A M T)
    (H : RegisteredPhysicalClockChartInputs F p o (C := C) A) :
    Canonical.BH.IdleLaw.Chart (QG.Scalar.Microscopic.PhysicalClockFactor.placement A D) :=
  QG.Scalar.Microscopic.PhysicalClockFactor.chart A D H.actions H.referenceDate H.reduces H.negativeMate H.diagonal

/-- On the actual occupied input the original late blocks sum in stopped
coordinates. The moving recoil cut and both emission cuts fix those same
blocks, and their paired images sum to the selected final value. -/
theorem registeredPhysicalClock_recoil (D : QG.Scalar.Microscopic.PhysicalClockFactor.PlacementInputs A M T)
    (high : ∀ j ≥ C.collapse.clock.s.floor, ∀ u : (C.collapse.clock.H j).E,
      QG.Scalar.Binding.RowMomentum.cut (finalCut F p o) (Metric.closedBall 0 (r j / 50))
        (C.collapse.clock.put j u) = C.collapse.clock.put j u)
    (i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (t : ℝ) (v : Letters.E) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    let f := registeredFactors F p o
    let placement := QG.Scalar.Microscopic.PhysicalClockFactor.placement A D
    let u : completedHilbert.E := Canonical.BH.IdleLaw.actualAt C.A i hR t v
    let a : completedHilbert.E := y.J.symm u
    let b : completedHilbert.E := placement.oldImage.image a
    let old := fun j => f.occupied.symm (QG.Scalar.Microscopic.lateProjection C.collapse.clock j (f.occupied a))
    HasSum old b ∧
    (∀ j, QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Binding.MovingVacancyGeometry.recoilRadius j)) (old j) = old j) ∧
    (∀ side : Bool,
      let tested := fun j => QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (side, j))) (old j)
      (∀ j, tested j = old j ∧ F.relative.map (tested j) = Canonical.BH.IdleLaw.component placement C.A i hR j t v) ∧
      HasSum (fun j => F.relative.map (tested j)) (x.J.symm (y.J b))) ∧
    ‖Sub.sub u (y.J b)‖ = ‖Sub.sub a b‖ := by
  intro x y f placement u a b old
  have hQ (j : ℕ) : placement.Q j = QG.Scalar.Microscopic.lateProjection C.collapse.clock j :=
    registeredLateProjection_eqOnPlacement F p o placement j
  have hOld := registeredOldClockMomentumOnPlacement F p q o s placement high u
  have hSum : HasSum old b := by
    change HasSum (fun j => f.occupied.symm (QG.Scalar.Microscopic.lateProjection C.collapse.clock j (f.occupied a)))
      (placement.oldImage.image a)
    simpa only [hQ] using hOld.1
  have hClosed (j : ℕ) : QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) (old j) = old j := by
    simpa only [hQ] using hOld.2 j
  have hRel : (x.J.symm (y.J b) : completedHilbert.E) = F.relative.map b :=
    (registeredStoppedToFinal F p q o s b).1
  have hImage : (x.J (F.relative.map b) : completedHilbert.E) = y.J b :=
    (congrArg (fun z : completedHilbert.E => (x.J z : completedHilbert.E)) hRel).symm.trans
      (x.J.apply_symm_apply (y.J b))
  refine ⟨hSum, ?_, ?_, hImage ▸ (registeredClockOrbitOnPlacement F p q o s placement i hR t v).2⟩
  · intro j
    apply QG.Scalar.Microscopic.momentumCut_of_subset Metric.isClosed_closedBall.measurableSet
      Metric.isOpen_ball.measurableSet _ (hClosed j)
    intro z hz
    apply QG.Scalar.Binding.MovingVacancyGeometry.closedMomentum_subset_ball j
    simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hz
  · intro side
    have hOrbit := registeredClockEmissionOrbitOnPlacement F p q o s placement high side i hR t v
    refine ⟨by simpa only [hQ] using hOrbit.1, ?_⟩
    rw [hRel]
    change HasSum (fun j => F.relative.map (QG.Scalar.Binding.RowMomentum.cut x
      (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (side, j)))
        (f.occupied.symm (QG.Scalar.Microscopic.lateProjection C.collapse.clock j (f.occupied a)))))
      (F.relative.map (placement.oldImage.image a))
    simpa only [hQ] using hOrbit.2.1

end QG.Scalar.Integration
