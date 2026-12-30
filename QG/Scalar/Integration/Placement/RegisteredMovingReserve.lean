import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInstallation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveInstall
import QG.Scalar.Integration.Placement.RegisteredBindingGraph
import QG.Scalar.Integration.Placement.RegisteredClockOrbit

/-! The attached moving reserve in the registered marker, occupied placement and state choices. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson Approximation Canonical
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingReserveInstall (fixedInputs)

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}

local notation "x₀" => finalCut F p o
local notation "f₀" => registeredFactors F p o

/-- The actual cells, charts and energy enclosure at one common floor for the
registered realization. -/
structure RegisteredMovingReserve (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (j : ℕ) (C τ : ℝ) where
  supply : QG.Scalar.Binding.MovingRowSet.Supply radiusCalibration (QG.Scalar.Binding.GlobalTableSpectrum.floor j) C τ
  charts : QG.Scalar.Binding.MovingRowSet.Charts (finalCut F p o) supply
  enclosure : QG.Scalar.Binding.GlobalRowSpans.SectionEnergyEnclosure radiusCalibration (finalCut F p o)
    (radiusCalibration.κ ^ (-8 / 3 : ℝ)) j
  pricePositive : 0 < C
  lossRange : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048)

namespace RegisteredMovingReserve

variable {j : ℕ} {C τ : ℝ} (R : RegisteredMovingReserve F p o j C τ)

abbrev inputs : QG.Scalar.Binding.FixedCompression.Inputs radiusCalibration x₀ j :=
  fixedInputs x₀ R.supply R.charts R.enclosure

theorem eventually_exists (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    {C τ : ℝ} (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048)) :
    ∃ j₀, ∀ j ≥ j₀, Nonempty (RegisteredMovingReserve F p o j C τ) := by
  obtain ⟨j₀, h⟩ := QG.Scalar.Binding.MovingReserveInstall.eventually_fixedInputs (finalCut F p o)
    radiusCalibration hC hτ.2
  exact ⟨j₀, fun j hj => by
    obtain ⟨supply, charts, enclosure⟩ := h j hj
    exact ⟨⟨supply, charts, enclosure, hC, hτ⟩⟩⟩

/-- The same reserve projection and the fixed compression cuts respect physical mate. -/
theorem moving_mate : Function.Commute R.inputs.moving (x₀).θ.boundary.symmetry.mate :=
  QG.Scalar.Binding.MovingReserveInstall.mate_projection x₀ R.supply

theorem compressed_mate {U : Set ℝ} (hU : MeasurableSet U) :
    Function.Commute ((QG.Scalar.Binding.FixedCompression.spectrum R.inputs).P U) (x₀).θ.boundary.symmetry.mate :=
  QG.Scalar.Binding.FixedCompression.cut_mate R.inputs R.moving_mate hU

/-- Physical binding data on the fixed rows. -/
structure BindingData where
  chains : QG.Scalar.Binding.BindingChainAssembly.Inputs R.inputs
  installed : (f₀).binding = QG.Scalar.Binding.BindingChainAssembly.unitary chains
  unmoved : ∀ v, (f₀).occupied (R.inputs.fixed v) = R.inputs.fixed v ∧
    (f₀).finalMap (R.inputs.fixed v) = (f₀).stopped (R.inputs.fixed v)
  binSupport : QG.Scalar.Binding.BindingCompletionGraph.ExactBinSupport R.inputs chains.head
  graph : QG.Scalar.Binding.BindingTrueGraph.OrdinaryDefect x₀ R.inputs.fixed
    (QG.Scalar.Binding.FixedCompression.spectrum R.inputs) (unitaryOp (f₀).binding)
    (((f₀).placement.trans (f₀).regular).trans (f₀).radial)

variable {R} (K : R.BindingData)

include K in
theorem BindingData.rapid : QG.Scalar.Binding.RapidFixedPriceGraph x₀ R.inputs.fixed
    (QG.Scalar.Binding.FixedCompression.spectrum R.inputs) := by
  have hMap : (x₀).energyMap = (f₀).particle.symm.trans (f₀).radial := rfl
  have hFinal : (x₀).J = (f₀).finalMap := rfl
  have hPhysical := (QG.Scalar.Binding.BindingTrueGraph.rapid_factors_iff x₀ f₀ hMap R.inputs.fixed
    (QG.Scalar.Binding.FixedCompression.spectrum R.inputs) (unitaryOp (f₀).binding)).mpr K.graph
  exact QG.Scalar.Binding.BindingInstallation.rapid K.chains K.installed hFinal K.unmoved K.binSupport hPhysical

abbrev BindingData.completion : QG.Scalar.Binding.FixedCompression.Completion R.inputs f₀ :=
  QG.Scalar.Binding.BindingChainAssembly.completion K.chains K.installed K.unmoved K.rapid

abbrev BindingData.marker : Body.Assignment f₀ radiusCalibration :=
  QG.Scalar.Binding.FixedCompression.assignment R.inputs K.completion

def BindingData.binding : BindingRanges.Binding K.marker :=
  QG.Scalar.Binding.BindingChainAssembly.assemble K.chains K.installed K.unmoved K.rapid

def BindingData.product : MovingProduct.Product K.marker :=
  QG.Scalar.Binding.MovingReserveInstall.assignedProduct x₀ R.supply R.charts R.enclosure K.completion
    R.pricePositive R.lossRange

theorem BindingData.projection_eq : K.marker.moving =
    QG.Scalar.Binding.MovingReserveSum.projection (QG.Scalar.Binding.MovingRowSet.attachment x₀ R.supply) := rfl

theorem BindingData.compressedGraph (v z : completedHilbert.E) :
    Graph K.marker.compressed.operator v z ↔
      HasSum (fun i => (K.binding.compression.fixed i * K.binding.compression.tableBlock i *
        K.binding.compression.fixed i) v) z :=
  K.binding.compression.sumGraph v z

section Placement

variable {D : RegisteredCollapseChoices F p o} {T : Canonical.BH.IdleLaw.Table D.collapse}
  (P : Canonical.BH.IdleLaw.Placement K.marker T)

/-- Any supplied binding completion on these canonical late heads has the placement's
original old-image projection. The registered occupied unitary identifies the two sums. -/
theorem BindingData.oldProjection_eq (M : QG.Scalar.Binding.MovingCompletion.Data (x₀).H)
    (hOccupied : QG.Scalar.Binding.MovingCompletion.unitary M = (f₀).occupied)
    (hLate : M.late.level 0 = QG.Scalar.Microscopic.lateProjection D.collapse.clock) :
    M.image = P.oldImage.image := by
  have hQ : M.late.level 0 = P.Q := hLate.trans
    (funext (registeredLateProjection_eqOnPlacement F p o P)).symm
  ext v
  have h := (QG.Scalar.Binding.MovingInstallation.original M hOccupied hQ ((f₀).occupied v)).unique
    (P.oldImage.original ((f₀).occupied v))
  rw [(f₀).occupied.symm_apply_apply] at h
  exact (f₀).occupied.injective h

/-- The literal binding projection gives the moving part of each original late column. -/
theorem BindingData.lateReserve_hasSum (j : ℕ) (v : completedHilbert.E) :
    HasSum (fun a => projector (K.product.row a).attach ((f₀).occupied.symm (P.Q j v)))
      (QG.Scalar.Binding.MovingReserveSum.projection (QG.Scalar.Binding.MovingRowSet.attachment x₀ R.supply)
        ((f₀).occupied.symm (QG.Scalar.Microscopic.lateProjection D.collapse.clock j v))) := by
  rw [← registeredLateProjection_eqOnPlacement F p o P j, ← K.projection_eq]
  exact K.product.rangeSum _

/-- The adjoints of the selected row attachments analyse the old head on the
actual placement's old-image projection and its original clock. -/
def BindingData.oldAnalysis
    (H : QG.Scalar.Binding.MovingOldAnalysis.Transfer K.product D.collapse.clock P.Q) :
    MovingProduct.Old P.oldImage K.product D.collapse.clock :=
  H.toOld P.oldImage

/-- The reached late column is fixed by the old-image projection. The attached
adjoint reads in its dyad sum give exactly its selected moving component. -/
theorem BindingData.reachedOldAnalysis
    (H : QG.Scalar.Binding.MovingOldAnalysis.Transfer K.product D.collapse.clock P.Q)
    (i : Bool) {ρ : ℝ} (hρ : D.A.first ≤ ρ) (j : ℕ) (t : ℝ) (v : Letters.E) :
    let late := Canonical.BH.IdleLaw.late P D.A i hρ j t v
    let old := K.oldAnalysis P H
    P.oldImage.image ((f₀).occupied.symm late) = (f₀).occupied.symm late ∧
      HasSum (fun a : MovingProduct.Cell => if a.dyad = j then
        (K.product.row a).attach (old.analyse a
          (QG.Scalar.Binding.MovingOldAnalysis.blockRead D.collapse.clock a.dyad late)) else 0)
        (K.marker.moving ((f₀).occupied.symm late)) := by
  let input := ScalarModel.BH.IdleLaw.lateInput f₀ (Canonical.BH.IdleLaw.actualAt D.A i hρ t v)
  exact ⟨P.oldImage.onBlock P.late P.apart j input, (K.oldAnalysis P H).good j input⟩

section ReleasedFibre

variable (L : Canonical.BH.IdleLaw.Chart P) (E : Canonical.BH.IdleLaw.Link P L)
  (ρ : ℝ)

local notation "ℰ" => E.input.released.placement ρ

/-- The physical complementary reads, their coefficient identification on both
signs, and the working support and shear of this same released placement. -/
structure BindingData.ReleaseData where
  complement : QG.Scalar.Binding.MovingReleaseFibre.Complement K.product ℰ
  actual : ∀ (v : completedHilbert.E) (side : Bool), ∀ᵐ z : ℝ × Space3 ∂volume,
    ∀ᵐ e : Front.Fine × ℝ ∂((ℰ).labelMeasure.prod volume),
      let read := if side then (ℰ).output else (ℰ).reflected
      let mate := (x₀).θ.boundary.symmetry.mate
      let working := if side then (ℰ).working v else mate ((ℰ).working (mate v))
      read.read working (e.1, z.1, e.2, z.2) =
        ∑ parity : Bool,
          let a := MovingProduct.Cell.fromRead e.1 e.2 side parity
          let u := (K.product.row a).attach.toContinuousLinearMap.adjoint working
          a.phase QG.Scalar.Binding.radius.b z.1 • complement.fibre a ((K.product.row a).product.fibre u z.1 z.2) e
  supported : K.marker.moving * (ℰ).working = (ℰ).working
  shear : (ℰ).shear = QG.Scalar.Binding.radius.b

/-- Complete the release coordinates on the installed moving product and
the released placement of the original link. -/
def BindingData.releaseCoordinates (G : K.ReleaseData P L E ρ) :
    MovingProduct.ReleaseCoordinates K.product ℰ :=
  G.complement.toReleaseCoordinates G.actual G.supported G.shear

set_option maxHeartbeats 800000 in
/-- On the actual reached late stock, the two signed reads use the same physical
release and the adjoints of the selected attachments in the completed fibres. -/
theorem BindingData.reachedSignedRelease
    (G : K.ReleaseData P L E ρ) (i side : Bool) (hρ : D.A.first ≤ ρ)
    (j : ℕ) (t : ℝ) (v : Letters.E) :
    let stock := (f₀).occupied.symm (Canonical.BH.IdleLaw.late P D.A i hρ j t v)
    let mate := (x₀).θ.boundary.symmetry.mate
    let working := if side then (ℰ).working stock else mate ((ℰ).working (mate stock))
    let read := if side then (ℰ).output else (ℰ).reflected
    P.oldImage.image stock = stock ∧ K.marker.moving working = working ∧
      ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ e : Front.Fine × ℝ ∂((ℰ).labelMeasure.prod volume),
        read.read working (e.1, z.1, e.2, z.2) =
          ∑ parity : Bool,
            let a := MovingProduct.Cell.fromRead e.1 e.2 side parity
            let u := (K.product.row a).attach.toContinuousLinearMap.adjoint working
            a.phase QG.Scalar.Binding.radius.b z.1 • (K.releaseCoordinates P L E ρ G).fibre a
              ((K.product.row a).product.fibre u z.1 z.2) e := by
  let input := ScalarModel.BH.IdleLaw.lateInput f₀ (Canonical.BH.IdleLaw.actualAt D.A i hρ t v)
  have hWorking (u : completedHilbert.E) : K.marker.moving ((ℰ).working u) = (ℰ).working u :=
    DFunLike.congr_fun G.supported u
  refine ⟨P.oldImage.onBlock P.late P.apart j input, ?_, (K.releaseCoordinates P L E ρ G).actual _ side⟩
  cases side
  · exact (R.moving_mate _).trans (congrArg (x₀).θ.boundary.symmetry.mate (hWorking _))
  · exact hWorking _

end ReleasedFibre

end Placement

/-- Preserve the linked placement and occupation when installing the moving product.
The old analysis and release are indexed by that product and the incidents of the link. -/
def BindingData.installedChoices {D : RegisteredCollapseChoices F p o}
    (rule : Admission.Rule x₀) (prior : Composite.Prior) (scale : Canonical.BH.Calibration.Ladder)
    {T : Canonical.BH.IdleLaw.Table D.collapse}
    (P : Canonical.BH.IdleLaw.Placement K.marker T) (L : Canonical.BH.IdleLaw.Chart P)
    (E : Canonical.BH.IdleLaw.Link P L) (hInput : E.input = D.incidents)
    (compatible : BindingRanges.Compatible K.binding P.oldChains P.laterVacancies)
    (old : MovingProduct.Old P.oldImage K.product D.collapse.clock)
    (release : MovingProduct.WorkingRelease K.product P.oldImage old E.input)
    (register : Body.RegisterMap x₀ D.reserve)
    (slots : MovingProduct.FreeSlots D.A D.incidents D.reserve register)
    (insertion : ResidualSlots.Comparison D.incidents register) : InstalledChoices D where
  rule := rule
  prior := prior
  scale := scale
  marker := K.marker
  binding := K.binding
  moving := K.product
  levels := T
  placement := P
  bindingPlacement := compatible
  movingOld := old
  movingRelease := hInput ▸ release
  movingRegister := register
  movingSlots := slots
  residualInsertion := insertion
  clock := L
  emission := E

/-- Complete the assignment/product part of microstates on the choices' exact
marker. The remaining state and receipt evidence uses the same occupied system. -/
theorem statesOfInstalledChoices {D : RegisteredCollapseChoices F p o}
    (J : InstalledChoices D) (e : Canonical.Background x₀) (S : History → Tangent)
    (hBare : BareSource.Calibration D.collapse QG.Scalar.Binding.radius)
    (hLoss : MassLoss D.collapse) (hPurification : Purification D.A QG.Scalar.Binding.radius)
    (hSave : Canonical.BH.Body.saved D.A D.reserve)
    (hTests : ∀ t, Canonical.BH.Body.tests D.collapse QG.Scalar.Binding.radius t e S)
    (hReceipt : Canonical.BH.Body.Receipt D.collapse radiusCalibration J.rule) :
    StatesClause (calibratedChoices e S J) := by
  exact ⟨⟨⟨⟨J.marker, J.binding, J.moving⟩⟩,
    ⟨QG.Scalar.Binding.radius_contacts.1, QG.Scalar.Binding.radius_contacts.2.1, hBare⟩,
    fun s _ => QG.Scalar.Binding.areaExponent c s, hLoss, hPurification, hSave, hTests⟩, hReceipt⟩

end RegisteredMovingReserve
end QG.Scalar.Integration
