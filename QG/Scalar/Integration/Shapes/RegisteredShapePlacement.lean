import QG.Scalar.Integration.Shapes.RegisteredShapeFamily
import QG.Scalar.Integration.Shapes.RegisteredShapeColumn
import QG.Scalar.Integration.Shapes.RegisteredShapePlaced
import QG.Scalar.Integration.Shapes.RegisteredShapeWave
import QG.Scalar.Integration.Shapes.RegisteredShapeTensor

/-! Place every residual of the original polygon enclosure. Neither the
space of coefficients nor the choice of shape at positive depth uses
the registration or the later feed. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionSpace (Residual Placed signed)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight OrderedCoordinates)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows clockFree_iff_fixed)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ReadsTT ScalarClockBand)
open private tensor_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

namespace Family

variable {active : ScalarModel.BH.IdleLaw.Setting → Prop} {n first : ℕ}
    (D : Family active n first) (q : Fin n)
    (floor : ∀ t : {s // active s}, first ≤ t.val.1) (t : {s // active s})
    {c : Constants} (x : Realized c)

local notation "A" => D.chart q floor t

theorem geometry :
    (∀ odd j, AEMeasurable (fun a : Row => (A).pole a.shape j)
      ((rows frameHaar odd).restrict ((A).domain odd))) ∧
    (∀ z odd, MeasurableSet (branchSet A z odd)) ∧
    (∀ odd, AEMeasurable (jacobianWeight A) ((rows frameHaar odd).restrict ((A).domain odd))) ∧
    ReadsTT A ∧ ScalarClockBand A ∧ OrderedCoordinates (x := x) A := by
  have band := QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen.scalarClockBand_of_index A
    (D.scalarFloor.trans (floor t))
  obtain ⟨ι, countable, P, i, window, eq⟩ := D.physical q floor t
  rw [eq] at band ⊢
  have hJ := QG.Scalar.Microscopic.PhysicalPolygonCarrier.jacobianWeight_aemeasurable P i window frameHaar_uniform
  refine ⟨fun _ j => (QG.Scalar.Microscopic.PhysicalPolygonCarrier.pole_measurable P i window frameHaar_uniform j).aemeasurable,
    QG.Scalar.Microscopic.PhysicalPolygonCarrier.branchSet_measurable P i window frameHaar_uniform, hJ,
    QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.carrier_readsTT P i window frameHaar_uniform, band, ?_⟩
  exact ⟨hJ, QG.Scalar.Microscopic.PhysicalPolygonReconstruction.determines _⟩

end Family

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} [IsProbabilityMeasure μ] {A : Chart s μ shape} {p : Packed s}
    {b : Radius} {price : ScalarModel.BH.Body.Calibration b} {initial : ℕ} {τ C : ℝ}
    (d : Mesh s) (hw : Windows s C) (uniform : uniformFrames μ)
    (pole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (sets : ∀ z odd, MeasurableSet (branchSet A z odd))
    (jac : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (tt : ReadsTT A) (band : ScalarClockBand A)

include hw uniform in
private theorem exists_section (z : ScalarModel.BH.IdleLaw.Slot)
    (wave : ℝ → Shape41 → ℂ)
    (mem : MemLp (fun y : ℝ × Shape41 => wave y.1 y.2) 2 (volume.prod volume))
    (fibre : ∀ᵐ y : ℝ × Shape41 ∂volume.prod volume, wave y.1 y.2 ≠ 0 →
      A.armAt y.2 = arm z ∧ A.hasCoordinates y.2 y.1)
    (F : Mat3 × Space3 → x.H.E) (hF : Residual x price s μ initial d.partner τ C F) :
    ∃ U : Lp x.H.E 2 (polygonMeasure μ),
      (⇑U =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
        wave y.2.2.1 y.2.2.2 • F (y.1, y.2.1)) ∧
      (∀ᵐ y ∂polygonMeasure μ, U y ≠ 0 →
        A.armAt y.2.2.2 = arm z ∧ A.hasScalarFiber y.1 y.2.1 y.2.2.1 y.2.2.2) ∧
      ∀ᵐ y ∂polygonMeasure μ, ClockFree x s (U y) := by
  let ν := (volume : Measure ℝ).prod (volume : Measure Shape41)
  let tensor (y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base) := wave y.2.2.1 y.2.2.2 • F (y.1, y.2.1)
  have regroup : MeasurePreserving
      (fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base => ((y.1, y.2.1), y.2.2)) (polygonMeasure μ)
      ((μ.prod (volume : Measure Space3)).prod ν) :=
    (measurePreserving_prodAssoc μ (volume : Measure Space3) ν).symm
  have lp : MemLp tensor 2 (polygonMeasure μ) :=
    (tensor_memLp hF.1 mem).comp_measurePreserving regroup
  let U := lp.toLp tensor
  have hU : ⇑U =ᵐ[polygonMeasure μ] tensor := lp.coeFn_toLp
  have hy := regroup.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd
    (μ := μ.prod (volume : Measure Space3))).ae fibre)
  have hg := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := (volume : Measure Space3).prod ν)).ae uniform.2.1
  have hp := regroup.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst
    (μ := μ.prod (volume : Measure Space3)) (ν := ν)).ae hF.2)
  have source : ∀ᵐ y ∂polygonMeasure μ, U y ≠ 0 →
      A.armAt y.2.2.2 = arm z ∧ A.hasScalarFiber y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    filter_upwards [hU, hy, hg, hp] with y hu hy hg hp hn
    rw [hu] at hn
    obtain ⟨left, right⟩ := smul_ne_zero_iff.mp
      (show wave y.2.2.1 y.2.2.2 • F (y.1,y.2.1) ≠ 0 from hn)
    obtain ⟨arm_eq, coords⟩ := hy left
    have hP : ‖y.2.1‖ ≤ r s.1 ^ (3 / 4 : ℝ) := by
      by_contra bad
      apply right
      apply QG.Scalar.Scattering.wave_extensionality x.F
      intro m
      have zero := (fockSections x).wave_smul m (0 : ℂ) (F (y.1,y.2.1))
      filter_upwards [hp m, zero] with k hk hz
      funext σ
      have vanish : x.F.wave m (F (y.1,y.2.1)) k σ = 0 :=
        not_ne_iff.mp fun h => bad (hk σ h).1
      rw [vanish]
      simpa only [fockSections, zero_smul, Pi.zero_apply] using (congrFun hz σ).symm
    exact ⟨arm_eq, coords y.2.1 hP y.1 hg⟩
  have hs := regroup.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := μ.prod (volume : Measure Space3)) (ν := ν)).ae
      (QG.Scalar.Microscopic.PhysicalPolygonCopyResidual.clockFree hw hF))
  have clear : ∀ᵐ y ∂polygonMeasure μ, ClockFree x s (U y) := by
    filter_upwards [hU, hs] with y hu he
    change ClockFree x s (F (y.1,y.2.1)) at he
    rw [hu]
    apply (clockFree_iff_fixed _).2
    dsimp only [tensor]
    rw [map_smul, (clockFree_iff_fixed _).1 he]
  exact ⟨U, hU, source, clear⟩

include hw uniform pole sets jac tt band in
/-- Both physical branches and the tensor representative on the preselected
Haar chart. The residual quantifier is the full one of EmissionSpace. -/
theorem exists_placed (M : Shapes A p) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : Canonical.PartnerFrame.Signs) (j : Fin p.n) (rev : Bool)
    (key : MemLp (p.key j) 2 volume)
    (supp : ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve s / 2) (2 * reserve s) → p.key j ζ = 0)
    (F : Mat3 × Space3 → x.H.E) (hF : Residual x price s μ initial d.partner τ C F) :
    let wave := signed M d z e j rev
    ∃ (v : x.H.E) (U : Lp x.H.E 2 (polygonMeasure μ)),
      (⇑U =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
        wave y.2.2.1 y.2.2.2 • F (y.1, y.2.1)) ∧
      Column x A z U v ∧ Placed x A wave F v := by
  intro wave
  have fibre := signed_fibre M d z e j rev supp
  obtain ⟨U, hU, source, clear⟩ := exists_section d hw uniform z wave
    (signed_memLp M d z e j rev key) fibre F hF
  obtain ⟨v, column⟩ := exists_column x A z U source clear band pole (sets z) jac
  exact ⟨v, U, hU, column, column.placed F wave hU
    (fibre.mono fun _ h hn => (h hn).1) jac tt band⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
