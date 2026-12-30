import QG.Scalar.Integration.Shapes.RegisteredShapeForward
import QG.Scalar.Integration.Shapes.RegisteredShapeInsert

/-! The literal finite forward sum at a raw slot has a single physical
column in the span of the original forward placements. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionSpace (Residual Placed signed)
open EmissionRadial (slotWave)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ScalarClockBand)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows clockFree_iff_fixed)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (q : D.Key) [IsProbabilityMeasure (D.μ q)]

/-- Insert the full signed forward coefficient at a single slot. Each
summand is a forward placement with its own admitted residual. -/
theorem exists_forward_sum
    (hw : Windows (D.s q) (D.C q)) (band : ScalarClockBand (D.chart q))
    (keys : ∀ j, MemLp ((D.packed q).key j) 2 volume ∧
      ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve (D.s q) / 2) (2 * reserve (D.s q)) →
        (D.packed q).key j ζ = 0)
    (z : ScalarModel.BH.IdleLaw.Slot)
    (F : PartnerFrame.Signs → Fin (D.packed q).n → Lp x.H.E 2 ((D.μ q).prod (volume : Measure Space3)))
    (hF : ∀ e j, Residual x QG.Scalar.Binding.radiusCalibration (D.s q) (D.μ q) (D.initial q) (D.mesh q).partner
      (D.τ q) (D.C q) ⇑(F e j))
    (U : Lp x.H.E 2 (polygonMeasure (D.μ q)))
    (hU : ∀ᵐ y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base ∂polygonMeasure (D.μ q),
      U y = ∑ e, ∑ j, slotWave (D.shapes q) (D.mesh q) z e j y.2.2.1 y.2.2.2 • F e j (y.1, y.2.1)) :
    ∃ v, ShapeGrid.Column x (D.chart q) z U v ∧ v ∈ Submodule.span ℂ (D.forward q) := by
  have geometry :
      (∀ odd j, AEMeasurable (fun a : Row => (D.chart q).pole a.shape j)
        ((rows (D.μ q) odd).restrict ((D.chart q).domain odd))) ∧
      (∀ z odd, MeasurableSet (branchSet (D.chart q) z odd)) := by
    obtain ⟨ι, countable, P, i, window, eq⟩ := D.physical q
    rw [eq]
    exact ⟨fun _ j => (QG.Scalar.Microscopic.PhysicalPolygonCarrier.pole_measurable P i window (D.uniform q) j).aemeasurable,
      QG.Scalar.Microscopic.PhysicalPolygonCarrier.branchSet_measurable P i window (D.uniform q)⟩
  obtain ⟨pole, sets⟩ := geometry
  let jac := (D.ordered q).jacobianMeasurable
  let Index := PartnerFrame.Signs × Fin (D.packed q).n
  have terms (i : Index) : ∃ (v : x.H.E) (V : Lp x.H.E 2 (polygonMeasure (D.μ q))),
      (∀ᵐ y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base ∂polygonMeasure (D.μ q),
        V y = slotWave (D.shapes q) (D.mesh q) z i.1 i.2 y.2.2.1 y.2.2.2 • F i.1 i.2 (y.1, y.2.1)) ∧
      ShapeGrid.Column x (D.chart q) z V v ∧
      Placed x (D.chart q) (signed (D.shapes q) (D.mesh q) z i.1 i.2 false) ⇑(F i.1 i.2) v :=
    ShapeGrid.exists_placed (D.mesh q) hw (D.uniform q) pole sets jac (D.readsTT q) band
      (D.shapes q) z i.1 i.2 false (keys i.2).1 (keys i.2).2 (F i.1 i.2) (hF i.1 i.2)
  choose w V hV column placed using terms
  have pointwise : ∀ᵐ y ∂polygonMeasure (D.μ q), U y = ∑ i, V i y := by
    filter_upwards [hU, ae_all_iff.mpr hV] with y hy hV
    calc
      U y = ∑ i : Index, slotWave (D.shapes q) (D.mesh q) z i.1 i.2 y.2.2.1 y.2.2.2 •
          F i.1 i.2 (y.1, y.2.1) := hy.trans (Fintype.sum_prod_type (fun i : Index =>
            slotWave (D.shapes q) (D.mesh q) z i.1 i.2 y.2.2.1 y.2.2.2 • F i.1 i.2 (y.1, y.2.1))).symm
      _ = _ := Finset.sum_congr rfl fun i _ => (hV i).symm
  have hSource : ∀ᵐ y ∂polygonMeasure (D.μ q), U y ≠ 0 →
      (D.chart q).armAt y.2.2.2 = arm z ∧
        (D.chart q).hasScalarFiber y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    filter_upwards [pointwise, ae_all_iff.mpr (fun i => (column i).source)] with y hy hsource hne
    rw [hy] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hsource i hi
  let ν := (volume : Measure ℝ).prod (volume : Measure Shape41)
  have regroup : MeasurePreserving
      (fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base => ((y.1, y.2.1), y.2.2)) (polygonMeasure (D.μ q))
      (((D.μ q).prod (volume : Measure Space3)).prod ν) :=
    (measurePreserving_prodAssoc (D.μ q) (volume : Measure Space3) ν).symm
  have hClearTerm (i : Index) :
      ∀ᵐ y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base ∂polygonMeasure (D.μ q), ClockFree x (D.s q) (F i.1 i.2 (y.1, y.2.1)) :=
    regroup.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (D.μ q).prod (volume : Measure Space3)) (ν := ν)).ae
        (QG.Scalar.Microscopic.PhysicalPolygonCopyResidual.clockFree hw (hF i.1 i.2)))
  have hClear : ∀ᵐ y ∂polygonMeasure (D.μ q), ClockFree x (D.s q) (U y) := by
    filter_upwards [pointwise, ae_all_iff.mpr hV, ae_all_iff.mpr hClearTerm] with y hy hV hclear
    apply (clockFree_iff_fixed _).2
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hV i, map_smul, (clockFree_iff_fixed _).1 (hclear i)]
  obtain ⟨v, hv⟩ := ShapeGrid.exists_column x (D.chart q) z U hSource hClear band pole (sets z) jac
  obtain ⟨T, _, hT⟩ := ShapeGrid.exists_insertion x (D.chart q) jac pole
  have hCoe : U = ∑ i, V i := by
    apply Lp.ext
    filter_upwards [pointwise, Lp.coeFn_finsetSum Finset.univ V] with y hy hsum
    exact hy.trans (by simpa only [Finset.sum_apply] using hsum.symm)
  have hPlaced : v = ∑ i, w i := by
    rw [← hT z U v hv, hCoe, map_sum]
    exact Finset.sum_congr rfl fun i _ => hT z (V i) (w i) (column i)
  refine ⟨v, hv, ?_⟩
  rw [hPlaced]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨⇑(F i.1 i.2), hF i.1 i.2, z, i.1, i.2, placed i⟩

end QG.Scalar.Integration.RegisteredEmission.RawCopies
