import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledAnchorChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMarkedCut

/-! Measure-preserving separation of exterior modes from the unchanged
middle and spectator coordinates. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private countOneMode countOneMode_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private crossProduct from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots
open private installedCrossProduct_preserving from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledAnchorChart

abbrev ResponseCalibrationOutsideMode := Space3 × Spins 1

def responseCalibrationOutsideModeMeasure : Measure ResponseCalibrationOutsideMode := volume.prod Measure.count

instance : SigmaFinite responseCalibrationOutsideModeMeasure := by
  unfold responseCalibrationOutsideModeMeasure
  infer_instance

def responseCalibrationJoinOuter (n : ℕ) :
    (ResponseCalibrationOutsideMode × Modes n) ≃ᵐ Modes (1+n) :=
  (countOneMode.prodCongr (MeasurableEquiv.refl (Modes n))).trans (joinEquiv 1 n)

theorem responseCalibration_joinOuter_preserving (n : ℕ) :
    MeasurePreserving (responseCalibrationJoinOuter n)
      (responseCalibrationOutsideModeMeasure.prod (dm n)) (dm (1+n)) := by
  have h : (joinEquiv 1 n : Modes 1 × Modes n → Modes (1+n)) = Function.uncurry (@join 1 n) :=
    funext joinEquiv_apply
  exact (h.symm ▸ join_preserving 1 n).comp
      (countOneMode_preserving.prod (MeasurePreserving.id (dm n)))

abbrev ResponseCalibrationMiddleModes (k l m : ℕ) := (Modes l × Modes k) × Modes m

def responseCalibrationMiddleMeasure (k l m : ℕ) : Measure (ResponseCalibrationMiddleModes k l m) :=
  ((dm l).prod (dm k)).prod (dm m)

def responseCalibrationPositionRowChart (k l m : ℕ) :
    (ResponseCalibrationMiddleModes k l m × (ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode))
      ≃ᵐ ResponseCalibrationRowModes k l m :=
  (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm).trans
    (((crossProduct (A := ResponseCalibrationOutsideMode) (B := ResponseCalibrationOutsideMode)
      (C := Modes l) (D := Modes k)).prodCongr (MeasurableEquiv.refl (Modes m))).trans
      (((responseCalibrationJoinOuter l).prodCongr (responseCalibrationJoinOuter k)).prodCongr
        (MeasurableEquiv.refl (Modes m))))

theorem responseCalibration_positionRowChart_preserving (k l m : ℕ) :
    MeasurePreserving (responseCalibrationPositionRowChart k l m)
      ((responseCalibrationMiddleMeasure k l m).prod
        (responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure))
      (responseCalibrationRowMeasure k l m) := by
  let μ := responseCalibrationOutsideModeMeasure
  let ν := (dm l).prod (dm k)
  let τ := dm m
  have h₁ := (measurePreserving_prodAssoc (μ.prod μ) ν τ).symm MeasurableEquiv.prodAssoc
  have h₂ := measurePreserving_swap (μ := ν.prod τ) (ν := μ.prod μ)
  have h₃ := (installedCrossProduct_preserving μ μ (dm l) (dm k)).prod (MeasurePreserving.id τ)
  have h₄ := ((responseCalibration_joinOuter_preserving l).prod
    (responseCalibration_joinOuter_preserving k)).prod (MeasurePreserving.id τ)
  exact h₄.comp (h₃.comp (h₁.comp h₂))

theorem responseCalibration_positionRowChart_apply {k l m : ℕ}
    (z : ResponseCalibrationMiddleModes k l m)
    (q : ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode) :
    responseCalibrationPositionRowChart k l m (z,q) =
      ((responseCalibrationJoinOuter l (q.1,z.1.1),
        responseCalibrationJoinOuter k (q.2,z.1.2)),z.2) := rfl

end QG.Scalar.Fields
