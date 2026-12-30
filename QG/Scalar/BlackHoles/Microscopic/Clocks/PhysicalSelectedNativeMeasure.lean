import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedNativeFront
import QG.Scalar.BlackHoles.Binding.Occupation.NativePreplacement

/-! Install the front on the native release measure using its original carrier equality at
the anchor radius. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Binding
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalSelectedNativeFront

open PhysicalStationaryOpening (Family)
open QG.Scalar.Binding.NativeAmbient (Eligible Row)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {A : Family B} {key : Live B}

/-- The native carrier supplies finiteness and reversal on the actual
label measure at every active radius. Only the selected physical
section and common row covariance are needed at the feed boundary. -/
theorem exists_front_of_nativeCarrier
    (calibration : IncidentCalibration.OnInputs a)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))
    (hCarrier : (a.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure a.read σ hσ)
    (S : OrderedSections (A.table.atKey key)) (rows : SectionRead a A key)
    (hCov : ∀ R (hR : 0 < R), BH.active R key.val.1 → RowCovariance a S rows R hR) :
    ∃ G : PhysicalSelectedFeed.Front calibration A key,
      G.sections.pre = S.pre ∧
      G.original.split = (a.released.placement (r key.val.1)).residual ∧
      G.divide = (a.released.placement (r key.val.1)).residual ∧
      (∀ v, G.original.labels (G.sections.pre v) = rows v) := by
  have hm : (a.released.placement (r key.val.1)).labelMeasure =
      NativePreplacement.measure a.read σ hσ :=
    (calibration.commonMeasure (r key.val.1) 0).trans hCarrier
  have hReverse : MeasurePreserving Front.reverse (a.released.placement (r 0)).labelMeasure
      (a.released.placement (r 0)).labelMeasure := by
    rw [hCarrier]
    exact NativePreplacement.reverse a.read σ hσ
  let : IsFiniteMeasure (a.released.placement (r key.val.1)).labelMeasure :=
    hm.symm ▸ NativePreplacement.finite a.read σ hσ
  let : MeasurableSpace.CountablyGenerated Front.Fine := by
    let : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
    let : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
      MeasurableSpace.instCountablyGeneratedProd
    exact MeasurableSpace.instCountablyGeneratedProd
  exact exists_front S calibration rows hReverse hCov

end QG.Scalar.Microscopic.PhysicalSelectedNativeFront
