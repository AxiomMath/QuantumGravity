import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedNativeRelease
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockNativeAnchor
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The installed reserve supplies the measure of the original timed opening and the
physical clock label support. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Scalar.Binding

namespace QG.Scalar.Microscopic.PhysicalReserveOpeningMeasure

open NativeAmbient (Row Eligible ambient)
open NativeSelected (Source law)
open OccupiedPlacement (reserveNative sf)
open ReleasedClockResolution (NativeKeySupport nativeKeySupport_of_anchor)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  (σ : ℕ → ℝ → ℝ → Measure Row) (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

/-- The original installed label measure is finite at every physical
radius and supplies the actual anchor at zero. Equality at zero and
the incident law's common-measure identity suffice. -/
theorem anchor_finite (incidents : IncidentCalibration.OnInputs a)
    (same : (a.released.placement (r 0)).labelMeasure = NativePreplacement.measure a.read σ hσ) :
    (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a (ambient B σ hσ) ∧
      ∀ R, IsFiniteMeasure (a.released.placement R).labelMeasure := by
  refine ⟨NativePreplacement.placement_anchor_dominated σ hσ a same, fun R => ?_⟩
  rw [incidents.commonMeasure R 0, same]
  infer_instance

/-- The literal reserved placement at the anchor supplies the
absolute continuity for the clock chart, all entered key supports, and
the finite measure instances for the same registered input. -/
theorem of_reserveNative (incidents : IncidentCalibration.OnInputs a)
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ)
    (hSigma : ∀ j d z, Eligible B j d z → SigmaFinite (σ j d z))
    (Y : ∀ j d z, Eligible B j d z → Source x (law σ j d z))
    {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2
      ((NativePreplacement.measure a.read σ (sf σ hSigma)).prod (volume : Measure ℝ)))
    (same : a.released.placement (r 0) = reserveNative D a.read σ hSigma Y entries (r 0)) :
    ((a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a (ambient B σ (sf σ hSigma))) ∧
    (∀ j (hj : B.clock.s.floor ≤ j), NativeKeySupport a hj) ∧
    (∀ R, IsFiniteMeasure (a.released.placement R).labelMeasure) := by
  have hMeasure : (a.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure a.read σ (sf σ hSigma) :=
    congrArg QG.Canonical.ReleasedColumn.Placement.labelMeasure same
  obtain ⟨hAnchor, hFinite⟩ := anchor_finite σ (sf σ hSigma) incidents hMeasure
  exact ⟨hAnchor, fun _ _ => nativeKeySupport_of_anchor incidents hAnchor, hFinite⟩

/-- A placement with the finite original label measure supplies the
separable coefficient space used for the whole released slices. -/
theorem separable (ν : Measure Front.Fine) [SFinite ν] : IsSeparable ν := by
  let : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
  let : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let : MeasurableSpace.CountablyGenerated Front.Fine :=
    MeasurableSpace.instCountablyGeneratedProd
  infer_instance

end QG.Scalar.Microscopic.PhysicalReserveOpeningMeasure
