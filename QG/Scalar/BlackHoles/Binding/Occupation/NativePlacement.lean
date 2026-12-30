import QG.Scalar.BlackHoles.Binding.Occupation.NativePreplacement

/-! Native support for the completed positive input at the actual radius,
before the decoder comparison. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Scalar.Microscopic.ReleasedClockResolution
open private clockKeys from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

namespace QG.Scalar.Binding.NativePlacement

open NativeAmbient (Row Eligible ambient)
open NativePreplacement (measure)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {e : ℝ} {ρ : Measure Mat3} {C : Front.Centre}
    (read : QG.Canonical.BH.Front.Read B e ρ C)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

theorem raw : ∀ᵐ q ∂measure read σ hσ, q.1 ∈ NativeFront.tags B :=
  (NativeFront.carrier_native B (NativePreplacement.base read + ambient B σ hσ)).filter_mono
    (ae_mono Measure.restrict_le_self)

variable (a : QG.Canonical.BH.Inputs B) {j : ℕ} (hj : B.clock.s.floor ≤ j)
    (hplacement : (a.released.placement (r j)).labelMeasure ≪ measure read σ hσ)

include hplacement

/-- The single dyad's actual placement suffices. All original and added
directions of the positive completion use the same keys. -/
theorem support : NativeKeySupport a hj := by
  apply nativeKeySupport_of_raw
  filter_upwards [(raw read σ hσ).filter_mono hplacement.ae_le] with q hq hd
  rw [← hd]
  exact hq

/-- Vanishing on the native dyad holds on the whole released late range. -/
theorem sameDyad (v : LateRange a hj) :
    ∀ᵐ p : ReleaseIndex ∂sectionMeasure a (r j), p.1.1.1 = j →
      (BH.total p.1.1, p.1.1.2.2.1) ∉ clockKeys B j → v.val p = 0 :=
  nativeKeySupport_iff_dyad.mp (support read σ hσ a hj hplacement) v

end QG.Scalar.Binding.NativePlacement
