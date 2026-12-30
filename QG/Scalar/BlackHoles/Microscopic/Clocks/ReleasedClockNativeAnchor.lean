import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalKeyAgeMatch
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningNativeSpectrum
import QG.Scalar.BlackHoles.Binding.Occupation.NativePhysicalCode
import QG.Scalar.BlackHoles.Binding.Occupation.NativeWindow

/-! The occupied native support and the unused store use the same
placement measure on the physical clock. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Scalar.Binding
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel Keys)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead nativeReleasedRead)
open private actual_coefficient_mass from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

namespace QG.Scalar.Microscopic.ReleasedClockResolution

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {μ : Measure Front.Fine}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

/-- A single absolute-continuity comparison at the registered anchor
gives all native released keys on each entered dyad. -/
theorem nativeKeySupport_of_anchor (S : QG.Canonical.IncidentCalibration.OnInputs a)
    (h : (a.released.placement (QG.ScalarModel.BH.r 0)).labelMeasure ≪ NativeWindow.anchor a μ) :
    NativeKeySupport a hj :=
  NativeFront.nativeKeySupport S (h.trans (NativeWindow.dominated a μ)) hj

/-- Once the same anchor pays the released support, the actual added
space reduces by key precisely when each of its masked reads can be
recovered in the original added range. -/
theorem addedTransverseKeySupport_iff_anchor_recovery
    [SFinite (a.released.placement (QG.ScalarModel.BH.r j)).labelMeasure]
    (S : QG.Canonical.IncidentCalibration.OnInputs a)
    (h : (a.released.placement (QG.ScalarModel.BH.r 0)).labelMeasure ≪ NativeWindow.anchor a μ) :
    AddedTransverseKeySupport a hj ↔ ∀ (k : Keys B j) (v : x.H.E),
      ∃ q : x.H.E, (a.released.completed j hj).added q =ᵐ[
        (a.released.placement (QG.ScalarModel.BH.r j)).labelMeasure.prod (volume : Measure Space3)]
        (transverseCell k).indicator ((a.released.completed j hj).added v) :=
  addedTransverseKeySupport_iff_ae_recovery (nativeKeySupport_of_anchor S h)

/-- The opening law on a released vector is its original coefficient
measure. -/
theorem nativeOpening_law_released
    [SFinite (a.released.placement (r j)).labelMeasure]
    (g : LateRange a hj) {U : Set ClockLabel} (hU : MeasurableSet U) :
    ((nativeReleasedRead (a := a) (hj := hj)).spectral.law (physicalReleased g)).real U =
      (nativeLaw g.val).real U := by
  let R := nativeReleasedRead (a := a) (hj := hj)
  rw [R.spectral.mass _ _ hU, R.masks _ hU, measureReal_def, nativeLaw_mask_norm _ hU,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  exact congrArg (fun v : ℝ => v ^ 2) (nativePhysicalEmbedding.norm_map (lateMask hU g))

/-- The literal native opening has the measured initial law at every
shifted date, using only the code on original released vectors. -/
theorem nativeOpening_diagonal_of_code
    [SFinite (a.released.placement (r j)).labelMeasure]
    (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (original : OriginalNativeReadComparison (hj := hj) code)
    (t : ℝ) (v : x.H.E) {U : Set ClockLabel} (hU : MeasurableSet U) :
    ((nativeReleasedRead (a := a) (hj := hj)).spectral.law
      (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real U =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ U} := by
  obtain ⟨y, hy, hyRead⟩ := original v
  rw [← physicalReleased_initialNativeRead (a := a) (hj := hj) v,
    nativeOpening_law_released _ hU]
  have hm := actual_coefficient_mass B j hj t v hy _ hyRead hU
  change (∫⁻ p in _, ‖measuredEmbedding code hKeys (initialNativeRead a hj v) p‖ₑ ^ (2 : ℝ)
    ∂ClockAnalysisDilation.coefficientMeasure B j) = _ at hm
  rw [measuredPlace_event code hKeys _ hU] at hm
  exact congrArg ENNReal.toReal hm

/-- On the registered anchor the literal coefficient comparison supplies the reference law
for the opening and the clock factor. -/
theorem nativeOpening_diagonal_of_anchor
    [SFinite (a.released.placement (r j)).labelMeasure]
    (S : QG.Canonical.IncidentCalibration.OnInputs a) (D : Body.Reserve B.H)
    (h : (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a μ)
    (t : ℝ) (v : x.H.E) {U : Set ClockLabel} (hU : MeasurableSet U) :
    ((nativeReleasedRead (a := a) (hj := hj)).spectral.law
      (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real U =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ U} := by
  obtain ⟨code, original, _⟩ := NativePhysicalCode.exists_code S hj D
  exact nativeOpening_diagonal_of_code code (nativeKeySupport_of_anchor S h) original t v hU

/-- Use the same placement label measure on every entered dyad. -/
def nativeOpeningReads (S : QG.Canonical.IncidentCalibration.OnInputs a)
    [SFinite (a.released.placement (r 0)).labelMeasure]
    (j : ℕ) (hj : B.clock.s.floor ≤ j) : ReleasedRead a hj := by
  letI : SFinite (a.released.placement (r j)).labelMeasure :=
    (S.commonMeasure (r j) 0).symm ▸ inferInstanceAs
      (SFinite (a.released.placement (r 0)).labelMeasure)
  exact nativeReleasedRead

/-- This is the reference diagonal used by the physical opening chart.
The law is computed on the original initial projection at every date. -/
theorem nativeOpeningReads_diagonal
    [SFinite (a.released.placement (r 0)).labelMeasure]
    (S : QG.Canonical.IncidentCalibration.OnInputs a) (D : Body.Reserve B.H)
    (h : (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a μ)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    ((nativeOpeningReads S j hj).spectral.law
      (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real U =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ U} := by
  let : SFinite (a.released.placement (r j)).labelMeasure :=
    (S.commonMeasure (r j) 0).symm ▸ inferInstanceAs
      (SFinite (a.released.placement (r 0)).labelMeasure)
  exact nativeOpening_diagonal_of_anchor S D h t v hU

end QG.Scalar.Microscopic.ReleasedClockResolution
