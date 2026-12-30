import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairTranslation
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedPairFit

/-! Translation commutation of the integrated pair on the original carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson
open Fields (RegularCutPairAnalysis)
open Geometry.NativeCountPair (CountPairRealizes spatialTranslation spatialTranslation_cont)
open Geometry.NativeTranslatedPairFit (fractionPairOperator fractionPairOperator_entry)

set_option autoImplicit false

/-- Translating both inputs shifts the integration variable of each transported
pair entry. Thus the integrated operator commutes with spatial translation
for every bounded middle. -/
theorem linePairOperator_translation {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : 0 < hbar)
    (T : Op H) {r : ℝ} {ι : Type*} [Fintype ι] {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι} (hA : CountPairRealizes S T r probe A) (Y : Space3)
    (hT : ∀ v, T (spatialTranslation S hbar Y v) = spatialTranslation S hbar Y (T v))
    (M : Op H) :
    Function.Commute (fractionPairOperator M (spatialTranslation S hbar) (spatialTranslation_cont S hbar) A)
      (spatialTranslation S hbar Y) := by
  let U := spatialTranslation S hbar Y
  let P := fractionPairOperator M (spatialTranslation S hbar) (spatialTranslation_cont S hbar) A
  intro v
  change P (U v) = U (P v)
  apply ext_inner_left ℂ
  intro w
  obtain ⟨u, rfl⟩ := U.surjective w
  rw [U.inner_map_map]
  dsimp only [P]
  rw [fractionPairOperator_entry, fractionPairOperator_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  let f (y : Space3) :=
    ⟪spatialTranslation S hbar y (A i k u y), M (spatialTranslation S hbar y (A i k v y))⟫_ℂ
  calc
    _ = ∫ y, f (y + Y) := by
      apply integral_congr_ae
      filter_upwards [linePair_translation S hh T hA Y hT i k u,
        linePair_translation S hh T hA Y hT i k v] with y hu hv
      dsimp only [U, f]
      rw [hu, hv]
    _ = ∫ y, f y := integral_add_right_eq_self (μ := volume) f Y

end QG.Scalar.Integration.RegisteredClockBlocks
