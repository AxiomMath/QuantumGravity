import QG.Scalar.Scattering.Shifts.HardShiftSlabSchur
import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration

/-! The outgoing chart as a product measure, including complex
integrability and pairings. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftOutputPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

open private measurable_hardShiftTriple_joint from QG.Scalar.Scattering.Shifts.HardShiftSlabSchur

abbrev HardShiftOutput := Four × Space3 × Angle

def hardShiftOutputDomain : Set HardShiftOutput :=
  {z | z.1 ∈ futureCone ∧ z.1 - nullVec z.2.1 ∈ futureCone}

def hardShiftOutputMeasure : Measure HardShiftOutput :=
  ((volume : Measure Four).prod (occupationLegMeasure.prod phaseTwo)).restrict hardShiftOutputDomain

def hardShiftOutputMap (z : HardShiftOutput) : Shell 3 :=
  hardShiftTriple z.1 z.2.1 z.2.2

theorem measurableSet_hardShiftOutputDomain : MeasurableSet hardShiftOutputDomain := by
  have h : Measurable (fun z : HardShiftOutput => z.1 - nullVec z.2.1) := by
    unfold nullVec
    fun_prop
  exact (isOpen_futureCone.measurableSet.preimage measurable_fst).inter
    (isOpen_futureCone.measurableSet.preimage h)

theorem measurable_hardShiftOutputMap : Measurable hardShiftOutputMap :=
  measurable_hardShiftTriple_joint

set_option maxHeartbeats 900000 in
theorem hardShiftOutputMeasure_map : hardShiftOutputMeasure.map hardShiftOutputMap =
    occupationSpectralMeasure 1 := by
  apply Measure.ext_of_lintegral
  intro F hF
  let G : HardShiftOutput → ℝ≥0∞ := F ∘ hardShiftOutputMap
  have hG : Measurable G := hF.comp measurable_hardShiftOutputMap
  let H := hardShiftOutputDomain.indicator G
  have hH : Measurable H := hG.indicator measurableSet_hardShiftOutputDomain
  rw [lintegral_map hF measurable_hardShiftOutputMap, lintegral_occupationSpectralMeasure 1 hF]
  change (∫⁻ z, G z ∂hardShiftOutputMeasure) = _
  rw [hardShiftOutputMeasure, ← lintegral_indicator measurableSet_hardShiftOutputDomain]
  change (∫⁻ z, H z ∂(volume : Measure Four).prod (occupationLegMeasure.prod phaseTwo)) = _
  rw [lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro P
  by_cases hP : P ∈ futureCone
  · let E : Set Space3 := {q | P - nullVec q ∈ futureCone}
    have hE : MeasurableSet E := by
      unfold E
      apply isOpen_futureCone.measurableSet.preimage
      unfold nullVec
      fun_prop
    have hmap : Measurable (fun z : Space3 × Angle => (P,z)) := measurable_const.prodMk measurable_id
    have hHP : Measurable (fun z : Space3 × Angle => H (P,z)) := hH.comp hmap
    change (∫⁻ z : Space3 × Angle, H (P,z) ∂occupationLegMeasure.prod phaseTwo) =
      occupationFibreIntegral 1 P F
    rw [lintegral_prod _ hHP.aemeasurable, hardShiftTriple_fibre P hP hF]
    change (∫⁻ q, ∫⁻ a, H (P,q,a) ∂phaseTwo ∂occupationLegMeasure) =
      ∫⁻ q in E, ∫⁻ a, F (hardShiftTriple P q a) ∂phaseTwo ∂occupationLegMeasure
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ E
    · have hz (a : Angle) : (P,q,a) ∈ hardShiftOutputDomain := ⟨hP,hq⟩
      rw [indicator_of_mem hq]
      exact lintegral_congr fun a => indicator_of_mem (hz a) G
    · have hz (a : Angle) : (P,q,a) ∉ hardShiftOutputDomain := fun h => hq h.2
      rw [indicator_of_notMem hq, ← lintegral_zero]
      exact lintegral_congr fun a => indicator_of_notMem (hz a) G
  · change (∫⁻ z : Space3 × Angle, H (P,z) ∂occupationLegMeasure.prod phaseTwo) =
      occupationFibreIntegral 1 P F
    rw [occupationFibreIntegral_eq_zero_outside 1 hP, ← lintegral_zero]
    exact lintegral_congr fun z => indicator_of_notMem (fun h => hP h.1) G

theorem hardShiftOutputMeasure_integral {f : Shell 3 → ℂ} (hf : Measurable f) :
    (∫ k, f k ∂occupationSpectralMeasure 1) =
      ∫ z, f (hardShiftOutputMap z) ∂hardShiftOutputMeasure := by
  rw [← hardShiftOutputMeasure_map]
  exact integral_map measurable_hardShiftOutputMap.aemeasurable hf.aestronglyMeasurable

theorem hardShiftOutputMeasure_integrable_iff {f : Shell 3 → ℂ} (hf : Measurable f) :
    Integrable f (occupationSpectralMeasure 1) ↔
      Integrable (f ∘ hardShiftOutputMap) hardShiftOutputMeasure := by
  rw [← hardShiftOutputMeasure_map]
  exact integrable_map_measure hf.aestronglyMeasurable measurable_hardShiftOutputMap.aemeasurable

end QG.Scalar.Scattering
