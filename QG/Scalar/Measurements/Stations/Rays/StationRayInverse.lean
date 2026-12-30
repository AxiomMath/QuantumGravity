import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightInverse
import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular

/-! Exact inverse-weight norm of the flat synthesis on an affine ray. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

set_option autoImplicit false

open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore
open private stationFlat_support_Icc from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial
open private stationFlatWeight_inverseRadial from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightInverse

theorem stationRayInverse (c : Constants) (I : Band) (s : Finset ModeIndex)
    {d : ℝ} {G : Profile} (hd : 0 < d) (hG : smoothList G (Ioo 0 d)) :
    let u := stationFlatSum c I s G
    Amplitude (toAmp c u) ∧ normAmp (toAmp c u)^2 =
      (2 / c.hbar) * ∑ j ∈ s, ∫ r in (0:ℝ)..d, (lowerAll j.degree (G j) r)^2 := by
  intro u
  have hData (j : ModeIndex) := flatCore_data hG j
  have hGram (j : ModeIndex) : GramData (G j) :=
    gramData_of_smooth_compact (hData j).1 (hData j).2.1
  have hSupport (j : ModeIndex) :
      (∀ r ≤ 0, lowerAll j.degree (G j) r = 0) ∧ (∀ r > d, lowerAll j.degree (G j) r = 0) := by
    apply lowerAll_preserves_support j.degree hd.le
    · intro r hr
      exact image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hr) ((hData j).2.2 h).1)
    · intro r hr
      exact image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hr.le) ((hData j).2.2 h).2)
  have hLower (j : ModeIndex) : MemLp (lowerAll j.degree (G j)) 2 volume :=
    ((hGram j).lowerAll j.degree).continuous.memLp_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure
        (stationFlat_support_Icc (hSupport j).1 (hSupport j).2))
  let W (p : ℝ) := (Real.sqrt (c.hbar * p))⁻¹
  have hW : Measurable W := by fun_prop
  have hRadial (j : ModeIndex) :=
    stationFlatWeight_inverseRadial c ((hGram j).lowerAll j.degree) (hLower j)
  obtain ⟨hAmp, hNorm⟩ :=
    stationFlatSum_multiplier c I s W hW (fun j _ => hGram j) (fun j _ => (hRadial j).1)
  change Amplitude (weightAmp (fun k => W ‖k‖) u) ∧
    normAmp (weightAmp (fun k => W ‖k‖) u) ^ 2 = _
  refine ⟨hAmp, ?_⟩
  dsimp only [u]
  rw [hNorm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hSq : Function.support (fun r => (lowerAll j.degree (G j) r)^2) ⊆ Ioc 0 d := by
    intro r hr
    obtain ⟨h₀, hAbove⟩ := hSupport j
    exact ⟨lt_of_not_ge (fun h => hr (by simp [h₀ r h])),
      le_of_not_gt (fun h => hr (by simp [hAbove r h]))⟩
  rw [(hRadial j).2, intervalIntegral.integral_eq_integral_of_support_subset hSq]
  field_simp [c.quantum.ne']

end QG.Scalar.Measurements.Stations
