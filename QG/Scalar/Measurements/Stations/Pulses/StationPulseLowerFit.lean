import QG.Scalar.Measurements.Stations.Pulses.StationPulseLower

/-! Fitted graph columns in the linear and constant pulse expansions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

variable {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}

theorem stationPulseConjugateFitOne (hU : Stone G U) (F : Unitary H H)
    (B : Op H) (s : ℝ) (a b : H.E) {v a' b' c d e : H.E}
    (ha : Graph G.operator v a') (hb : Graph G.operator (F v) b')
    (hc : Graph G.operator a' c) (hd : Graph G.operator (F a') d)
    (he : Graph G.operator b' e) :
    let E := (-Complex.I) • (B - unitaryOp F)
    ‖E v - (s:ℂ) • (F a - b)‖ ≤ ‖B v - U (-s) (F (U s v))‖ +
      |s|^2 * (‖c‖/2 + ‖d‖ + ‖e‖/2) + |s| * (‖a'-a‖ + ‖b'-b‖) := by
  intro E
  let q : ℂ := (s:ℂ) * Complex.I
  let orbit := U (-s) (F (U s v))
  let graphTerm := q • (F a' - b')
  let fit := q • (F a - b)
  have hTaylor : ‖orbit - (F v + graphTerm)‖ ≤ |s|^2 * (‖c‖/2 + ‖d‖ + ‖e‖/2) :=
    stationPulseConjugateOne hU F s ha hb hc hd he
  have hFitExpand : graphTerm - fit = q • (F (a' - a) - (b' - b)) := by
    simp only [graphTerm, fit, map_sub, smul_sub]
    abel
  have hq : ‖q‖ = |s| := by simp [q, Real.norm_eq_abs]
  have hFit : ‖graphTerm - fit‖ ≤ |s| * (‖a'-a‖ + ‖b'-b‖) := by
    rw [hFitExpand, norm_smul, hq]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
    simpa only [F.norm_map] using norm_sub_le (F (a' - a)) (b' - b)
  have hScalar : -Complex.I * q = (s:ℂ) := calc
    _ = (s:ℂ) * (-Complex.I * Complex.I) := by dsimp [q]; ring
    _ = _ := by simp [Complex.I_mul_I]
  have hRotation : (-Complex.I) • fit = (s:ℂ) • (F a - b) := by
    rw [show fit = q • (F a - b) from rfl, smul_smul, hScalar]
  change ‖(-Complex.I) • (B v - F v) - (s:ℂ) • (F a - b)‖ ≤ _
  rw [← hRotation, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ = ‖(B v - orbit) + (orbit - (F v + graphTerm)) + (graphTerm - fit)‖ := by
      congr 1
      abel
    _ ≤ ‖B v - orbit‖ + ‖orbit - (F v + graphTerm)‖ + ‖graphTerm - fit‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add le_rfl hTaylor) hFit

theorem stationPulseConjugateFitZero (hU : Stone G U) (F : Unitary H H)
    (B : Op H) (s : ℝ) {v a b : H.E}
    (ha : Graph G.operator v a) (hb : Graph G.operator (F v) b) :
    let E := (-Complex.I) • (B - unitaryOp F)
    ‖E v‖ ≤ ‖B v - U (-s) (F (U s v))‖ + |s| * (‖a‖ + ‖b‖) := by
  intro E
  let orbit := U (-s) (F (U s v))
  have hTaylor : ‖orbit - F v‖ ≤ |s| * (‖a‖ + ‖b‖) :=
    stationPulseConjugateZero hU F s ha hb
  change ‖(-Complex.I) • (B v - F v)‖ ≤ _
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ = ‖(B v - orbit) + (orbit - F v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖B v - orbit‖ + ‖orbit - F v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hTaylor

end QG.Scalar.Measurements.Stations
