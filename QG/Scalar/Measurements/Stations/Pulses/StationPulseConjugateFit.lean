import QG.Scalar.Measurements.Stations.Pulses.StationPulseConjugate

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- Charge the cut error, cubic Stone remainder and fitted graph errors separately. -/
theorem stationPulseConjugateFit {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (F : Unitary H H) (B : Op H) (s : ℝ)
    (a b c d e p q : H.E) {v a' b' c' d' e' i j k l : H.E}
    (ha : Graph G.operator v a') (hb : Graph G.operator (F v) b')
    (hc : Graph G.operator a' c') (hd : Graph G.operator (F a') d')
    (he : Graph G.operator b' e') (hi : Graph G.operator c' i)
    (hj : Graph G.operator (F c') j) (hk : Graph G.operator d' k)
    (hl : Graph G.operator e' l) :
    let E := (-Complex.I) • (B - unitaryOp F)
    let first := (-Complex.I) • (((s:ℂ)*Complex.I) •
      (F (a + (s:ℂ) • p) - (b + (s:ℂ) • q)) - ((s:ℂ)^2/2) • (F c - (2:ℂ) • d + e))
    ‖E v - first‖ ≤ ‖B v - U (-s) (F (U s v))‖ +
      |s|^3 * (‖i‖/6 + ‖j‖/2 + ‖k‖/2 + ‖l‖/6) +
      (|s| * (‖a' - (a + (s:ℂ) • p)‖ + ‖b' - (b + (s:ℂ) • q)‖) +
       |s|^2/2 * (‖c'-c‖ + 2*‖d'-d‖ + ‖e'-e‖)) := by
  intro E first
  let α : ℂ := (s:ℂ) * Complex.I
  let β : ℂ := (s:ℂ)^2 / 2
  let aFit := a + (s:ℂ) • p
  let bFit := b + (s:ℂ) • q
  let fit := α • (F aFit - bFit) - β • (F c - (2:ℂ) • d + e)
  let graphTerm := α • (F a' - b') - β • (F c' - (2:ℂ) • d' + e')
  let orbit := U (-s) (F (U s v))
  have hTaylor : ‖orbit - (F v + graphTerm)‖ ≤
      |s|^3 * (‖i‖/6 + ‖j‖/2 + ‖k‖/2 + ‖l‖/6) := by
    simpa only [orbit, graphTerm, α, β, add_sub_assoc] using
      stationPulseConjugate hU F s ha hb hc hd he hi hj hk hl
  have hFitExpand : graphTerm - fit =
      α • (F (a' - aFit) - (b' - bFit)) -
        β • (F (c' - c) - (2:ℂ) • (d' - d) + (e' - e)) := by
    simp only [graphTerm, fit, map_sub, smul_sub, smul_add]
    abel
  have hα : ‖α‖ = |s| := by simp [α, Real.norm_eq_abs]
  have hβ : ‖β‖ = |s|^2 / 2 := by simp [β, norm_pow, Real.norm_eq_abs]
  have hFit : ‖graphTerm - fit‖ ≤ |s| * (‖a' - aFit‖ + ‖b' - bFit‖) +
      |s|^2 / 2 * (‖c' - c‖ + 2 * ‖d' - d‖ + ‖e' - e‖) := by
    rw [hFitExpand]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hα, hβ]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · simpa only [F.norm_map] using norm_sub_le (F (a' - aFit)) (b' - bFit)
    · calc
        _ ≤ ‖F (c' - c) - (2:ℂ) • (d' - d)‖ + ‖e' - e‖ := norm_add_le _ _
        _ ≤ ‖F (c' - c)‖ + ‖(2:ℂ) • (d' - d)‖ + ‖e' - e‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by rw [F.norm_map, norm_smul, Complex.norm_two]
  change ‖(-Complex.I) • (B v - F v) - (-Complex.I) • fit‖ ≤ _
  rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ = ‖(B v - orbit) + (orbit - (F v + graphTerm)) + (graphTerm - fit)‖ := by
      congr 1
      abel
    _ ≤ (‖B v - orbit‖ + ‖orbit - (F v + graphTerm)‖) + ‖graphTerm - fit‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add le_rfl hTaylor) hFit

end QG.Scalar.Measurements.Stations
