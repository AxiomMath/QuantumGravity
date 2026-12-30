import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! The first two conjugation estimates for a signed Stone line. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Spectral
open QG.Scalar.Fields (rareReturn_stone_move rareReturn_stone_taylor)
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

set_option autoImplicit false

variable {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}

private theorem stationPulseLower_move (hU : Stone G U) {v y : H.E}
    (hy : Graph G.operator v y) (s : ℝ) :
    ‖U s v - v‖ ≤ |s| * ‖y‖ := by
  simpa only [stone_zero hU, sub_zero] using rareReturn_stone_move hU hy 0 s

/-- The linear conjugation term is controlled by the two second graph
columns and the crossed first graph column. -/
theorem stationPulseConjugateOne (hU : Stone G U) (F : Unitary H H) (s : ℝ)
    {v a b c d e : H.E} (ha : Graph G.operator v a) (hb : Graph G.operator (F v) b)
    (hc : Graph G.operator a c) (hd : Graph G.operator (F a) d)
    (he : Graph G.operator b e) :
    ‖U (-s) (F (U s v)) - (F v + ((s:ℂ)*Complex.I) • (F a - b))‖ ≤
      |s|^2 * (‖c‖/2 + ‖d‖ + ‖e‖/2) := by
  let q := (s : ℂ) * Complex.I
  let e₁ := U s v - v - q • a
  let e₂ := U (-s) (F v) - F v + q • b
  have hExpand : U (-s) (F (U s v)) - (F v + q • (F a - b)) =
      U (-s) (F e₁) + e₂ + q • (U (-s) (F a) - F a) := by
    simp only [e₁, e₂, map_sub, map_smul, smul_sub]
    abel
  have h₁ : ‖e₁‖ ≤ s^2 / 2 * ‖c‖ := rareReturn_stone_taylor hU ha hc s
  have h₂ : ‖e₂‖ ≤ s^2 / 2 * ‖e‖ := by
    simpa only [e₂, q, Complex.ofReal_neg, neg_mul, neg_smul, sub_neg_eq_add, neg_sq] using
      rareReturn_stone_taylor hU hb he (-s)
  have hCross : ‖U (-s) (F a) - F a‖ ≤ |s| * ‖d‖ := by
    simpa only [abs_neg] using stationPulseLower_move hU hd (-s)
  have hq : ‖q‖ = |s| := by simp [q, Real.norm_eq_abs]
  rw [hExpand]
  calc
    _ ≤ ‖e₁‖ + ‖e₂‖ + |s| * ‖U (-s) (F a) - F a‖ := by
      simpa only [LinearIsometryEquiv.norm_map, norm_smul, hq] using
        (norm_add_le (U (-s) (F e₁) + e₂) (q • (U (-s) (F a) - F a))).trans
          (add_le_add (norm_add_le (U (-s) (F e₁)) e₂) le_rfl)
    _ ≤ s^2 / 2 * ‖c‖ + s^2 / 2 * ‖e‖ + |s| * (|s| * ‖d‖) :=
      add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left hCross (abs_nonneg s))
    _ = _ := by rw [← sq_abs s]; ring

/-- At zero order, the two first graph columns bound the motion under
conjugation by the signed Stone line. -/
theorem stationPulseConjugateZero (hU : Stone G U) (F : Unitary H H) (s : ℝ)
    {v a b : H.E} (ha : Graph G.operator v a) (hb : Graph G.operator (F v) b) :
    ‖U (-s) (F (U s v)) - F v‖ ≤ |s| * (‖a‖ + ‖b‖) := by
  have hExpand : U (-s) (F (U s v)) - F v =
      U (-s) (F (U s v - v)) + (U (-s) (F v) - F v) := by
    simp only [map_sub]
    abel
  have hBack : ‖U (-s) (F v) - F v‖ ≤ |s| * ‖b‖ := by
    simpa only [abs_neg] using stationPulseLower_move hU hb (-s)
  rw [hExpand]
  calc
    _ ≤ ‖U s v - v‖ + ‖U (-s) (F v) - F v‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using
        norm_add_le (U (-s) (F (U s v - v))) (U (-s) (F v) - F v)
    _ ≤ |s| * ‖a‖ + |s| * ‖b‖ := add_le_add (stationPulseLower_move hU ha s) hBack
    _ = _ := (mul_add _ _ _).symm

end QG.Scalar.Measurements.Stations
