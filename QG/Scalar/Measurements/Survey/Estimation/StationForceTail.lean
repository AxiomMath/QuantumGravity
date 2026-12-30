import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
import QG.Spectral.Diagonal

/-! A tail bound from weak shifted number moments on full columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

theorem stationForceTail {H : Hilbert} {α : Type} (R : Columns H α)
    (n : α → ℝ) {cap μ : ℝ} (hμ : μ < cap) (m : ℕ) (v w : H.E)
    (h : ∀ i a, ⟪R.V i a,w⟫_ℂ =
      (((n i - μ)^m : ℝ) : ℂ) * ⟪R.V i a,v⟫_ℂ) :
    (cap - μ)^m * ‖stationColumnProjection R {i | n i ≤ cap} v - v‖ ≤ ‖w‖ := by
  let u (p : α × R.rem.E) : H.E := R.V p.1 p.2
  let q (p : α × R.rem.E) : ℝ := n p.1
  have ht : Total u := stationColumns_total R
  have ho (p p' : α × R.rem.E) (hp : q p ≠ q p') : ⟪u p,u p'⟫_ℂ = 0 :=
    R.orthogonal p.1 p'.1 (fun e => hp (congrArg n e)) p.2 p'.2
  obtain ⟨S, hS⟩ := diagonalSpectral u q ht ho
  have hd : Diagonal S u q := hS
  let C : ℝ := (cap - μ)^m
  have hC : 0 ≤ C := pow_nonneg (sub_pos.mpr hμ).le _
  let f (r : ℝ) : ℂ := if r ≤ cap then 0 else ((-(C / (r - μ)^m) : ℝ) : ℂ)
  have hfNorm (r : ℝ) : ‖f r‖ ≤ 1 := by
    by_cases hr : r ≤ cap
    · simp [f, hr]
    · have hpos : 0 < (r - μ)^m := pow_pos (sub_pos.mpr (hμ.trans (lt_of_not_ge hr))) _
      have hle : C ≤ (r - μ)^m :=
        pow_le_pow_left₀ (sub_pos.mpr hμ).le (sub_le_sub_right (le_of_not_ge hr) _) _
      dsimp only [f]
      rw [ite_eq_right hr, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hC hpos.le)]
      exact (div_le_one hpos).2 hle
  have hf : IsBoundedBorel f := by
    refine ⟨?_, 1, hfNorm⟩
    exact Measurable.ite measurableSet_Iic measurable_const
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.div ((measurable_id.sub_const μ).pow_const m)).neg)
  let P := stationColumnProjection R {i | n i ≤ cap}
  have hP (a b : H.E) : ⟪P a,b⟫_ℂ = ⟪a,P b⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (stationColumnProjection_selfAdjoint R {i | n i ≤ cap})) a b
  have he : S.bounded f w = (C : ℂ) • (P v - v) := by
    apply eqByTotal ht
    rintro ⟨i,a⟩
    rw [hd.boundedCoeff hf, inner_smul_right, inner_sub_right, ← hP]
    change f (n i) * ⟪R.V i a,w⟫_ℂ =
      (C : ℂ) * (⟪P (R.V i a),v⟫_ℂ - ⟪R.V i a,v⟫_ℂ)
    rw [show P (R.V i a) = if n i ≤ cap then R.V i a else 0 from
      stationColumnProjection_apply R _ i a]
    by_cases hi : n i ≤ cap
    · simp [f, hi]
    · have hpos : 0 < (n i - μ)^m :=
        pow_pos (sub_pos.mpr (hμ.trans (lt_of_not_ge hi))) _
      dsimp only [f]
      rw [ite_eq_right hi, ite_eq_right hi, h, inner_zero_left, zero_sub, ← mul_assoc,
        ← Complex.ofReal_mul, neg_mul, div_mul_cancel₀ _ hpos.ne', Complex.ofReal_neg,
        neg_mul, mul_neg]
  have hn := (S.bounded f).le_opNorm w
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] at hn
  exact hn.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (boundedNorm S hf zero_le_one hfNorm) (norm_nonneg w))

end QG.Scalar.Measurements.Stations
