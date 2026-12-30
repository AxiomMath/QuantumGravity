import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin

/-! Splitting physical spin rotation from motion of the proper triad. -/

noncomputable section
open Function MeasureTheory Set
open scoped ComplexConjugate Matrix

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private tripleSort_eq_refl from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleChart
open private tripleFrameLegs from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private tripleMatrixRotation_inv from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin

private theorem sortedTriplePiece_nonzero (b : Bool) (q : sortedTriplePiece b) :
    ∀ i, q.val i ≠ 0 := by
  have hp := sortedTriplePiece_subset b q.property
  have h0 : q.val 0 ≠ 0 := by
    simpa only [tripleFrameLegs, tripleSort_eq_refl hp, Equiv.refl_apply] using hp.1.1.2.1
  intro i
  apply norm_pos_iff.mp
  exact (norm_pos_iff.mpr h0).trans_le (hp.1.2.monotone (Fin.zero_le i))

/-- The exact shell momentum with the given orientation and length coordinates. -/
def tripleChartMomentum (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b) : Shell 3 :=
  ((sortedTriplePieceChart b).symm (g, d)).val

/-- The shell point at identity orientation, used for the body-frame screen. -/
def tripleBodyMomentum (b : Bool) (d : sortedTriplePieceLengths b) : Shell 3 :=
  tripleChartMomentum b 1 d

theorem tripleChartMomentum_nonzero (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b) :
    ∀ i, tripleChartMomentum b g d i ≠ 0 :=
  sortedTriplePiece_nonzero b ((sortedTriplePieceChart b).symm (g, d))

theorem tripleBodyMomentum_nonzero (b : Bool) (d : sortedTriplePieceLengths b) :
    ∀ i, tripleBodyMomentum b d i ≠ 0 :=
  tripleChartMomentum_nonzero b 1 d

theorem measurable_tripleChartMomentum (b : Bool) :
    Measurable (fun z : VacancySO3 × sortedTriplePieceLengths b =>
      tripleChartMomentum b z.1 z.2) :=
  measurable_subtype_coe.comp (sortedTriplePieceChart b).symm.measurable

theorem measurable_tripleBodyMomentum (b : Bool) : Measurable (tripleBodyMomentum b) :=
  (measurable_tripleChartMomentum b).comp (measurable_const.prodMk measurable_id)

theorem tripleChartMomentum_rotate (b : Bool) (h g : VacancySO3)
    (d : sortedTriplePieceLengths b) :
    tripleChartMomentum b (h * g) d =
      (tripleMatrixRotation h).val ∘ tripleChartMomentum b g d := by
  have hh := sortedTriplePieceChart_symm_rotate b (tripleMatrixRotation h) (g, d)
  rw [vacancySpatialRotationMatrix_tripleMatrixRotation] at hh
  exact hh

theorem tripleChartMomentum_body (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b) :
    tripleChartMomentum b g d = (tripleMatrixRotation g).val ∘ tripleBodyMomentum b d := by
  simpa only [mul_one, tripleBodyMomentum] using tripleChartMomentum_rotate b g 1 d

theorem tripleChartMomentum_reverse (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b) :
    tripleChartMomentum b (g * vacancyFrameHalfTurn) d = -tripleChartMomentum b g d :=
  sortedTriplePieceChart_symm_reverse b (g, d)

theorem tripleSpinRotate_toChart (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleBodyMomentum b d) v.ofLp) :
    SpinScreened (tripleChartMomentum b g d) (tripleSpinRotate g v).ofLp ∧
      ‖tripleSpinRotate g v‖ = ‖v‖ := by
  have hq := tripleBodyMomentum_nonzero b d
  exact ⟨tripleChartMomentum_body b g d ▸ tripleSpinRotate_screen g hq hv,
    norm_tripleSpinRotate g hq hv⟩

theorem tripleSpinRotate_toBody (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleChartMomentum b g d) v.ofLp) :
    SpinScreened (tripleBodyMomentum b d) (tripleSpinRotate g⁻¹ v).ofLp ∧
      ‖tripleSpinRotate g⁻¹ v‖ = ‖v‖ := by
  have hq := tripleChartMomentum_nonzero b g d
  refine ⟨?_, norm_tripleSpinRotate _ hq hv⟩
  have hs := tripleSpinRotate_screen g⁻¹ hq hv
  rwa [← tripleChartMomentum_rotate b, inv_mul_cancel] at hs

theorem tripleSpinRotate_chart_body_inverse (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleBodyMomentum b d) v.ofLp) :
    tripleSpinRotate g⁻¹ (tripleSpinRotate g v) = v :=
  tripleSpinRotate_inv g (tripleBodyMomentum_nonzero b d) hv

theorem tripleSpinRotate_body_chart_inverse (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleChartMomentum b g d) v.ofLp) :
    tripleSpinRotate g (tripleSpinRotate g⁻¹ v) = v := by
  simpa only [inv_inv] using tripleSpinRotate_inv g⁻¹ (tripleChartMomentum_nonzero b g d) hv

/-- Pulling the physical rotation back to the body frame leaves only left
translation in the orientation variable. -/
theorem tripleSpinRotate_chart_left (b : Bool) (h g : VacancySO3)
    (d : sortedTriplePieceLengths b) {v : FixedTotalSpin 1}
    (hv : SpinScreened (tripleBodyMomentum b d) v.ofLp) :
    tripleSpinRotate h (tripleSpinRotate g v) = tripleSpinRotate (h * g) v :=
  tripleSpinRotate_mul h g (tripleBodyMomentum_nonzero b d) hv

private theorem halfTurn_sq : vacancyFrameHalfTurn * vacancyFrameHalfTurn = 1 := by
  apply Subtype.ext
  change Matrix.diagonal ![-1, -1, 1] * Matrix.diagonal ![-1, -1, 1] = (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem spinScreened_conj_neg {q : Shell 3} {v : Spins 3 → ℂ} (hv : SpinScreened q v) :
    SpinScreened (-q) (fun j => conj (v j)) := by
  have hn : SpinScreened (-q) v := by
    simpa only [neg_one_smul] using (spinScreened_smul_momenta_iff
      (m := -1) (by norm_num : (-1 : ℝ) ≠ 0)).mpr hv
  intro l i
  refine ⟨fun a b => congrArg conj ((hn l i).1 a b), ?_, fun b => ?_⟩
  · simpa only [map_sum, map_zero] using congrArg conj (hn l i).2.1
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg conj ((hn l i).2.2 b)

/-- Cartesian reversal in body coordinates is complex conjugation with
the same right half-turn in the orientation and in the spin column. -/
theorem tripleSpinRotate_chart_mate (b : Bool) (g : VacancySO3) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleBodyMomentum b d) v.ofLp) :
    tripleSpinRotate g⁻¹ (WithLp.toLp 2 (fun i =>
        conj ((tripleSpinRotate (g * vacancyFrameHalfTurn) v).ofLp i))) =
      tripleSpinRotate vacancyFrameHalfTurn (WithLp.toLp 2 (fun i => conj (v.ofLp i))) := by
  let v' : FixedTotalSpin 1 := WithLp.toLp 2 (fun i => conj (v.ofLp i))
  have hconj : (WithLp.toLp 2 (fun i =>
        conj ((tripleSpinRotate (g * vacancyFrameHalfTurn) v).ofLp i)) : FixedTotalSpin 1) =
      tripleSpinRotate (g * vacancyFrameHalfTurn) v' := by
    apply WithLp.ofLp_injective 2
    exact funext (tripleSpinRotate_conj _ v)
  have hs : SpinScreened (-tripleBodyMomentum b d) v'.ofLp := spinScreened_conj_neg hv
  have hq : ∀ i, (-tripleBodyMomentum b d) i ≠ 0 :=
    fun i => neg_ne_zero.mpr (tripleBodyMomentum_nonzero b d i)
  rw [hconj, tripleSpinRotate_mul _ _ hq hs, ← mul_assoc, inv_mul_cancel, one_mul]

theorem tripleSpinRotate_halfTurn_involutive (b : Bool) (d : sortedTriplePieceLengths b)
    {v : FixedTotalSpin 1} (hv : SpinScreened (tripleBodyMomentum b d) v.ofLp) :
    tripleSpinRotate vacancyFrameHalfTurn (tripleSpinRotate vacancyFrameHalfTurn v) = v := by
  have hg : vacancyFrameHalfTurn⁻¹ = vacancyFrameHalfTurn :=
    inv_eq_of_mul_eq_one_right halfTurn_sq
  simpa only [hg] using tripleSpinRotate_chart_body_inverse b vacancyFrameHalfTurn d hv

end QG.Scalar.Scattering.AnnularFrame
