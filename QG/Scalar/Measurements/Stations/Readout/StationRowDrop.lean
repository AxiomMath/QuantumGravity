import QG.Scalar.Measurements.Stations.Readout.StationRowCalibration

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

open private pulseSharpSub from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

/-- Each drop and their discrepancy scale with the number of modes of the present row. -/
theorem stationRowDrop {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (W : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
      (P Q : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      {ν ω : ℝ}, 0 ≤ ν → 0 ≤ ω → ‖W‖ ≤ M → ‖Z‖ ≤ M →
    ‖P‖ ≤ M → ‖Q‖ ≤ M → ‖P-Q‖ ≤ M*ν →
    ‖A‖ ≤ M → ‖B‖ ≤ M → ‖A-B‖ ≤ M*ν →
    ‖D‖ ≤ M*ω → ‖E‖ ≤ M*ω → ‖D-E‖ ≤ M*ω*ν →
    let X := stationPulseCoefficient (stationPulseJet A D)
    let Y := stationPulseCoefficient (stationPulseJet B E)
    let P' := P + (Z-P*A)*symplecticAdjoint A
    let Q' := Q + (Z-Q*B)*symplecticAdjoint B
    let g := (P*X*Pᵀ*W).trace - (P'*X*(P')ᵀ*W).trace
    let h := (Q*Y*Qᵀ*W).trace - (Q'*Y*(Q')ᵀ*W).trace
    let d : ℝ := Fintype.card β
    |g| ≤ C*d*ω ∧ |h| ≤ C*d*ω ∧ |g-h| ≤ C*d*ω*ν := by
  have hM0 := zero_le_one.trans hM
  let M₀ := M + (M + M^2)*M + 2*M^3
  have hExtra : 0 ≤ 2*M^3 := by positivity
  have hMM : M ≤ M₀ := by
    dsimp only [M₀]
    linarith [show 0 ≤ (M + M^2)*M by positivity]
  obtain ⟨C₀, hC₀, hTrace⟩ := stationRowCalibration (hM.trans hMM)
  refine ⟨2*C₀, by linarith, ?_⟩
  intro α β γ _ _ _ W Z P Q A B D E ν ω hν hω hw hz hp hq hpq ha hb hab hd he hde
    X Y P' Q' g h d
  have hResidual (R : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (U : Matrix (AxisIndex α) (AxisIndex β) ℝ) (hR : ‖R‖ ≤ M) (hU : ‖U‖ ≤ M) :
      ‖Z - R*U‖ ≤ M + M^2 := by
    apply (norm_sub_le _ _).trans
    apply add_le_add hz
    exact (Matrix.l2_opNorm_mul _ _).trans (by rw [pow_two]; gcongr)
  have hUpdate (R : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (U : Matrix (AxisIndex α) (AxisIndex β) ℝ) (hR : ‖R‖ ≤ M) (hU : ‖U‖ ≤ M) :
      ‖R + (Z-R*U)*symplecticAdjoint U‖ ≤ M₀ := calc
    _ ≤ ‖R‖ + ‖(Z - R*U)*symplecticAdjoint U‖ := norm_add_le _ _
    _ ≤ ‖R‖ + ‖Z - R*U‖ * ‖symplecticAdjoint U‖ :=
      add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
    _ ≤ M + (M + M^2)*M := by
      rw [stationPulseSharpNorm]
      gcongr
      exact hResidual R U hR hU
    _ ≤ M₀ := le_add_of_nonneg_right hExtra
  have hProduct : ‖Q*B - P*A‖ ≤ 2*M^2*ν := by
    have hEq : P*A - Q*B = (P-Q)*A + Q*(A-B) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [norm_sub_rev, hEq]
    calc
      _ ≤ ‖(P-Q)*A‖ + ‖Q*(A-B)‖ := norm_add_le _ _
      _ ≤ ‖P-Q‖*‖A‖ + ‖Q‖*‖A-B‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ (M*ν)*M + M*(M*ν) := by gcongr
      _ = _ := by ring
  have hSharp : ‖symplecticAdjoint A - symplecticAdjoint B‖ ≤ M*ν := by
    rwa [← pulseSharpSub, stationPulseSharpNorm]
  have hUpdateDiff : ‖P'-Q'‖ ≤ M₀*ν := by
    have hEq : P'-Q' = (P-Q) +
        (Z-P*A)*(symplecticAdjoint A - symplecticAdjoint B) + (Q*B-P*A)*symplecticAdjoint B := by
      simp only [P', Q', Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hEq]
    calc
      _ ≤ ‖P-Q‖ + ‖(Z-P*A)*(symplecticAdjoint A - symplecticAdjoint B)‖ +
          ‖(Q*B-P*A)*symplecticAdjoint B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖P-Q‖ + ‖Z-P*A‖*‖symplecticAdjoint A - symplecticAdjoint B‖ +
          ‖Q*B-P*A‖*‖symplecticAdjoint B‖ :=
        add_le_add (add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)) (Matrix.l2_opNorm_mul _ _)
      _ ≤ M*ν + (M + M^2)*(M*ν) + (2*M^2*ν)*M := by
        rw [stationPulseSharpNorm B]
        gcongr
        exact hResidual P A hp ha
      _ = M₀*ν := by dsimp only [M₀]; ring
  have hMν := mul_le_mul_of_nonneg_right hMM hν
  have hMω := mul_le_mul_of_nonneg_right hMM hω
  have hDdiff := hde.trans (mul_le_mul_of_nonneg_right hMω hν)
  obtain ⟨hPIn, hQIn, hIn⟩ :=
    hTrace W P Q A B D E hν hω (hw.trans hMM) (hp.trans hMM) (hq.trans hMM) (hpq.trans hMν)
      (ha.trans hMM) (hb.trans hMM) (hab.trans hMν) (hd.trans hMω) (he.trans hMω) hDdiff
  obtain ⟨hPOut, hQOut, hOut⟩ :=
    hTrace W P' Q' A B D E hν hω (hw.trans hMM) (hUpdate P A hp ha) (hUpdate Q B hq hb)
      hUpdateDiff (ha.trans hMM) (hb.trans hMM) (hab.trans hMν) (hd.trans hMω)
      (he.trans hMω) hDdiff
  refine ⟨(abs_sub _ _).trans ((add_le_add hPIn hPOut).trans_eq (by ring)),
    (abs_sub _ _).trans ((add_le_add hQIn hQOut).trans_eq (by ring)), ?_⟩
  have hEq : g-h = ((P*X*Pᵀ*W).trace - (Q*Y*Qᵀ*W).trace) -
      ((P'*X*(P')ᵀ*W).trace - (Q'*Y*(Q')ᵀ*W).trace) := by
    dsimp only [g, h]
    ring
  rw [hEq]
  exact (abs_sub _ _).trans ((add_le_add hIn hOut).trans_eq (by ring))

end QG.Scalar.Measurements.Stations
