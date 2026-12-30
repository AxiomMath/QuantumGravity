import QG.Scalar.Measurements.Stations.Readout.StationRowMean
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCoefficient

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private pulseSymplecticNorm_le_one from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

private theorem stationRowCalibration_coefficient {α : Type} [Fintype α]
    (K : Matrix (AxisIndex α) (AxisIndex α) ℝ) :
    (stationPulseCoefficient K).rank ≤ K.rank ∧ ‖stationPulseCoefficient K‖ ≤ ‖K‖ := by
  constructor
  · rw [stationPulseCoefficient, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4:ℝ) ≠ 0))]
    exact Matrix.rank_mul_le_left _ _
  · rw [stationPulseCoefficient, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    apply (Matrix.l2_opNorm_mul K (-symplecticMatrix α)).trans
    rw [norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg K) (pulseSymplecticNorm_le_one α)

private theorem stationRowCalibration_self {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) : ‖P - P‖ ≤ (0:ℝ) := by
  rw [sub_self, Matrix.l2_opNorm_def, map_zero, norm_zero]

/-- The pulled pulse coefficients give uniform bounds for both calibration traces
and their difference, with dimension dependence only through the number of modes. -/
theorem stationRowCalibration {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (W : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
      (P Q : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      {ν ω : ℝ}, 0 ≤ ν → 0 ≤ ω → ‖W‖ ≤ M →
    ‖P‖ ≤ M → ‖Q‖ ≤ M → ‖P-Q‖ ≤ M*ν →
    ‖A‖ ≤ M → ‖B‖ ≤ M → ‖A-B‖ ≤ M*ν →
    ‖D‖ ≤ M*ω → ‖E‖ ≤ M*ω → ‖D-E‖ ≤ M*ω*ν →
    let X := stationPulseCoefficient (stationPulseJet A D)
    let Y := stationPulseCoefficient (stationPulseJet B E)
    let d : ℝ := Fintype.card β
    |(P*X*Pᵀ*W).trace| ≤ C*d*ω ∧
    |(Q*Y*Qᵀ*W).trace| ≤ C*d*ω ∧
    |(P*X*Pᵀ*W).trace - (Q*Y*Qᵀ*W).trace| ≤ C*d*ω*ν := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let J := (2 * M + M^3) * M
  let K := (4 * M + 4 * M^3) * M
  let F := 6 * M^3 * J
  let G := 12 * M^3 * (2 * J + K)
  let C := 1 + F + G
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hCF : F ≤ C := by dsimp only [C]; linarith
  have hCG : G ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro α β γ _ _ _ W P Q A B D E ν ω hν hω hw hp hq hpq ha hb hab hd he hde X Y d
  let r := 3 * Fintype.card (AxisIndex β)
  have hr : (r : ℝ) = 6 * d := by
    simp [r, d, Fintype.card_prod]
    ring
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hCoeff (U V : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (hu : ‖U‖ ≤ M) (hv : ‖V‖ ≤ M * ω) : ‖stationPulseCoefficient (stationPulseJet U V)‖ ≤ J * ω :=
    calc
      _ ≤ ‖stationPulseJet U V‖ := (stationRowCalibration_coefficient _).2
      _ ≤ (2 * ‖U‖ + ‖U‖^3) * ‖V‖ := stationPulseJet_bound U V
      _ ≤ (2 * M + M^3) * (M * ω) := by gcongr
      _ = _ := by dsimp only [J]; ring
  have hx : ‖X‖ ≤ J * ω := hCoeff A D ha hd
  have hy : ‖Y‖ ≤ J * ω := hCoeff B E hb he
  have rx : X.rank ≤ r :=
    (stationRowCalibration_coefficient (stationPulseJet A D)).1.trans (stationPulseRank A D D).1
  have ry : Y.rank ≤ r :=
    (stationRowCalibration_coefficient (stationPulseJet B E)).1.trans (stationPulseRank B E E).1
  have hXY : ‖X - Y‖ ≤ K * ω * ν := by
    have hEq : X - Y = stationPulseCoefficient (stationPulseJet A D - stationPulseJet B E) := by
      simp only [X, Y, stationPulseCoefficient, Matrix.sub_mul, smul_sub]
    rw [hEq]
    calc
      _ ≤ ‖stationPulseJet A D - stationPulseJet B E‖ := (stationRowCalibration_coefficient _).2
      _ ≤ (2 * M + 3 * M^3) * ω * (M * ν) + (2 * M + M^3) * ω * (M * ν) :=
        stationRowMean_jet A B D E ha hb hd he hω hab (hde.trans_eq (by ring))
      _ = _ := by dsimp only [K]; ring
  obtain ⟨_, _, _, _, hxTrace, hTraceDiff⟩ :=
    stationRowMean W P Q X Y hw hp hq hx hy hpq hXY rx ry
  obtain ⟨_, _, _, _, hyTrace, _⟩ :=
    stationRowMean W Q Q Y Y (δ := 0) (ε := 0) hw hq hq hy hy
      (stationRowCalibration_self Q) (stationRowCalibration_self Y) ry ry
  have hTraceScale : (r : ℝ) * (M^2 * (J * ω)) * M = F * d * ω := by
    rw [hr]
    dsimp only [F]
    ring
  have hTraceBound : F * d * ω ≤ C * d * ω :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF hd0) hω
  refine ⟨hxTrace.trans (hTraceScale.trans_le hTraceBound),
    hyTrace.trans (hTraceScale.trans_le hTraceBound), ?_⟩
  calc
    _ ≤ 2 * (r : ℝ) * (2 * M * (J * ω) * (M * ν) + M^2 * (K * ω * ν)) * M := hTraceDiff
    _ = G * d * ω * ν := by rw [hr]; dsimp only [G]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCG hd0) hω) hν

end QG.Scalar.Measurements.Stations
