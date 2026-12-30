import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMovingGate
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel
open scoped ContDiff ENNReal
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylTraceRemainder (fillingTT_gate)
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

/-- The literal component of the two-position potential before inserting the
original incoming lift. The first-leg Fourier normalization multiplies the
screened inverse Cauchy entries and the installed moving gate. -/
def whiteWickCauchyPair_actualGateSymbol (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u L K ℓ : ℝ) (q : Plane) : ℂ :=
  (ℓ/(2*Real.pi))^(3/2 : ℝ) •
    (whiteWickCauchyInverseEntry c.hbar i₁ (a 1) q.1 *
      whiteWickCauchyInverseEntry c.hbar i₂ (a 2) q.2 *
      (whiteWickPairSymbol c cut a q.1 q.2 *
        fillingTT_gate (L/2) (2*u) (L^2/2) ((ℓ/K) • (-q.1-q.2)) (a 0) j))

/-- Summing the normalized components recovers the paired inverse columns
applied to the original screened input of the differentiated shear. -/
theorem whiteWickCauchyPair_actualGate_sum (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ : Component) (u L K ℓ : ℝ) (h : ComponentSpace Component) (q : Plane) :
    whiteWickCauchyInverseEntry c.hbar i₁ (a 1) q.1 *
      whiteWickCauchyInverseEntry c.hbar i₂ (a 2) q.2 *
        firstLeg (a 0) (fun k => actualSymbol c cut k a)
          (gatedCollarMomentum (L/2) (2*u) (L^2/2) K ℓ h) q =
      ∑ j : Component, whiteWickSumInput (-ℓ)
        (whiteWickCauchyPair_actualGateSymbol c cut a i₁ i₂ j u L K ℓ) (h j) q := by
  rw [whiteWickCauchyPair_sumInput]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [whiteWickSumInput, whiteWickCauchyPair_actualGateSymbol, Complex.real_smul]
  ring

/-- The installed symbol, including its physical normalization, has support
in the fixed outgoing momentum ball and the same derivative price. -/
theorem whiteWickCauchyPair_normalizedGate_fderiv_le (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u : ℝ) (hu : 0 ≤ u) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧
      ∀ {ℓ K L : ℝ}, 0 < ℓ → 0 < K → 0 < L → L ≤ 1 →
        let s := ℓ/K
        let S := 2/((L/2)/s)
        let U := S * Real.sqrt (Real.log (2+S))
        let P := max (2*U) (2*s * ((L/2)^2)⁻¹)
        let V := (ℓ / (2*Real.pi))^(3/2 : ℝ) *
          ((U^5 * U^5) * ((S^(1/2 : ℝ) * Real.log (2+S)) * (L/2)^(-9/2 : ℝ)))
        let M := whiteWickCauchyPair_actualGateSymbol c cut a i₁ i₂ j u L K ℓ
        1 ≤ U → ContDiff ℝ ∞ M ∧ tsupport M ⊆ Metric.closedBall 0 2 ∧
          ∀ k q, ‖iteratedFDeriv ℝ k M q‖ ≤ A k * V * P^k := by
  obtain ⟨A, hA, hSymbol⟩ := whiteWickCauchyPair_actualGate_fderiv_le c cut a i₁ i₂ j u hu
  obtain ⟨_, _, hGate⟩ := whiteWickIncomingGate_fderiv_le u hu (a 0) j
  refine ⟨A, hA, ?_⟩
  intro ℓ K L hℓ hK hL hL₁ s S U P V M hU
  have hs : 0 < s := div_pos hℓ hK
  have ht : 0 < (L/2)/s := div_pos (by positivity) hs
  obtain ⟨hSmooth, _, hJets⟩ := hSymbol hL hL₁ hs hU
  obtain ⟨_, hBelow, _⟩ := hGate hL hL₁ hs
  let B : ℝ := (ℓ/(2*Real.pi))^(3/2 : ℝ)
  have hB : 0 ≤ B := by positivity
  refine ⟨hSmooth.const_smul B, ?_, ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro q hq
    have hg : fillingTT_gate (L/2) (2*u) (L^2/2) (s • (-q.1-q.2)) (a 0) j ≠ 0 := by
      intro hz
      exact hq (by simp [M, whiteWickCauchyPair_actualGateSymbol, s] at hz ⊢; simp [hz])
    have ha : whiteWickPairSymbol c cut a q.1 q.2 ≠ 0 := fun hz =>
      hq (by simp [M, whiteWickCauchyPair_actualGateSymbol, hz])
    have hIn : (L/2)/s ≤ ‖q.1+q.2‖ := le_of_not_gt (fun hz => hg (hBelow q hz))
    have hBand := oneDate_whiteWick_outgoingBand c cut a ht q.1 q.2 hIn ha
    exact mem_closedBall_zero_iff.mpr (max_le hBand.1.2.le hBand.2.2.le)
  · intro k q
    unfold M whiteWickCauchyPair_actualGateSymbol
    rw [iteratedFDeriv_const_smul_apply' (hSmooth.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg hB]
    exact (mul_le_mul_of_nonneg_left (hJets k q) hB).trans_eq (by dsimp [B, V]; ring)

/-- On a fixed three-dimensional lift support, Hölder converts the physical
`L²` norm to the `L¹` moment in the oscillatory integral. -/
theorem whiteWickCompactLift_l1 (R : ℝ) {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (hgR : ∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) :
    Integrable g volume ∧
      (∫ z, ‖g z‖) ≤ ((volume : Measure Space3).real (Metric.closedBall 0 R))^(1/2 : ℝ) *
        (eLpNorm g 2 volume).toReal := by
  let Z := Metric.closedBall (0 : Space3) R
  have hZc : IsCompact Z := isCompact_closedBall _ _
  have hZm : MeasurableSet Z := hZc.isClosed.measurableSet
  have hZZ : Z.indicator g =ᵐ[volume] g := by
    filter_upwards [hgR] with z hz
    by_cases h : z ∈ Z
    · simp [h]
    · rw [indicator_of_notMem h, hz (lt_of_not_ge fun h' => h (mem_closedBall_zero_iff.mpr h'))]
  have : IsFiniteMeasure ((volume : Measure Space3).restrict Z) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hZc.measure_lt_top⟩
  have hgZ : MemLp g 2 ((volume : Measure Space3).restrict Z) := hg.restrict Z
  have h1gZ : IntegrableOn g Z volume :=
    memLp_one_iff_integrable.mp (hgZ.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2))
  have h1g := h1gZ.integrable_indicator hZm
  refine ⟨h1g.congr hZZ, ?_⟩
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hgZ.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at hH
  have hCalc : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  rw [hCalc] at hH
  have hFin : (volume : Measure Space3) Z ^ (1/2 : ℝ) < (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hZc.measure_ne_top
  have hH' := ENNReal.toReal_mono (ENNReal.mul_ne_top hgZ.eLpNorm_ne_top hFin.ne) hH
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, eLpNorm_one_eq_lintegral_enorm hgZ.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hgZ.aestronglyMeasurable] at hH'
  have hLp : eLpNorm g 2 ((volume : Measure Space3).restrict Z) = eLpNorm g 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hZm.nullMeasurableSet]
    exact eLpNorm_congr_ae hZZ
  have hNormEq : (fun z => ‖Z.indicator g z‖) =ᵐ[volume] (fun z => ‖g z‖) := hZZ.fun_comp norm
  rw [← integral_congr_ae hNormEq]
  simp_rw [norm_indicator_eq_indicator_norm, integral_indicator hZm]
  simpa only [hLp, mul_comm, Measure.real] using hH'

end QG.Scalar.Laboratory
