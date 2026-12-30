import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedEnvelopePrice

/-! The true angular derivative of the rate on the same uncut orbit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private envelopeDerivative envelopeDerivative_space from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
/-- The shifted longitudinal price and the reached energy reserve bound
the unshifted angular derivative of the actual limiting rate. -/
theorem eventually_carrierUncut_angularRate_price_of_comparison :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      ∀ {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
        {ρ B G : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
        {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      CarrierUncutComparison S B U u → 0 ≤ G →
      (∀ t ∈ Icc (-ρ) ρ, ∀ k θ x,
        ‖(evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x).re‖ ≤ G*Q*weakScale S) →
      ∀ t ∈ Icc (-ρ) ρ, ∀ (k : ReducedRate) θ x, ∃ v : ℝ,
        HasDerivAt (fun φ => (evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) φ x).re) v θ ∧
        ‖v‖ ≤ (G+1)*weakScale S := by
  obtain ⟨K,hK,hSob⟩ := exists_cylinderRescaled_derivative_sup_bound
  have hScale := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 197/200)).eventually_ge_atTop (2*K.toReal)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hScale] with S hS hScale
  intro Q hSQ c P M ρ B G a v₀ U u hu hG hLong t ht k θ x
  let ε := S^(-1/2000 : ℝ)
  let μ := weakScale S
  let cap := S^(1/100 : ℝ)
  let R := (ε^10)⁻¹*((2*cap)*μ)
  have hSpos := zero_lt_one.trans hS
  have hQ := hSpos.trans_le hSQ
  have hε : 0 < ε := Real.rpow_pos_of_pos hSpos _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 ≤ μ := weakScale_nonneg hS.le
  have hcap : 0 ≤ cap := Real.rpow_nonneg hSpos.le _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRealScale : K.toReal * R ≤ Q*μ := calc
    _ = (2*K.toReal)*(S^(3/200 : ℝ))*μ := by
      dsimp only [R, ε, cap]
      have hp : ((S^(-1/2000 : ℝ))^10)⁻¹ * S^(1/100 : ℝ) = S^(3/200 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSpos.le, ← Real.rpow_neg hSpos.le,
          ← Real.rpow_add hSpos]
        norm_num
      rw [← hp]
      ring
    _ ≤ (S^(197/200 : ℝ))*(S^(3/200 : ℝ))*μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity)) hμ
    _ = S*μ := by rw [← Real.rpow_add hSpos]; norm_num
    _ ≤ Q*μ := mul_le_mul_of_nonneg_right hSQ hμ
  have hHigh : ∀ᶠ n : ℕ in atTop,
      eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t (.inr k) (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal R := by
    filter_upwards [hu.reached] with n hn
    have hh := (hn.2 t ht).1
    have hRate := enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
      (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u n t)))
      (fun k => u n t (.inr k)) hh.timeRows k
    rw [hh.support (.inr k)] at hRate
    have hMeas (l : ℤ) : Measurable (fun ξ => u n t (.inr k) (l,ξ)) :=
      (Lp.stronglyMeasurable (u n t (.inr k))).measurable.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (ε^10)⁻¹)]
    refine (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 5 2 hMeas).trans (mul_le_mul' le_rfl
      (hRate.trans (ENNReal.ofReal_le_ofReal ?_)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh.rateCap (by norm_num)
  let f : ModeDensity := fun l ξ => U.state t (.inr k) (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable (U.state t (.inr k))).measurable.comp (measurable_const.prodMk measurable_id)
  have hF := cylinderWeightedNorm_le_of_tendsto 5
    ((tendstoUniformlyOn_cylinderState_apply hu.state_limit (.inr k)).tendsto_at ht) hHigh
  have hF₃ : MemLp (cylinderWeightedMode 3 f) 2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t (.inr k))).trans hF).trans_lt ENNReal.ofReal_lt_top
  have hF₁ := (developedSource_prices_finite_of_cylinderL2 1 hf hF₃).1
  have hOrd : ‖(evalMode 0 (phaseModeDerivative 0 2 f) θ x).re‖ ≤ Q*μ := by
    have h := hSob (ε := 1) zero_lt_one hf (m := 5) (d := 1) (by decide)
      (fun _ => some (2 : Axis).succ) 0 θ x
    have hRow : cylinderEnvelopeDifferentiated 1 (fun _ : Fin 1 => some (2 : Axis).succ) f =
        phaseModeDerivative 0 2 f := by
      have he : cylinderEnvelopeDifferentiated 1 (fun _ : Fin 1 => some (2 : Axis).succ) f =
          envelopeDerivative 1 (2 : Axis).succ f := by
        ext l ξ
        simp only [cylinderEnvelopeDifferentiated,Fin.prod_univ_one,envelopeDerivative]
      rw [he, envelopeDerivative_space]
      simp
    have hWeight : cylinderRescaledMode 1 5 f = cylinderWeightedMode 5 f := by
      funext p
      simp [cylinderRescaledMode,cylinderWeightedMode]
    rw [hRow, hWeight, Real.one_rpow, ENNReal.ofReal_one, mul_one] at h
    have hBound := h.trans (mul_le_mul' le_rfl hF)
    have hNorm := ENNReal.toReal_mono (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) hBound
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] at hNorm
    exact ((Complex.abs_re_le_norm _).trans hNorm).trans hRealScale
  have hEq : evalMode 0 (phaseModeDerivative Q 2 f) θ x =
      evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x := by
    exact (evalMode_congr_ae 0 θ x (cylinder_ae_section (U.gradient_density t ht 2 (.inr k)))).symm
  have hShift := congrArg Complex.re (evalMode_liftedDerivative_unshifted_eq hf hF₁ Q θ x 2)
  rw [hEq] at hShift
  simp only [ite_true, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hShift
  refine ⟨_, hasDerivAt_evalMode_angular_re hf hF₁ θ x,?_⟩
  have hMul : Q*(evalMode 0 (angularModeDerivative f) θ x).re =
      (evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x).re -
        (evalMode 0 (phaseModeDerivative 0 2 f) θ x).re := by linarith only [hShift]
  apply le_of_mul_le_mul_left _ hQ
  rw [← Real.norm_of_nonneg hQ.le, ← norm_mul, hMul]
  calc
    _ ≤ ‖(evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x).re‖ +
        ‖(evalMode 0 (phaseModeDerivative 0 2 f) θ x).re‖ := norm_sub_le _ _
    _ ≤ G*Q*μ + Q*μ := add_le_add (hLong t ht k θ x) hOrd
    _ = ‖Q‖ * ((G+1)*μ) := by rw [Real.norm_of_nonneg hQ.le]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
