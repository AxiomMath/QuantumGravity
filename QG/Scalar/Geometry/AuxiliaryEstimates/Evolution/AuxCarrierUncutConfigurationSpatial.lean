import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutFieldReadout

/-! The full uncut configuration has the compatible uncut spatial rate
as its actual physical line derivative. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
/-- The original compatible entrance gradient is the only additional
input needed to identify the full configuration’s spatial derivative. -/
theorem CarrierUncutEvolution.hasLineDerivAt_configuration_readout
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor} {Q ρ : ℝ}
    {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    (U : CarrierUncutEvolution c P M Q ρ a v₀) {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (j : ReducedComponent) (i : Axis) (θ : ℝ) (x : Space3)
    (hEntrance : ∀ l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l) :
    HasLineDerivAt ℝ (fun y => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ y).re)
      (evalMode Q (fun l ξ => U.state t (.inr (i.succ,j)) (l,ξ)) θ x).re x (axis i) := by
  let f := sourceDensity 2 (a j)
  let w : ModeDensity := fun l ξ => U.state t (.inl j) (l,ξ)
  let v : ModeDensity := fun l ξ => U.state t (.inr (i.succ,j)) (l,ξ)
  let g₀ := phaseModeDerivative Q i f
  let g := phaseModeDerivative Q i w
  have hf := sourceDensity_measurable 2 (a j)
  have hw (l : ℤ) : Measurable (w l) :=
    (Lp.stronglyMeasurable (U.state t (.inl j))).measurable.comp (measurable_const.prodMk measurable_id)
  have hf₁ : modeSourceNorm 1 1 f < ∞ :=
    ((modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 f).trans_eq
      (modeSourceNorm_sourceDensity 2 (a j))).trans_lt enorm_lt_top
  obtain ⟨H,hH,hBound⟩ := U.state_high
  have hw₃ : MemLp (cylinderWeightedMode 3 w) 2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t (.inl j))).trans
      (hBound t ht (.inl j))).trans_lt hH
  have hw₁ := (developedSource_prices_finite_of_cylinderL2 1 hw hw₃).1
  have hfI := phaseFrequencyIntegrable_of_modeNorm hf hf₁
  have hfMom := phaseFrequency_firstMoment Q hf hf₁
  have hD := ((contDiff_one_evalMode Q θ hf hfI hfMom).differentiable one_ne_zero x).hasFDerivAt
  have hInit := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := axis i)
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    fderiv_evalMode_apply_axis Q θ x i hf hfI hfMom] at hInit
  have hGrad : ∀ l, (fun ξ => U.gradient t i (.inl j) (l,ξ)) =ᵐ[volume] g l :=
    cylinder_ae_section (U.gradient_density t ht i (.inl j))
  have hRep : ∀ l, (g₀ + g) l =ᵐ[volume] v l := fun l => by
    have hAdd := cylinder_ae_section <| Lp.coeFn_add (v₀ (i.succ,j)) (U.gradient t i (.inl j))
    rw [← U.gradient_compatibility t ht i j] at hAdd
    filter_upwards [hEntrance l,hGrad l,hAdd l] with ξ hA hG hV
    simpa only [Pi.add_apply, g₀, v] using (hV.trans (congrArg₂ (· + ·) hA hG)).symm
  have h₀Price : modeSourceNorm 0 1 g₀ < ∞ :=
    (modeSourceNorm_phaseModeDerivative_le Q i 0 hf).trans_lt (ENNReal.mul_lt_top enorm_lt_top hf₁)
  have hgPrice : modeSourceNorm 0 1 g < ∞ :=
    (modeSourceNorm_phaseModeDerivative_le Q i 0 hw).trans_lt (ENNReal.mul_lt_top enorm_lt_top hw₁)
  have hAdd := evalMode_add Q θ x
    (fun l => (phaseModeDerivative_measurable Q i hf l).aestronglyMeasurable)
    (fun l => (phaseModeDerivative_measurable Q i hw l).aestronglyMeasurable) h₀Price hgPrice
  have hEq : (evalMode Q g₀ θ x).re +
      (evalMode Q (fun l ξ => U.gradient t i (.inl j) (l,ξ)) θ x).re = (evalMode Q v θ x).re := by
    rw [evalMode_congr_ae Q θ x hGrad, ← Complex.add_re, ← hAdd, evalMode_congr_ae Q θ x hRep]
  simp_rw [U.configuration_readout ht, Complex.add_re]
  exact ((hInit.add (U.hasLineDerivAt_state_readout ht (.inl j) i θ x))).congr_deriv hEq

end QG.Scalar.Geometry.AuxiliaryPrice
