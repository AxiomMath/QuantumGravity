import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseFourier
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatFlux
import QG.Geometry.Constraints.Boundary

/-! The periodic Fourier equation gives the physical, phasewise
distributional identity for the combined vacuum and nonlinear flux. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 800000

private theorem divergenceModes_eq_sum (Q : ℝ) (F : FluxModes) (j : AuxiliarySlot) :
    divergenceModes Q F j = ∑ i : Axis, phaseModeDerivative Q i (F i j) := by
  funext l k
  simp only [divergenceModes, phaseModeDerivative, Finset.sum_apply]

theorem phaseDivergence_eq_evalMode {Q : ℝ} (t : ℝ) (x : Space3)
    {F : FluxModes} (j : AuxiliarySlot)
    (hF : ∀ i l, Measurable (F i j l))
    (hInt : ∀ i, Integrable (fun p : PhaseFrequency => F i j p.1 p.2) phaseFrequencyMeasure)
    (hMom : ∀ i, Integrable (fun p : PhaseFrequency =>
      ‖phaseFrequency Q p‖ * ‖F i j p.1 p.2‖) phaseFrequencyMeasure) :
    divergence (fun i y => (evalMode Q (F i j) t y).re) x =
      (evalMode Q (divergenceModes Q F j) t x).re := by
  let M (i : Axis) := phaseModeDerivative Q i (F i j)
  have hd (i : Axis) : partialD (fun y => (evalMode Q (F i j) t y).re) i x =
      (evalMode Q (M i) t x).re := by
    have hh := (contDiff_one_evalMode Q t (hF i) (hInt i) (hMom i)).differentiable one_ne_zero x
    change fderiv ℝ (Complex.reCLM ∘ evalMode Q (F i j) t) x (axis i) = _
    rw [fderiv_comp x Complex.reCLM.differentiableAt hh, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q t x i (hF i) (hInt i) (hMom i)]
    rfl
  rw [divergenceModes_eq_sum]
  have hMeas (i : Axis) := phaseModeDerivative_measurable Q i (hF i)
  have hI (i : Axis) := phaseFrequencyIntegrable_modeDerivative Q i (hF i) (hMom i)
  rw [evalMode_finsetSum_integrable Finset.univ M Q t x (fun i _ => hMeas i) (fun i _ => hI i)]
  change (∑ i, partialD (fun y => (evalMode Q (F i j) t y).re) i x) =
    Complex.reCLM (∑ i, evalMode Q (M i) t x)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hd i

/-- For each phase and each compact smooth scalar test, the Fourier
fixed-point equation pairs the real value load against the test and
the real total flux against its gradient with the weak ADM sign. -/
theorem phasewise_fixedPoint_weakFlux {c : Constants} {Q : ℝ} (t : ℝ)
    {b : AuxiliarySlot → ModeDensity} {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, b j l =ᵐ[volume] residualInverseModes c Q G F j l)
    (j : AuxiliarySlot) {g : Function3} (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g)
    (hF : ∀ i l, Measurable ((flatFluxModes c Q b + F) i j l))
    (hInt : ∀ i, Integrable (fun p : PhaseFrequency => (flatFluxModes c Q b + F) i j p.1 p.2)
      phaseFrequencyMeasure)
    (hMom : ∀ i, Integrable (fun p : PhaseFrequency =>
      ‖phaseFrequency Q p‖ * ‖(flatFluxModes c Q b + F) i j p.1 p.2‖) phaseFrequencyMeasure) :
    let integrand := fun x => g x * (evalMode Q (G j) t x).re +
      ∑ i, partialD g i x * (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re
    Integrable integrand ∧ (∫ x, integrand x) = 0 := by
  let T := flatFluxModes c Q b + F
  let v : Vector3 := fun i x => (evalMode Q (T i j) t x).re
  have hv (i : Axis) : ContDiff ℝ 1 (v i) :=
    Complex.reCLM.contDiff.comp (contDiff_one_evalMode Q t (hF i) (hInt i) (hMom i))
  have hdiv (x : Space3) : divergence v x = (evalMode Q (G j) t x).re := by
    rw [phaseDivergence_eq_evalMode t x j hF hInt hMom]
    congr 1
    exact evalMode_congr_ae Q t x (fixedPoint_totalFlux_divergence h j)
  have hdivcont : Continuous (divergence v) := by
    unfold divergence
    exact continuous_finsetSum _ fun i _ => partialD_continuous (hv i) i
  have hL : Integrable (fun x => g x * divergence v x) :=
    (hg.continuous.mul hdivcont).integrable_of_hasCompactSupport hgK.mul_right
  obtain ⟨hR, hibp⟩ := divergence_ibp hv hg hgK
  change Integrable (fun x => g x * (evalMode Q (G j) t x).re + ∑ i, partialD g i x * v i x) ∧
    (∫ x, g x * (evalMode Q (G j) t x).re + ∑ i, partialD g i x * v i x) = 0
  have hEq : (fun x => g x * (evalMode Q (G j) t x).re + ∑ i, partialD g i x * v i x) =
      fun x => g x * divergence v x + ∑ i, partialD g i x * v i x := by
    funext x
    rw [← hdiv x]
  rw [hEq]
  refine ⟨hL.add hR, ?_⟩
  rw [integral_add hL hR, hibp, neg_add_cancel]

end QG.Scalar.Geometry.AuxiliaryPrice
