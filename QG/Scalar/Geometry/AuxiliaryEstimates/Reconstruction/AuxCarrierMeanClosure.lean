import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanRelativeTail

/-! The signed mean-rate inequality with projected quadratic Cauchy data. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private fderiv_carrierCutMeanReadout_apply_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget

private theorem carrierMean_majorant_cut (n : ℕ) (a v : CylinderL2) (b : Space3 → ℝ)
    (hb : ∀ᵐ k ∂volume, ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ ≤ b k) :
    ∀ᵐ k ∂volume, ‖k‖ * ‖cylinderCut n a (0,k)‖ + ‖cylinderCut n v (0,k)‖ ≤ b k := by
  filter_upwards [cylinder_ae_section (cylinderCut_ae n a) 0,
    cylinder_ae_section (cylinderCut_ae n v) 0, hb] with k ha hv hk
  classical
  by_cases h : (0,k) ∈ cylinderCutSet n
  · simpa only [ha, hv, indicator_of_mem h] using hk
  · simpa only [ha, hv, indicator_of_notMem h, norm_zero, mul_zero, add_zero] using
      (show 0 ≤ ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ by positivity).trans hk

/-- On both signs of the slab, the projected slow entrance and a common
mean-forcing envelope give the longitudinal bootstrap's mean inequality.
The same bound controls the time rate and each ordinary spatial rate. -/
theorem carrierRealMean_signed_weak_rates_le (Q : ℝ) (n : ℕ) {t T μ C η : ℝ}
    (ht : |t| < T) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (x : Space3) (u v F : ℝ → CylinderL2)
    (hproj : ∀ s ∈ Ioo (-T) T, cylinderCut n (u s) = u s)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F)
    (a w : CylinderL2) (A V : ModeDensity)
    (ha : ⇑a =ᵐ[phaseFrequencyMeasure] fun p => A p.1 p.2)
    (hw : ⇑w =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    (h₀ : u 0 = cylinderCut n a) (h₁ : v 0 = cylinderCut n w)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ∞) (hC₁ : C₁ < ∞)
    (hA : modeSourceNorm 45 1 A ≤ C₀ * ENNReal.ofReal (μ ^ 2))
    (hV : CarrierSlowBound Q 1 V (C₁ * ENNReal.ofReal (μ ^ 2)))
    (W E : ℝ → ℝ) (hW : ContinuousOn W (uIcc 0 t)) (hE : ContinuousOn E (uIcc 0 t))
    (hErr : ∀ s ∈ uIcc 0 t, E s ≤ η * μ ^ 2)
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |carrierRealMean n F s y| ≤ C * (μ ^ 2 + μ * W s) + E s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y,
      ‖carrierCutRealMeanGradient n F (s,y)‖ ≤ C * (μ ^ 2 + μ * W s) + E s) :
    let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
    let K := CB * μ ^ 2 + ((1 + T) * C) * μ * ∫ s in Ι 0 t, W s
    |carrierRealMean n v t x| ≤ K ∧
      ∀ i : Axis, |(carrierCutRealMeanGradient n u (t,x)) (axis i)| ≤ K := by
  obtain ⟨b, hb, hB, hbnd⟩ := exists_carrierMeanEntrance_quadratic_majorant Q a w A V
    ha hw hC₀ hC₁ hA hV
  let P (s : ℝ) := C * (μ ^ 2 + μ * W s) + E s
  have hP : ContinuousOn P (uIcc 0 t) :=
    ((continuousOn_const.add (hW.const_mul μ)).const_mul C).add hE
  have hb' : ∀ᵐ k ∂volume, ‖k‖ * ‖(u 0) (0,k)‖ + ‖(v 0) (0,k)‖ ≤ b k := by
    rw [h₀, h₁]
    exact carrierMean_majorant_cut n a w b hB
  have hR := carrierRealMean_signed_rates_le Q n ht x u v F hproj hu hv hF hb hb' P P hP hP hFM hDN
  have hI := intervalIntegrable_iff.mp (hP.intervalIntegrable (μ := volume))
  have hI' : (∫ s in Ι 0 t, (P s + T * P s)) = (1 + T) * ∫ s in Ι 0 t, P s := by
    rw [integral_add hI (hI.const_mul T), integral_const_mul, add_mul, one_mul]
  have hbound (L : ℝ) (hL : L ≤ ‖(auxFourierNormalization : ℂ)‖ * (∫ k, b k) +
      ∫ s in Ι 0 t, (P s + T * P s)) :=
    carrierMeanBudget_absorb_relative_defect
      (C₀ := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal))
      ht.le hC hη (fun _ => L) W E hW hE hErr (by
        rw [hI'] at hL
        exact hL.trans (add_le_add hbnd le_rfl))
  exact ⟨hbound _ hR.1, fun i => hbound _ (hR.2 i)⟩

/-- Under gradient compatibility, the ordinary derivative of the
configuration mean is exactly the phase mean of the physical rate. This
includes the longitudinal rate with the shifted Fourier multiplier. -/
theorem carrierCutRealMeanGradient_eq_carrierPhaseMean_rate
    (Q : ℝ) (n : ℕ) (u : ℝ → CylinderL2) (r : CylinderL2) (t : ℝ)
    (x : Space3) (i : Axis) (hr : r = cylinderCutDerivative Q n i (u t)) :
    carrierCutRealMeanGradient n u (t,x) (axis i) =
      carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => cylinderCut n r (l,k)) θ x).re) := by
  rw [carrierPhaseMean_evalMode_cylinderCut, hr]
  have he : carrierCutRealMeanGradient n u (t,x) (axis i) =
      carrierRealMean n (fun s => cylinderCutDerivative 0 n i (u s)) t x := by
    simp [carrierCutRealMeanGradient, axis, EuclideanSpace.proj, PiLp.single_apply]
  rw [he]
  change (carrierCutMeanReadout n x (cylinderCutDerivative 0 n i (u t))).re = _
  rw [← fderiv_carrierCutMeanReadout_apply_axis 0,
    fderiv_carrierCutMeanReadout_apply_axis Q]

end QG.Scalar.Geometry.AuxiliaryPrice
