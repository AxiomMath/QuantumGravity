import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedDuhamel

/-! The time compression defect is small in the value and first ordinary
derivative of the cutoff phase mean. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiff_one_carrierCutMeanReadout from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget

open private cutPrice_bound cutDensity cutDensity_measurable cutWeightBound cutWeightBound_nonneg
  cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

private theorem exists_carrierCutRealMean_l2_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (f : CylinderL2) (x : Space3),
      let B := K * (1 + 2 * (n : ℝ) ^ 2) ^ 3 * ‖f‖
      |carrierRealMean n (fun _ => f) 0 x| ≤ B ∧
        ‖carrierCutRealMeanGradient n (fun _ => f) (0,x)‖ ≤ B := by
  obtain ⟨K, hK, hprice⟩ := cutPrice_bound
  let A := ‖(auxFourierNormalization : ℂ)‖ * K.toReal
  have hA : 0 ≤ A := by positivity
  refine ⟨3 * A, by positivity, ?_⟩
  intro n f x
  let g := cutDensity n f
  let B := A * (1 + 2 * (n : ℝ) ^ 2) ^ 3 * ‖f‖
  have hB : 0 ≤ B := by positivity
  have hn : modeSourceNorm 1 1 g ≤ (K * ‖cutWeightBound 3 n‖ₑ) * ‖f‖ₑ :=
    hprice 1 n f (Or.inl rfl)
  have hprice' (z : ℂ)
      (hz : ‖z‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm 1 1 g) :
      ‖z‖ ≤ B := by
    have htop : ‖(auxFourierNormalization : ℂ)‖ₑ * ((K * ‖cutWeightBound 3 n‖ₑ) * ‖f‖ₑ) ≠ ∞ :=
      ENNReal.mul_ne_top enorm_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne enorm_ne_top) enorm_ne_top)
    have h := ENNReal.toReal_mono htop (hz.trans (mul_le_mul_right hn _))
    simpa only [toReal_enorm, ENNReal.toReal_mul, A, B, cutWeightBound, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 + 2 * (n : ℝ) ^ 2) ^ 3), mul_assoc] using h
  have hVal : |carrierRealMean n (fun _ => f) 0 x| ≤ B := by
    rw [carrierRealMean, carrierCutMeanReadout_apply]
    exact (Complex.abs_re_le_norm _).trans (hprice' _
      ((carrierMeanReadout_enorm_le x (cutDensity_measurable n f 0).aestronglyMeasurable).trans
        (mul_le_mul_right (modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 g) _)))
  let D := carrierCutRealMeanGradient n (fun _ => f) (0,x)
  have hGrad (i : Axis) : ‖D (axis i)‖ ≤ B := by
    have hd : ‖fderiv ℝ (carrierMeanReadout g) x (axis i)‖ ≤ B := by
      rw [fderiv_carrierMeanReadout_apply_axis g x i (cutDensity_measurable n f) (cutPrice_finite 1 n f).1]
      apply hprice'
      refine (carrierMeanReadout_enorm_le x
        ((phaseModeDerivative_measurable 0 i (cutDensity_measurable n f)) 0).aestronglyMeasurable).trans ?_
      apply mul_le_mul_right
      simpa using modeSourceNorm_phaseModeDerivative_le 0 i 0 (cutDensity_measurable n f)
    have hD := hasFDerivAt_carrierRealMean_space n (fun _ => f) 0 x
    have hd' := (Complex.reCLM.hasFDerivAt.comp x
      ((contDiff_one_carrierCutMeanReadout n f).differentiable one_ne_zero x).hasFDerivAt)
    have hfun : (fun y => carrierCutMeanReadout n y f) = carrierMeanReadout g :=
      funext fun y => carrierCutMeanReadout_apply n y f
    rw [hfun] at hd'
    have hvalue : carrierRealMean n (fun _ => f) 0 = Complex.reCLM ∘ carrierMeanReadout g := by
      funext y
      exact congrArg Complex.re (congrFun hfun y)
    have hEq : D = Complex.reCLM.comp (fderiv ℝ (carrierMeanReadout g) x) := by
      rw [show D = _ from hD.fderiv.symm, hvalue, hd'.fderiv]
    rw [hEq, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hd
  have hop : ‖D‖ ≤ 3 * B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    calc
      ‖D y‖ = ‖∑ i : Axis, D (y i • axis i)‖ := by rw [← map_sum, QG.Geometry.axis_sum]
      _ ≤ ∑ i : Axis, ‖D (y i • axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Axis, ‖y‖ * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le y i) (hGrad i) (norm_nonneg _) (norm_nonneg _)
      _ = 3 * B * ‖y‖ := by simp [Axis, nsmul_eq_mul]; ring
  dsimp only
  rw [show 3 * A * (1 + 2 * (n : ℝ) ^ 2) ^ 3 * ‖f‖ = 3 * B by unfold B; ring]
  exact ⟨hVal.trans (by linarith), hop⟩

/-- A common order-eight Fourier bound for the divided acceleration
makes both real time-compression readouts arbitrarily small relative to
the fixed quadratic scale. All inputs and spatial points share one cutoff. -/
theorem eventually_carrierMeanCompression_defect_le {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f : CylinderL2) (x : Space3),
      ‖a‖ ≤ 1 / 2 →
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      let P := cylinderCut n
      let d := Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f)) - P f
      |carrierRealMean n (fun _ => d) 0 x| ≤ η * μ ^ 2 ∧
        ‖carrierCutRealMeanGradient n (fun _ => d) (0,x)‖ ≤ η * μ ^ 2 := by
  obtain ⟨K, hK, hread⟩ := exists_carrierCutRealMean_l2_bound
  let b (n : ℕ) : ℝ := 1 + (n : ℝ) ^ 2
  have hbase : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hsmall : Tendsto (fun n => K * 8 * G.toReal * (b n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hbase).const_mul (K * 8 * G.toReal)
  filter_upwards [hsmall.eventually_lt_const (show 0 < η * μ ^ 2 by positivity)] with n hn
  intro a f x ha hf
  dsimp only
  let P := cylinderCut n
  let d := Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f)) - P f
  have hL2 : ‖d‖ ≤ ((b n) ^ 4)⁻¹ * G.toReal := by
    have hh := (enorm_cylinderTimeBlock_inverse_undivided_sub_cut_le n 4 a ha f).trans
      (mul_le_mul_right hf _)
    have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne) hh
    simpa only [d, P, b, toReal_enorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1 + (n : ℝ) ^ 2) ^ 4)⁻¹)] using hh'
  have hPoly : (1 + 2 * (n : ℝ) ^ 2) ^ 3 ≤ 8 * (b n) ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold b; linarith) 3
  have hb : 0 < b n := by unfold b; positivity
  have hcost : K * (1 + 2 * (n : ℝ) ^ 2) ^ 3 * ‖d‖ ≤ η * μ ^ 2 := by
    calc
      _ ≤ (K * (8 * (b n) ^ 3)) * (((b n) ^ 4)⁻¹ * G.toReal) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPoly hK) hL2 (norm_nonneg _) (by positivity)
      _ = K * 8 * G.toReal * (b n)⁻¹ := by field_simp
      _ ≤ η * μ ^ 2 := hn.le
  exact ⟨(hread n d x).1.trans hcost, (hread n d x).2.trans hcost⟩

/-- In the actual compressed flat-wave forcing, a common ordinary
order-eight Fourier bound on the acceleration and flat forcing controls
both defects. The only remaining low-order prices are those of the
unprojected phase mean and its ordinary spatial derivative. -/
theorem eventually_carrierCompressedMeanSource_bounds {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
      (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (j : ReducedComponent) (x : Space3) (B D : ℝ),
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      let F := cylinderCompressedWaveForcing P M s n Q a u j
      ‖cylinderMassSource M s (configurationSources s n a u)‖ ≤ 1 / 2 →
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ G →
      |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ B →
      ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤ D →
      |carrierRealMean n (fun _ => F) 0 x| ≤ B + η * μ ^ 2 ∧
        ‖carrierCutRealMeanGradient n (fun _ => F) (0,x)‖ ≤ D + η * μ ^ 2 := by
  have hη' : 0 < η / 2 := by positivity
  filter_upwards [eventually_carrierRealMean_source_bounds hμ hη' hG,
    eventually_carrierMeanCompression_defect_le hμ hη' hG] with n hcut hcompression
  intro c P M s Q a u j x B D
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
  let F := cylinderCompressedWaveForcing P M s n Q a u j
  let m := cylinderMassSource M s (configurationSources s n a u)
  let V := cylinderCompressedField P M s n Q a u (.inr (0,j))
  let d := V - cylinderCut n f
  change ‖m‖ ≤ 1 / 2 → _ → _ → _ → _ → _
  intro hm hf hU hB hD
  have hd : |carrierRealMean n (fun _ => d) 0 x| ≤ (η / 2) * μ ^ 2 ∧
      ‖carrierCutRealMeanGradient n (fun _ => d) (0,x)‖ ≤ (η / 2) * μ ^ 2 := by
    simpa only [d, V, cylinderCompressedField, cylinderBeforeDivision, Fin.cases_zero] using
      hcompression m f x hm hf
  have hcutEq : cylinderCut n (F - U) = cylinderCut n d := by
    simp only [F, U, V, d, cylinderCompressedWaveForcing, map_sub, cylinderCut_idem]
    abel
  have hvalue : carrierRealMean n (fun _ => F - U) 0 = carrierRealMean n (fun _ => d) 0 := by
    funext y
    simp only [carrierRealMean, carrierCutMeanReadout_apply, hcutEq]
  have hgrad : carrierCutRealMeanGradient n (fun _ => F - U) (0,x) =
      carrierCutRealMeanGradient n (fun _ => d) (0,x) := by
    rw [← (hasFDerivAt_carrierRealMean_space n (fun _ => F - U) 0 x).fderiv, hvalue,
      (hasFDerivAt_carrierRealMean_space n (fun _ => d) 0 x).fderiv]
  have h := hcut x F U B D ((η / 2) * μ ^ 2) ((η / 2) * μ ^ 2) hU hB hD
    (by rw [hvalue]; exact hd.1) (by rw [hgrad]; exact hd.2)
  have he (R : ℝ) : R + (η / 2) * μ ^ 2 + (η / 2) * μ ^ 2 = R + η * μ ^ 2 := by ring
  exact ⟨h.1.trans_eq (he B), h.2.trans_eq (he D)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
