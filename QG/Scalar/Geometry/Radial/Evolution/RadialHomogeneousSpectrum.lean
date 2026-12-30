import QG.Scalar.Geometry.Radial.Mesh.RadialTTShiftL2
import QG.Scalar.Fields.Peierls.WaitAngularFourierInverse

/-! Angular reconstruction of an auxiliary coefficient from its Dirichlet
gradient. This applies also to a coefficient with a non-L² spatial tail. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Scalar.Fields
open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def radialPotentialSpectrum (D : Axis → FourierLp) (k : Space3) : ℂ :=
  (∑ j : Axis, (k j : ℂ) * D j k) / (Complex.I * (‖k‖ : ℂ) ^ 2)

private theorem radialPotentialSpectrum_measurable (D : Axis → FourierLp) :
    Measurable (radialPotentialSpectrum D) := by
  have hD (i : Axis) : Measurable (D i : Space3 → ℂ) := (Lp.stronglyMeasurable (D i)).measurable
  unfold radialPotentialSpectrum
  fun_prop

private theorem radialPotentialSpectrum_gradient (D : Axis → FourierLp)
    (hComm : ∀ i j : Axis, ∀ᵐ k ∂volume, (k i : ℂ) * D j k = (k j : ℂ) * D i k)
    (i : Axis) : derivWeight i (radialPotentialSpectrum D) =ᵐ[volume] D i := by
  filter_upwards [ae_all_iff.mpr (hComm i), Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hComm' hk
  have hNorm : (∑ j : Axis, (k j : ℂ)^2) = (‖k‖ : ℂ)^2 := by
    have hr : (∑ j : Axis, (k j)^2) = ‖k‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    exact_mod_cast hr
  have hDen : (‖k‖ : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
  change (k i : ℂ) * Complex.I * ((∑ j : Axis, (k j : ℂ) * D j k) /
    (Complex.I * (‖k‖ : ℂ)^2)) = D i k
  rw [← mul_div_assoc, mul_comm (k i : ℂ) Complex.I, mul_assoc,
    mul_div_mul_left _ _ Complex.I_ne_zero, Finset.mul_sum]
  have he :
      (∑ j : Axis, (k i : ℂ) * ((k j : ℂ) * D j k)) = (‖k‖ : ℂ)^2 * D i k := by
    rw [← hNorm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm (k i : ℂ), hComm' j, ← mul_assoc, ← pow_two]
  rw [he]
  exact mul_div_cancel_left₀ _ hDen

private theorem radialPotentialSpectrum_size (D : Axis → FourierLp) (k : Space3) :
    ‖k‖ * ‖radialPotentialSpectrum D k‖ ≤ ∑ i, ‖D i k‖ := by
  by_cases hk : k = 0
  · simpa only [hk, norm_zero, zero_mul] using (Finset.sum_nonneg fun i _ => norm_nonneg (D i 0))
  have hPos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  rw [radialPotentialSpectrum, norm_div, norm_mul, Complex.norm_I, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hPos.le, ← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos hPos), pow_two, mul_left_comm (∑ i, ‖D i k‖)]
  apply mul_le_mul_of_nonneg_left _ hPos.le
  calc
    _ ≤ ∑ i : Axis, ‖(k i : ℂ) * D i k‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [mul_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k i) (norm_nonneg _)

private theorem radial_partialD_inverseReal {d : Space3 → ℂ} (hd : Integrable d)
    (hD : Integrable (fun k : Space3 => ‖k‖ * ‖d k‖)) :
    Differentiable ℝ (inverseReal d) ∧
      ∀ i : Axis, partialD (inverseReal d) i = inverseReal (derivWeight i d) := by
  let T : Space3 →L[ℝ] Space3 := (-(2 * Real.pi)⁻¹) • ContinuousLinearMap.id ℝ Space3
  have hForm : radialAngularInverse d = fun x => (radialAngularFactor : ℂ) * 𝓕 d (T x) := by
    funext x
    rw [radialAngularInverse, Real.fourierInv_eq_fourier_neg]
    simp [T, neg_smul]
  have hDiff : Differentiable ℝ (radialAngularInverse d) := by
    rw [hForm]
    intro x
    exact (((Real.hasFDerivAt_fourier hd hD (T x)).comp x T.hasFDerivAt).const_mul _).differentiableAt
  have hReal : inverseReal d = fun x => (radialAngularInverse d x).re :=
    funext (radialAngularInverse_re d · |>.symm)
  refine ⟨hReal ▸ Complex.reCLM.differentiable.comp hDiff, fun i => ?_⟩
  funext x
  rw [hReal, partialD]
  change fderiv ℝ (Complex.reCLM ∘ radialAngularInverse d) x (axis i) = _
  rw [fderiv_comp x Complex.reCLM.differentiableAt (hDiff x), ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, radialAngularInverse_derivWeight hd hD]
  exact radialAngularInverse_re _ _

private theorem radial_inverseReal_continuous {d : Space3 → ℂ} (hd : Integrable d) :
    Continuous (inverseReal d) := by
  have h : Continuous (𝓕⁻ d) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner.neg) hd
  rw [show inverseReal d = fun x => (radialAngularInverse d x).re from
    funext fun x => (radialAngularInverse_re d x).symm]
  change Continuous (fun x : Space3 => ((radialAngularFactor : ℂ) *
    𝓕⁻ d ((2 * Real.pi)⁻¹ • x)).re)
  have hScale : Continuous (fun x : Space3 => (2 * Real.pi)⁻¹ • x) := by fun_prop
  exact Complex.continuous_re.comp (continuous_const.mul (h.comp hScale))

private theorem radial_inverseReal_congr {d e : Space3 → ℂ} (h : d =ᵐ[volume] e) :
    inverseReal d = inverseReal e := by
  funext x
  unfold inverseReal
  congr 2
  apply integral_congr_ae
  exact h.mono fun k hk => congrArg (cis ⟪k, x⟫_ℝ * ·) hk

/-- A decaying smooth spatial field with square-integrable first derivatives
and their two spatial commutes has an integrable angular spectrum. The
gradient spectra are the original angular transforms of the L² derivatives. -/
theorem radial_homogeneous_spectrum {f : Function3} (hf : ContDiff ℝ 2 f)
    (hEnd : Tendsto f (Bornology.cobounded Space3) (𝓝 0))
    (H : ∀ i : Axis, SpatialLpJets 2 2 (partialD f i)) :
    ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      Integrable (fun k => ‖k‖ * ‖d k‖) ∧ f = inverseReal d ∧
      ∀ i : Axis, derivWeight i d =ᵐ[volume] slotFourier (partialD f i) (H i).value := by
  let D (i : Axis) := angularFourierL2 ((H i).value.toLp (partialD f i))
  let d := radialPotentialSpectrum D
  have hd := radialPotentialSpectrum_measurable D
  have hComm (i j : Axis) : ∀ᵐ k ∂volume, (k i : ℂ) * D j k = (k j : ℂ) * D i k := by
    let H₁ (i : Axis) := (H i).lower (by decide : 1 ≤ 2)
    have he := slotFourier_congr ((H₁ j).diff i).value ((H₁ i).diff j).value (partialD_comm hf j i)
    filter_upwards [angularFourierL2_partialD (H₁ j) i, angularFourierL2_partialD (H₁ i) j] with k h₁ h₂
    have h := congrFun he k
    unfold slotFourier at h
    rw [h₁, h₂, mul_assoc, mul_assoc] at h
    exact mul_left_cancel₀ Complex.I_ne_zero h
  have hGrad (i : Axis) : derivWeight i d =ᵐ[volume] D i :=
    radialPotentialSpectrum_gradient D hComm i
  have hMem (i : Axis) : MemLp (fun k => (1 + ‖k‖^2) * ‖D i k‖) 2 volume := by
    have h : MemLp (fun k => ‖D i k‖ + ‖‖k‖ ^ 2 • D i k‖) 2 volume :=
      (Lp.memLp (D i)).norm.add (angularFourierL2_norm_pow_memLp (H i)).norm
    apply h.ae_eq
    exact .of_forall fun k => by
      change ‖D i k‖ + ‖‖k‖^2 • D i k‖ = (1 + ‖k‖^2) * ‖D i k‖
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖k‖), add_mul, one_mul]
  have hMem' : MemLp (fun k => (1 + ‖k‖^2) * (‖k‖ * ‖d k‖)) 2 volume := by
    refine (memLp_finsetSum Finset.univ (fun i _ => hMem i)).mono'
      (by fun_prop) (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (radialPotentialSpectrum_size D k) (by positivity)
  obtain ⟨_, _, hSpectrum⟩ := radial_screen_coefficient_integrable
  obtain ⟨hIntegrable, hFirst, _⟩ := hSpectrum hd hMem'
  have hMoment := memLp_one_iff_integrable.mp hFirst
  refine ⟨d, hd, hIntegrable, hMoment, ?_, hGrad⟩
  obtain ⟨hDiff, hDerivative⟩ := radial_partialD_inverseReal hIntegrable hMoment
  have hPhys (i : Axis) : partialD f i = partialD (inverseReal d) i := by
    rw [hDerivative i, radial_inverseReal_congr (hGrad i)]
    have hD := slotFourier_integrable (H i)
    exact Measure.eq_of_ae_eq
      (slotFourier_inverse_ae ((H i).lower (by decide)) hD .rfl)
      ((H i).smooth 0).continuous (radial_inverseReal_continuous hD)
  let u := f - inverseReal d
  have hu : Differentiable ℝ u := hf.differentiable (by decide) |>.sub hDiff
  have hZero (x : Space3) : fderiv ℝ u x = 0 := by
    rw [show fderiv ℝ u x = fderiv ℝ f x - fderiv ℝ (inverseReal d) x from
      fderiv_sub (hf.differentiable (by decide) x) (hDiff x)]
    simp only [fderiv_partialD, hPhys, sub_self]
  have he (x : Space3) : u x = u 0 := is_const_of_fderiv_eq_zero hu hZero x 0
  have hEnd' := inverseReal_tendsto_cocompact d
  rw [← Metric.cobounded_eq_cocompact] at hEnd'
  have hTend : Tendsto u (Bornology.cobounded Space3) (𝓝 0) := by
    change Tendsto (fun x => f x - inverseReal d x) (Bornology.cobounded Space3) (𝓝 0)
    simpa only [sub_zero] using hEnd.sub hEnd'
  have hConst : Tendsto u (Bornology.cobounded Space3) (𝓝 (u 0)) :=
    tendsto_const_nhds.congr fun x => (he x).symm
  have h0 := tendsto_nhds_unique hConst hTend
  exact funext fun x => sub_eq_zero.mp ((he x).trans h0)

end QG.Scalar.Geometry
