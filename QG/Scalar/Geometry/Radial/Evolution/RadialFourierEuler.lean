import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeFourierRepresentative
import QG.Scalar.Geometry.Dirichlet.PerturbSobolev
import QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! A radial frequency derivative without a first spatial moment of the
undifferentiated slice profile. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Geometry (partialD_continuous)
open QG.ScalarModel.BH (decay active r units)
open private decay_moment_integrable from QG.Scalar.Geometry.Radial.Mesh.RadialProbeFourierRepresentative
open private norm_fderiv_le_sum from QG.Scalar.Geometry.Dirichlet.PerturbSobolev
open private velocity_contDiff_orders position_contDiff_orders from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing
open private continuation_decay_integrable physicalForward momentum_spectrum_eq_physicalForward
  gradient_spectrum_eq_physicalForward energy_eq_spectra from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

private theorem integral_fourier_phase {f : Space3 → Space3 →L[ℝ] ℂ}
    (hf : Integrable f) (k : Space3) :
    Integrable (fun x : Space3 => Complex.exp ((-2 * Real.pi * ⟪x, k⟫_ℝ : ℝ) * Complex.I) • f x) := by
  have hc : Continuous (fun x : Space3 => Complex.exp ((-2 * Real.pi * ⟪x, k⟫_ℝ : ℝ) * Complex.I)) := by
    fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem norm_fourier_apply_le {f : Space3 → Space3 →L[ℝ] ℂ}
    (hf : Integrable f) (k v : Space3) :
    ‖(𝓕 f k) v‖ ≤ ∫ x, ‖f x v‖ := by
  rw [Real.fourier_eq' f k, ContinuousLinearMap.integral_apply
    (integral_fourier_phase hf k) v]
  simp only [smul_apply]
  simpa only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] using
    norm_integral_le_integral_norm (fun x : Space3 =>
      Complex.exp ((-2 * Real.pi * ⟪x, k⟫_ℝ : ℝ) * Complex.I) • (f x) v)

/-- On every positive radial ray the Fourier derivative multiplied by the
frequency is controlled by the integrals of the profile and the first
spatial moment of its gradient. No first moment of the profile is needed. -/
theorem radial_fourier_euler_bound {f : Space3 → ℂ}
    (hf : Integrable f) (hDiff : Differentiable ℝ f)
    (hGrad : Integrable (fderiv ℝ f))
    (hWeight : Integrable (fun x => ‖x‖ * ‖fderiv ℝ f x‖))
    (v : Space3) (hv : ‖v‖ = 1) (r : ℝ) (hr : 0 < r) :
    ∃ d, HasDerivAt (fun u : ℝ => 𝓕 f (u • v)) d r ∧
      ‖r • d‖ ≤ (∫ x, ‖f x‖) + ∫ x, ‖x‖ * ‖fderiv ℝ f x‖ := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let Q (x : Space3) := (fderiv ℝ f x) v
  let F (u : ℝ) := 𝓕 f (u • v)
  let G (u : ℝ) := 𝓕 Q (u • v)
  have hQ : Integrable Q := (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hGrad
  have hWeightsQ : Integrable (fun x => ‖x‖ * ‖Q x‖) := by
    refine hWeight.mono' ((continuous_norm.aestronglyMeasurable).mul hQ.aestronglyMeasurable.norm) ?_
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [Q, hv, mul_one] using (fderiv ℝ f x).le_opNorm v
  have hQval (k : Space3) : 𝓕 Q k = (𝓕 (fderiv ℝ f) k) v := by
    rw [Real.fourier_eq' Q k, Real.fourier_eq' (fderiv ℝ f) k,
      ContinuousLinearMap.integral_apply
        (integral_fourier_phase hGrad k) v]
    rfl
  have hG (u : ℝ) : G u = ((u : ℂ) * c) * F u := by
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    change 𝓕 Q (u • v) = _
    rw [hQval, Real.fourier_fderiv hf hDiff hGrad, VectorFourier.fourierSMulRight_apply]
    have huv : innerSL ℝ (u • v) v = u := by
      change ⟪u • v, v⟫_ℝ = u
      rw [real_inner_smul_left, hvv, mul_one]
    simp only [F, c, neg_apply, huv, neg_smul, smul_neg, neg_neg, Complex.real_smul]
    ring
  let H := VectorFourier.fourierSMulRight (innerSL ℝ) Q
  have hdG : HasDerivAt G ((𝓕 H (r • v)) v) r := by
    exact (Real.hasFDerivAt_fourier hQ hWeightsQ (r • v)).comp_hasDerivAt r
      (by simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const v)
  have hH : Integrable H := by
    refine (hWeightsQ.const_mul (2 * Real.pi * ‖innerSL ℝ (E := Space3)‖)).mono'
      hQ.aestronglyMeasurable.fourierSMulRight (.of_forall fun x => ?_)
    simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) Q x
  have hD : ‖(𝓕 H (r • v)) v‖ ≤ ‖c‖ * ∫ x, ‖x‖ * ‖fderiv ℝ f x‖ := by
    refine (norm_fourier_apply_le hH _ _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hH).norm
      (hWeight.const_mul ‖c‖) (fun x => ?_)
    have hx : ‖Q x‖ ≤ ‖fderiv ℝ f x‖ := by
      simpa only [Q, hv, mul_one] using (fderiv ℝ f x).le_opNorm v
    have hi : ‖⟪x, v⟫_ℝ‖ ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs, hv, mul_one] using abs_real_inner_le_norm x v
    dsimp only [H]
    rw [VectorFourier.fourierSMulRight_apply, norm_smul, norm_neg, norm_smul, innerSL_apply_apply]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hi hx (norm_nonneg _) (norm_nonneg _)).trans_eq rfl)
      (norm_nonneg _)
  have hC : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hDr : (r : ℂ) * c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hC
  have hLine : HasDerivAt (fun u : ℝ => (u : ℂ) * c) c r := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id r).ofReal_comp).mul_const c
  have hEq : (fun u => G u / ((u : ℂ) * c)) =ᶠ[𝓝 r] F := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    rw [hG, mul_div_cancel_left₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') hC)]
  have hF := (hdG.div hLine hDr).congr_of_eventuallyEq hEq.symm
  refine ⟨_, hF, ?_⟩
  have hFac : (r : ℂ) • (((𝓕 H (r • v)) v * ((r : ℂ) * c) - G r * c) / ((r : ℂ) * c) ^ 2) =
      (𝓕 H (r • v)) v / c - F r := by
    rw [hG, smul_eq_mul]
    field_simp [hC, hDr, Complex.ofReal_ne_zero.mpr hr.ne']
  rw [← Complex.coe_smul (E := ℂ), hFac]
  have h₁ : ‖(𝓕 H (r • v)) v / c‖ ≤ ∫ x, ‖x‖ * ‖fderiv ℝ f x‖ := by
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hC)).mpr (by simpa only [mul_comm] using hD)
  have h₂ : ‖F r‖ ≤ ∫ x, ‖f x‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  exact (norm_sub_le _ _).trans (by simpa only [add_comm] using add_le_add h₁ h₂)

private theorem integrable_complex_gradient_weight {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    (h₀ : ∀ i : Axis, Integrable (partialD f i))
    (h₁ : ∀ i : Axis, Integrable (fun x => ‖x‖ * ‖partialD f i x‖)) :
    Integrable (fderiv ℝ (fun x => (f x : ℂ))) ∧
      Integrable (fun x => ‖x‖ * ‖fderiv ℝ (fun x => (f x : ℂ)) x‖) := by
  let H := fderiv ℝ (fun x => (f x : ℂ))
  have hcont : Continuous H := (Complex.ofRealCLM.contDiff.comp hf).continuous_fderiv one_ne_zero
  have hbound (x : Space3) : ‖H x‖ ≤ ∑ i, ‖partialD f i x‖ := by
    have hLe : ‖H x‖ ≤ ‖fderiv ℝ f x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      change ‖fderiv ℝ (Complex.ofRealCLM ∘ f) x v‖ ≤ _
      rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable one_ne_zero x),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.norm_real]
      exact (fderiv ℝ f x).le_opNorm v
    exact hLe.trans (norm_fderiv_le_sum f x)
  have hsum₀ : Integrable (fun x => ∑ i, ‖partialD f i x‖) :=
    integrable_finsetSum _ fun i _ => (h₀ i).norm
  have hsum₁ : Integrable (fun x => ∑ i, ‖x‖ * ‖partialD f i x‖) :=
    integrable_finsetSum _ fun i _ => h₁ i
  refine ⟨hsum₀.mono' hcont.aestronglyMeasurable (.of_forall hbound),
    hsum₁.mono' (continuous_norm.mul hcont.norm).aestronglyMeasurable (.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)

private def sliceProfile (y : Amp) : Option Axis → Space3 → ℝ
  | none => velocity y sc
  | some i => partialD (position y sc) i

/-- The fixed-date physical velocity and all three configuration gradients
supply both the zeroth Fourier bound and the radial Euler derivative bound.
The constants depend on the selected continuation and date. -/
theorem continuation_slice_fourier_euler_bound {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Continuation g J) (t : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Option Axis) (v : Space3), ‖v‖ = 1 →
      ∀ r > (0 : ℝ),
        let f (x : Space3) : ℂ := sliceProfile (A.y t) k x
        ‖𝓕 f (r • v)‖ ≤ C ∧
          ∃ d, HasDerivAt (fun u : ℝ => 𝓕 f (u • v)) d r ∧ ‖r • d‖ ≤ C := by
  let y := A.y t
  let f := sliceProfile y
  have hy : SmoothEnergy y := (A.lift t).2.1
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨_, _, B₂, h₂⟩ := A.stationary {t} isCompact_singleton 2
  have h₀' : decay y 0 (B₀ 0) := (h₀ t (by simp)).1
  have h₁' : decay y 1 (B₁ 0) := (h₁ t (by simp)).1
  have h₂' : decay y 2 (B₂ 0) := (h₂ t (by simp)).1
  obtain ⟨hV, hP⟩ := continuation_decay_integrable hy h₀' h₁'
  have hF (k : Option Axis) : ContDiff ℝ 1 (f k) := by
    cases k with
    | none => exact velocity_contDiff_orders hy sc 1
    | some i =>
      change ContDiff ℝ 1 (fun x : Space3 => fderiv ℝ (position y sc) x (axis i))
      exact ((position_contDiff_orders hy sc 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hI (k : Option Axis) : Integrable (f k) := by
    cases k with
    | none => exact hV
    | some i => exact hP i
  have hD (k : Option Axis) (j : Axis) (m : ℕ) (hm : m ≤ 1) :
      Integrable (fun x => ‖x‖ ^ m * ‖partialD (f k) j x‖) := by
    have hm' : m + 4 ≤ 5 := by omega
    cases k with
    | none =>
      refine decay_moment_integrable (B := B₁ 0)
        ((partialD_continuous (hF none) j).aestronglyMeasurable) hm' (fun x => ?_)
      have h := h₁' x [j] (by simp)
      exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans h
    | some i =>
      refine decay_moment_integrable (B := B₂ 0)
        ((partialD_continuous (hF (some i)) j).aestronglyMeasurable) hm' (fun x => ?_)
      have h := h₂' x [j,i] (by simp)
      exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans h
  let g (k : Option Axis) (x : Space3) : ℂ := f k x
  have hG (k : Option Axis) : Integrable (g k) := Complex.ofRealCLM.integrable_comp (hI k)
  have hG' (k : Option Axis) : Differentiable ℝ (g k) :=
    (Complex.ofRealCLM.contDiff.comp (hF k)).differentiable one_ne_zero
  have hGrad (k : Option Axis) := integrable_complex_gradient_weight (hF k)
    (fun j => (integrable_norm_iff (partialD_continuous (hF k) j).aestronglyMeasurable).mp
      (by simpa only [pow_zero, one_mul] using hD k j 0 (by decide)))
    (fun j => by simpa only [pow_one] using hD k j 1 le_rfl)
  let B (k : Option Axis) :=
    (∫ x, ‖g k x‖) + ∫ x, ‖x‖ * ‖fderiv ℝ (g k) x‖
  have hB (k : Option Axis) : 0 ≤ B k :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨∑ k, B k, Finset.sum_nonneg fun k _ => hB k, fun k v hv r hr => ?_⟩
  have hC := Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ k)
  have hb : ‖𝓕 (g k) (r • v)‖ ≤ ∫ x, ‖g k x‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  obtain ⟨d, hd, hder⟩ := radial_fourier_euler_bound (hG k) (hG' k)
    (hGrad k).1 (hGrad k).2 v hv r hr
  exact ⟨(hb.trans (le_add_of_nonneg_right
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans hC,
    d, hd, hder.trans hC⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev flux := QG.Scalar.Geometry.Dirichlet.fluxWeight

private def physicalEnergy (y : Amp) (k : Space3) : ℂ :=
  (Complex.I / (Real.sqrt 2 : ℂ)) *
    (physicalForward (sliceProfile y none) k -
      ∑ i : Axis, (flux i k : ℂ) * physicalForward (sliceProfile y (some i)) k)

private theorem flux_on_ray (i : Axis) (v : Space3) {u : ℝ} (hu : 0 < u) :
    flux i (u • v) = flux i v := by
  unfold flux QG.Scalar.Geometry.Dirichlet.fluxWeight
  rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hu.le, smul_eq_mul]
  exact mul_div_mul_left _ _ hu.ne'

private theorem flux_norm_le (i : Axis) {v : Space3} (hv : ‖v‖ = 1) :
    ‖(flux i v : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, flux, QG.Scalar.Geometry.Dirichlet.fluxWeight, hv, div_one]
  exact (PiLp.norm_apply_le v i).trans_eq hv

private theorem physicalEnergy_eq (A : Continuation g J) (t : ℝ)
    : physicalEnergy (A.y t) =ᵐ[volume] (fun k => A.y t k sc) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  have hy := (A.lift t).2.1
  obtain ⟨hv, hp⟩ := continuation_decay_integrable hy (B₀ := B₀ 0) (B₁ := B₁ 0)
    (h₀ t (by simp)).1 (h₁ t (by simp)).1
  have hV := momentum_spectrum_eq_physicalForward hy hv
  have hP (i : Axis) := gradient_spectrum_eq_physicalForward hy i (hp i)
  filter_upwards [hV, ae_all_iff.mpr hP, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hk hi hn
  rw [energy_eq_spectra (A.y t) k (norm_pos_iff.mpr hn), hk]
  simp only [physicalEnergy, sliceProfile, hi, spatialDerivative, List.foldr_cons, List.foldr_nil]

private theorem physicalEnergy_continuousOn (A : Continuation g J) (t : ℝ) :
    ContinuousOn (physicalEnergy (A.y t)) ({0}ᶜ : Set Space3) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨hv, hp⟩ := continuation_decay_integrable (A.lift t).2.1 (B₀ := B₀ 0) (B₁ := B₁ 0)
    (h₀ t (by simp)).1 (h₁ t (by simp)).1
  have hI (k : Option Axis) : Integrable (sliceProfile (A.y t) k) := by
    cases k with
    | none => exact hv
    | some i => exact hp i
  have hf (k : Option Axis) : Continuous (physicalForward (sliceProfile (A.y t) k)) := by
    have hc : Continuous (𝓕 (fun x : Space3 => (sliceProfile (A.y t) k x : ℂ))) := by
      change Continuous (𝓕 (fun x => Complex.ofRealCLM (sliceProfile (A.y t) k x)))
      rw [← Real.fourierTransform_toLp
        (memLp_one_iff_integrable.mpr (Complex.ofRealCLM.integrable_comp (hI k)))]
      exact BoundedContinuousFunction.continuous _
    unfold physicalForward
    exact (hc.comp (continuous_id.const_smul angularUnit⁻¹)).const_smul (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹)
  have hw (i : Axis) : ContinuousOn (fun k : Space3 => (flux i k : ℂ)) ({0}ᶜ : Set Space3) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((PiLp.continuous_apply _ _ i).continuousOn.div continuous_norm.continuousOn
        (fun k hk => norm_ne_zero_iff.mpr hk))
  exact continuousOn_const.mul ((hf none).continuousOn.sub
    (continuousOn_finsetSum _ fun i _ => (hw i).mul (hf (some i)).continuousOn))

private theorem physicalEnergy_euler (A : Continuation g J) (t : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (v : Space3), ‖v‖ = 1 → ∀ u > (0 : ℝ),
      ‖physicalEnergy (A.y t) (u • v)‖ ≤ C ∧
      ∃ d, HasDerivAt (fun q : ℝ => physicalEnergy (A.y t) (q • v)) d u ∧
        ‖u • d‖ ≤ C := by
  obtain ⟨B, hB, hF⟩ := continuation_slice_fourier_euler_bound A t
  let c := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let K := ‖c‖ * B
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hB
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (K + ∑ _ : Axis, K), by positivity,
    fun v hv u hu => ?_⟩
  have hL : 0 < angularUnit⁻¹ := inv_pos.mpr angularUnit_pos
  have hFu (k : Option Axis) :
      ‖physicalForward (sliceProfile (A.y t) k) (u • v)‖ ≤ K ∧
      ∃ d, HasDerivAt (fun q : ℝ => physicalForward (sliceProfile (A.y t) k) (q • v)) d u ∧
        ‖u • d‖ ≤ K := by
    have h := hF k v hv (angularUnit⁻¹ * u) (mul_pos hL hu)
    dsimp only at h
    obtain ⟨hb, d, hd, hdb⟩ := h
    refine ⟨?_, c • (angularUnit⁻¹ • d), ?_, ?_⟩
    · rw [physicalForward, norm_smul, smul_smul]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    · have hLine : HasDerivAt (fun q : ℝ => angularUnit⁻¹ * q) angularUnit⁻¹ u := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul angularUnit⁻¹
      have h := hd.scomp u hLine
      simpa only [physicalForward, smul_smul, Function.comp_def, Pi.smul_def, c] using h.const_smul c
    · rw [smul_comm u c (angularUnit⁻¹ • d), smul_smul u angularUnit⁻¹, mul_comm u, norm_smul]
      exact mul_le_mul_of_nonneg_left hdb (norm_nonneg _)
  have hMu := (hFu none).1
  obtain ⟨d₀, hd₀, hd₀b⟩ := (hFu none).2
  choose d hd hdb using fun i : Axis => (hFu (some i)).2
  let H (q : ℝ) := physicalForward (sliceProfile (A.y t) none) (q • v) -
    ∑ i : Axis, (flux i v : ℂ) * physicalForward (sliceProfile (A.y t) (some i)) (q • v)
  have hH := hd₀.sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).const_mul (flux i v : ℂ)))
  have hEq : (fun q : ℝ => (Complex.I / (Real.sqrt 2 : ℂ)) * H q) =ᶠ[𝓝 u]
      (fun q => physicalEnergy (A.y t) (q • v)) := by
    filter_upwards [Ioi_mem_nhds hu] with q hq
    simp only [physicalEnergy, H, flux_on_ray _ v hq]
  refine ⟨?_, _, (hH.const_mul _).congr_of_eventuallyEq hEq.symm, ?_⟩
  · have hvu := hEq.eq_of_nhds
    rw [← hvu, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hMu ?_)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (flux_norm_le i hv)).trans (hFu (some i)).1
  · rw [← mul_smul_comm, norm_mul, smul_sub, Finset.smul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hd₀b ?_)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_smul_comm, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (flux_norm_le i hv)).trans (hdb i)

private theorem native_normalization (R : ℝ) (j : ℕ) (y : Amp) (k : Space3)
    (hL : 0 < R / r j) (hk : 0 < ‖k‖) :
    native R j y k sc =
      ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • y ((R / r j) • k) sc := by
  let L := R / r j
  change L • ((L ^ (3 / 2 : ℝ) : ℝ) •
    (Real.sqrt (units.hbar * ‖L • k‖))⁻¹ • y (L • k) sc) = _
  rw [norm_smul, Real.norm_of_nonneg hL.le, smul_smul, smul_smul]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul units.quantum.le, Real.sqrt_mul hL.le]
  field_simp [(Real.sqrt_pos.mpr hL).ne', (Real.sqrt_pos.mpr hk).ne',
    (Real.sqrt_pos.mpr units.quantum).ne']
  ring

/-- At one selected date the native scalar reference is, Lebesgue almost
everywhere, a fixed smooth radial profile evaluated at the active dilation.
The radial profile left after extracting the inverse square-root frequency
has a uniform bound and a uniform first Euler bound on positive radii. -/
theorem continuation_native_radial_euler (A : Continuation g J) (t : ℝ) :
    ∃ (F : ℝ → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ u > 0, ContDiffAt ℝ 1 F u ∧ ‖F u‖ ≤ C ∧ ‖u • deriv F u‖ ≤ C) ∧
      ∀ R j, active R j →
        ∀ᵐ k ∂(volume : Measure Space3),
          native R j (A.y t) k sc =
            ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
              F ((R / r j) * ‖k‖) := by
  let E := physicalEnergy (A.y t)
  let v := axis (0 : Axis)
  let F (u : ℝ) := E (u • v)
  have hv : ‖v‖ = 1 := by simp [v, axis, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨w, _, _, hrad, hws, hwae⟩ := continuation_scalar_fourier_representative A t
  let W (k : Space3) := Real.sqrt (units.hbar * ‖k‖) • w k sc
  have hAE : E =ᵐ[volume] W := by
    filter_upwards [physicalEnergy_eq A t, hwae, Measure.ae_ne volume (0 : Space3)] with k hk hw hn
    have hs : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hn))).ne'
    change physicalEnergy (A.y t) k = Real.sqrt (units.hbar * ‖k‖) • w k sc
    rw [hk]
    rw [hw]
    change _ = Real.sqrt (units.hbar * ‖k‖) •
      (Real.sqrt (units.hbar * ‖k‖))⁻¹ • A.y t k sc
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hW (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ 1 W k := by
    have hn : ContDiffAt ℝ 1 (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hp := (contDiffAt_const (c := units.hbar)).mul hn
    exact (hp.sqrt (mul_pos units.quantum (norm_pos_iff.mpr hk)).ne').smul (hws k hk 1)
  have hEq : EqOn E W ({0}ᶜ : Set Space3) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hAE) isClosed_singleton.isOpen_compl
      (physicalEnergy_continuousOn A t)
      (fun k hk => (hW k hk).continuousAt.continuousWithinAt)
  have hRad (k : Space3) (hk : k ≠ 0) : E k = F ‖k‖ := by
    have hvk : ‖‖k‖ • v‖ = ‖k‖ := by simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg k), hv, mul_one]
    have hvk' : ‖k‖ • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hvk]
      exact norm_ne_zero_iff.mpr hk
    change E k = E (‖k‖ • v)
    rw [hEq (show k ∈ ({0}ᶜ : Set Space3) from hk),
      hEq (show ‖k‖ • v ∈ ({0}ᶜ : Set Space3) from hvk')]
    simp only [W, hvk, hrad _ _ hvk.symm]
  obtain ⟨C, hC, hEuler⟩ := physicalEnergy_euler A t
  refine ⟨F, C, hC, ?_, fun R j hR => ?_⟩
  · intro u hu
    obtain ⟨hb, d, hd, hdb⟩ := hEuler v hv u hu
    have hNonzero (s : ℝ) (hs : 0 < s) : s • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.le]
      exact hs.ne'
    have he : (fun q : ℝ => W (q • v)) =ᶠ[𝓝 u] F := by
      filter_upwards [Ioi_mem_nhds hu] with q hq using
        (hEq (show q • v ∈ ({0}ᶜ : Set Space3) from hNonzero q hq)).symm
    refine ⟨?_, hb, hd.deriv.symm ▸ hdb⟩
    have hRay : ContDiffAt ℝ 1 (fun q : ℝ => q • v) u := by fun_prop
    have hWV : ContDiffAt ℝ 1 (fun q : ℝ => W (q • v)) u := by
      have hComp := (hW (u • v) (hNonzero u hu)).comp u hRay
      simpa only [Function.comp_def] using hComp
    exact hWV.congr_of_eventuallyEq he.symm
  · let L := R / r j
    have hL : 0 < L := lt_of_lt_of_le (by norm_num) (active_ratio R j hR).1
    have hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
    filter_upwards [hQ.ae (physicalEnergy_eq A t), Measure.ae_ne volume (0 : Space3)] with k he hk
    have hn := norm_pos_iff.mpr hk
    have hLk : L • k ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_pos hL hn).ne'
    rw [native_normalization R j _ k hL hn, ← he]
    change (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • E (L • k) = _
    rw [hRad _ hLk, norm_smul, Real.norm_of_nonneg hL.le]

end QG.Scalar.Geometry
