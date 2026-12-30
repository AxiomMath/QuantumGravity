import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The physical scalar configuration rate and the momentum current in the
amplitude norm, with the divergence kept in the Fourier symbol. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry
open QG.Scalar.Geometry.Dirichlet (fluxWeight)
open private fluxWeight_measurable fluxWeight_bound fluxWeight_times_norm
  from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private sum_fluxWeight_axis from QG.Scalar.Geometry.Dirichlet.SpatialSpeed
open private norm_fderiv_le_sum from QG.Scalar.Geometry.Dirichlet.PerturbSobolev
open private integral_fourier_phase from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularFactor angularUnit_pos from QG.Scalar.Geometry.Dirichlet.Plancherel

/-- The scalar amplitude velocity of a physical configuration rate `U`
and physical momentum rate `div J`. The factor of frequency has already
been taken out of both rates. -/
def scalarVelocitySpectrum (ħ : ℝ) (U : Function3) (J : Vector3) (k : Space3) : ℂ :=
  (Real.sqrt ‖k‖ / Real.sqrt (2 * ħ)) •
    (physicalForward U k - ∑ i, (fluxWeight i k : ℂ) * physicalForward (J i) k)

/-- The absolute physical L¹ cost of the configuration rate and current. -/
def scalarVelocityL1 (U : Function3) (J : Vector3) : ℝ :=
  (∫ x, ‖U x‖) + ∑ i, ∫ x, ‖J i x‖

def scalarVelocityFourierFactor : ℝ := ‖angularFactor⁻¹ * (angularUnit ^ 3)⁻¹‖

private theorem physicalForward_norm_le (f : Function3) (k : Space3) :
    ‖physicalForward f k‖ ≤ scalarVelocityFourierFactor * ∫ x, ‖f x‖ := by
  rw [physicalForward, norm_smul, scalarVelocityFourierFactor]
  exact mul_le_mul_of_nonneg_left
    (by
      have h : ‖𝓕 (fun x : Space3 => (f x : ℂ)) (angularUnit⁻¹ • k)‖ ≤
          ∫ x, ‖(f x : ℂ)‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      simpa only [Complex.norm_real] using h)
    (norm_nonneg _)

private theorem physicalForward_measurable {f : Function3} (hf : Integrable f) :
    Measurable (physicalForward f) := by
  have hC : MemLp (fun x : Space3 => Complex.ofRealCLM (f x)) 1 volume :=
    memLp_one_iff_integrable.mpr (Complex.ofRealCLM.integrable_comp hf)
  have hc : Continuous (𝓕 (fun x : Space3 => (f x : ℂ))) := by
    change Continuous (𝓕 (fun x => Complex.ofRealCLM (f x)))
    rw [← Real.fourierTransform_toLp hC]
    exact BoundedContinuousFunction.continuous _
  unfold physicalForward
  have hw : Continuous (fun k : Space3 => angularUnit⁻¹ • k) :=
    (continuous_const (y := angularUnit⁻¹)).smul continuous_id'
  exact ((continuous_const (y := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹)).smul
    (hc.comp hw)).measurable

private theorem scalarVelocitySpectrum_pointwise (ħ : ℝ) (U : Function3) (J : Vector3)
    (k : Space3) :
    ‖scalarVelocitySpectrum ħ U J k‖ ≤
      (scalarVelocityFourierFactor / Real.sqrt (2 * ħ) * scalarVelocityL1 U J) * Real.sqrt ‖k‖ := by
  have hSum : ‖∑ i : Axis, (fluxWeight i k : ℂ) * physicalForward (J i) k‖ ≤
      ∑ i, scalarVelocityFourierFactor * ∫ x, ‖J i x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (physicalForward_norm_le _ _)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using fluxWeight_bound i k
  rw [scalarVelocitySpectrum, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.sqrt ‖k‖ / Real.sqrt (2 * ħ) *
          (scalarVelocityFourierFactor * (∫ x, ‖U x‖) + ∑ i, scalarVelocityFourierFactor * ∫ x, ‖J i x‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (physicalForward_norm_le _ _) hSum)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, scalarVelocityL1]; ring

private theorem low_sqrt_envelope_lpNorm {f : Space3 → ℂ} (hf : Measurable f)
    {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hF : ∀ k, ‖f k‖ ≤ C * Real.sqrt ‖k‖) :
    MemLp ((closedBall (0 : Space3) ρ).indicator f) 2 volume ∧
      lpNorm ((closedBall (0 : Space3) ρ).indicator f) 2 volume ≤
        Real.sqrt (4 * Real.pi / 3) * C * ρ ^ 2 := by
  let E := closedBall (0 : Space3) ρ
  let B : ℝ := C * Real.sqrt ρ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : MemLp (E.indicator (fun _ => B)) 2 volume :=
    memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _ (.inr measure_closedBall_lt_top.ne)
  have hMajor (k : Space3) : ‖E.indicator f k‖ ≤ E.indicator (fun _ => B) k := by
    by_cases hk : k ∈ E
    · have hk' : ‖k‖ ≤ ρ := by simpa only [E, mem_closedBall, dist_zero_right] using hk
      rw [indicator_of_mem hk, indicator_of_mem hk]
      exact (hF k).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk') hC)
    · simp only [indicator_of_notMem hk, norm_zero, le_refl]
  refine ⟨hM.mono' (hf.indicator measurableSet_closedBall).aestronglyMeasurable (.of_forall hMajor),
    (lpNorm_mono_real hM hMajor).trans_eq ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
    (by norm_num) (by norm_num), ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hB,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal (by positivity)]
  rw [show ρ ^ 3 * (Real.pi * 4 / 3) = 4 * Real.pi * ρ ^ 3 / 3 by ring]
  dsimp [B]
  rw [show 4 * Real.pi * ρ ^ 3 / 3 = (4 * Real.pi / 3) * (ρ ^ 2 * ρ) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi / 3), Real.sqrt_mul (sq_nonneg ρ),
    Real.sqrt_sq hρ]
  calc
    _ = Real.sqrt (4 * Real.pi / 3) * C * ρ * (Real.sqrt ρ)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hρ]; ring

/-- The Fourier Lebesgue L² bound at a low cutoff `ρ` for the physical scalar
Hamiltonian rates. It uses the L¹ price of the current itself. -/
theorem scalarVelocitySpectrum_low {ħ : ℝ} (hħ : 0 < ħ)
    {U : Function3} {J : Vector3} (hU : Integrable U) (hJ : ∀ i, Integrable (J i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MemLp ((closedBall (0 : Space3) ρ).indicator (scalarVelocitySpectrum ħ U J)) 2 volume ∧
      lpNorm ((closedBall (0 : Space3) ρ).indicator (scalarVelocitySpectrum ħ U J)) 2 volume ≤
        (Real.sqrt (4 * Real.pi / 3) * scalarVelocityFourierFactor / Real.sqrt (2 * ħ)) *
          scalarVelocityL1 U J * ρ ^ 2 := by
  have hF : Measurable (scalarVelocitySpectrum ħ U J) := by
    unfold scalarVelocitySpectrum
    exact ((Real.continuous_sqrt.comp continuous_norm).measurable.div_const _).smul
      ((physicalForward_measurable hU).sub (Finset.measurable_sum _ fun i _ =>
        (Complex.continuous_ofReal.measurable.comp (fluxWeight_measurable i)).mul
          (physicalForward_measurable (hJ i))))
  have hC : 0 ≤ scalarVelocityL1 U J := by
    unfold scalarVelocityL1
    exact add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨h, H⟩ := low_sqrt_envelope_lpNorm hF hρ
    (mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_pos.mpr (mul_pos two_pos hħ)).le) hC)
    (scalarVelocitySpectrum_pointwise ħ U J)
  exact ⟨h, H.trans_eq (by dsimp only [scalarVelocityFourierFactor]; ring)⟩

private theorem physicalForward_partialD {f : Function3} (hf : ContDiff ℝ 1 f)
    (h₀ : Integrable f) (h₁ : ∀ i : Axis, Integrable (partialD f i)) (i : Axis) (k : Space3) :
    physicalForward (partialD f i) k = (k i : ℂ) * Complex.I * physicalForward f k := by
  let g (x : Space3) : ℂ := f x
  have hG : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hf
  have hDiff := hG.differentiable one_ne_zero
  have hGrad : Integrable (fderiv ℝ g) := by
    have hsum : Integrable (fun x => ∑ j : Axis, ‖partialD f j x‖) :=
      integrable_finsetSum _ fun j _ => (h₁ j).norm
    refine hsum.mono' (hG.continuous_fderiv one_ne_zero).aestronglyMeasurable (.of_forall fun x => ?_)
    have hLe : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ f x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      change ‖fderiv ℝ (Complex.ofRealCLM ∘ f) x v‖ ≤ _
      rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable one_ne_zero x),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.norm_real]
      exact (fderiv ℝ f x).le_opNorm v
    exact hLe.trans (norm_fderiv_le_sum f x)
  have hPoint (x : Space3) : ((partialD f i x : ℝ) : ℂ) = fderiv ℝ g x (axis i) := by
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ f) x (axis i)
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rfl
  let ξ := angularUnit⁻¹ • k
  have hEval : 𝓕 (fun x => fderiv ℝ g x (axis i)) ξ = (𝓕 (fderiv ℝ g) ξ) (axis i) := by
    rw [Real.fourier_eq', Real.fourier_eq', ContinuousLinearMap.integral_apply
      (integral_fourier_phase hGrad ξ) (axis i)]
    rfl
  rw [physicalForward, physicalForward]
  simp_rw [hPoint]
  change _ • 𝓕 (fun x => fderiv ℝ g x (axis i)) ξ = _
  rw [hEval, Real.fourier_fderiv (f := g) (Complex.ofRealCLM.integrable_comp h₀) hDiff hGrad,
    VectorFourier.fourierSMulRight_apply]
  have hAxis : innerSL ℝ ξ (axis i) = angularUnit⁻¹ * k i := by
    change ⟪angularUnit⁻¹ • k, axis i⟫_ℝ = _
    rw [real_inner_smul_left]
    simp [axis, EuclideanSpace.inner_single_right]
  simp only [neg_apply, neg_smul, smul_neg, neg_neg, Complex.real_smul, hAxis,
    Complex.ofReal_mul]
  have hScale : (2 * Real.pi) * angularUnit⁻¹ = 1 := mul_inv_cancel₀ angularUnit_pos.ne'
  apply_fun (fun x : ℝ => (x : ℂ)) at hScale
  push_cast at hScale
  push_cast
  linear_combination (angularFactor : ℂ)⁻¹ * ((angularUnit : ℂ) ^ 3)⁻¹ *
    (k i : ℂ) * Complex.I * (𝓕 g ξ) * hScale

private theorem physicalForward_divergence {J : Vector3} (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (h₀ : ∀ i, Integrable (J i)) (h₁ : ∀ i l, Integrable (partialD (J i) l))
    (k : Space3) :
    physicalForward (divergence J) k = ∑ i, (k i : ℂ) * Complex.I * physicalForward (J i) k := by
  let ξ := angularUnit⁻¹ • k
  let phase (x : Space3) : ℂ := Complex.exp ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I)
  have hp : Continuous phase := by dsimp [phase]; fun_prop
  have hI (i : Axis) : Integrable (fun x => phase x • (partialD (J i) i x : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp (h₁ i i)).bdd_smul 1 hp.aestronglyMeasurable
      (.of_forall fun x => by unfold phase; rw [Complex.norm_exp_ofReal_mul_I])
  have hAdd : physicalForward (divergence J) k =
      ∑ i, physicalForward (partialD (J i) i) k := by
    simp only [physicalForward, Real.fourier_eq']
    rw [← Finset.smul_sum]
    congr 1
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [phase, ξ, divergence, Complex.ofReal_sum, Finset.smul_sum]
  rw [hAdd]
  exact Finset.sum_congr rfl fun i _ => physicalForward_partialD (hJ i) (h₀ i) (h₁ i) i k

/-- Applying the negative half-power to the energy formula of the physical
rate `(U, div J)` gives the positive half-power in
`scalarVelocitySpectrum`. The identity is pointwise off zero. -/
theorem scalarVelocitySpectrum_eq_rate_slots {ħ : ℝ} (hħ : 0 < ħ)
    {U : Function3} {J : Vector3} (hU : ContDiff ℝ 1 U) (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (h₀U : Integrable U) (h₀J : ∀ i, Integrable (J i))
    (h₁U : ∀ i, Integrable (partialD U i)) (h₁J : ∀ i l, Integrable (partialD (J i) l))
    {k : Space3} (hk : k ≠ 0) :
    scalarVelocitySpectrum ħ U J k =
      (Real.sqrt (ħ * ‖k‖))⁻¹ • ((Complex.I / (Real.sqrt 2 : ℂ)) *
        (physicalForward (divergence J) k -
          ∑ i : Axis, (fluxWeight i k : ℂ) * physicalForward (partialD U i) k)) := by
  have hk' : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hSumU : (∑ i : Axis, (fluxWeight i k : ℂ) * physicalForward (partialD U i) k) =
      (‖k‖ : ℂ) * Complex.I * physicalForward U k := by
    simp_rw [physicalForward_partialD hU h₀U h₁U]
    rw [← show (∑ i : Axis, (fluxWeight i k : ℂ) * (k i : ℂ)) = (‖k‖ : ℂ) by
      exact_mod_cast sum_fluxWeight_axis k, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSumJ : physicalForward (divergence J) k =
      (‖k‖ : ℂ) * Complex.I * ∑ i : Axis, (fluxWeight i k : ℂ) * physicalForward (J i) k := by
    rw [physicalForward_divergence hJ h₀J h₁J, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (fluxWeight i k : ℂ) * (‖k‖ : ℂ) = (k i : ℂ) := by
      exact_mod_cast fluxWeight_times_norm i k
    rw [← hi]
    ring
  have hRoot : Real.sqrt (2 * ħ) = Real.sqrt 2 * Real.sqrt ħ := Real.sqrt_mul (by norm_num) ħ
  have hCoef : Real.sqrt ‖k‖ / Real.sqrt (2 * ħ) =
      (Real.sqrt (ħ * ‖k‖))⁻¹ * (‖k‖ / Real.sqrt 2) := by
    rw [hRoot, Real.sqrt_mul hħ.le]
    have hK : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hk'
    field_simp [hK.ne', (Real.sqrt_pos.mpr hħ).ne']
    rw [Real.sq_sqrt hk'.le]
  rw [scalarVelocitySpectrum, hCoef, hSumU, hSumJ]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The low part pairs uniformly against every physical Fourier L² direction,
including smooth annular directions whose inner support tends to zero. -/
theorem scalarVelocitySpectrum_low_pair {ħ : ℝ} (hħ : 0 < ħ)
    {U : Function3} {J : Vector3} (hU : Integrable U) (hJ : ∀ i, Integrable (J i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ f : Lp ℂ 2 (volume : Measure Space3),
      ⇑f =ᵐ[volume] (closedBall (0 : Space3) ρ).indicator (scalarVelocitySpectrum ħ U J) ∧
      ∀ v : Lp ℂ 2 (volume : Measure Space3),
        ‖⟪f, v⟫_ℂ‖ ≤
          ((Real.sqrt (4 * Real.pi / 3) * scalarVelocityFourierFactor / Real.sqrt (2 * ħ)) *
            scalarVelocityL1 U J * ρ ^ 2) * ‖v‖ := by
  obtain ⟨hf, h⟩ := scalarVelocitySpectrum_low hħ hU hJ hρ
  refine ⟨hf.toLp _, hf.coeFn_toLp, fun v => ?_⟩
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_toLp, toReal_eLpNorm]
  exact h

end QG.Scalar.Geometry
