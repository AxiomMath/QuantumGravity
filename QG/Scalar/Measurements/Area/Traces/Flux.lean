import QG.Scalar.Measurements.Area.Traces.ScalarTrace
import QG.Scalar.Measurements.Area.Traces.ScalarPhase
import QG.Scalar.Measurements.Area.Traces.Modes
import QG.Scalar.Measurements.Area.Multipoles.DipolePairing

/-! Full positive-ray flux with independent annular scalar probes. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.BH ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records QG.Scalar.Barriers

open private fourierFactor annularScalar annularScalar_cutoff phaseTime from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private momentumAngleMeasure rayDerivative rayPhase raySlope
  scalarRayWeight scalarRayKernelD scalarRayWeight_continuous integrable_momentumAngle
  from QG.Scalar.Measurements.Area.Traces.ScalarTrace
open private positive_fourier_integral dipole_fourier_constant dipole_density_constant conj_cis
  from QG.Scalar.Measurements.Area.Multipoles.DipolePairing

local instance fluxSolid : IsFiniteMeasure solid := by unfold solid; infer_instance

private def derivativeProjection (c : Constants) (I : Band) (z : Amp) (j : ModeIndex)
    (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, scalarRayKernelD c I z j r (k,n) ∂solid

private theorem derivativeProjection_continuous (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) : Continuous (fun p : Space3 × ℝ => derivativeProjection c I z j p.1 p.2) := by
  have h (p : (Space3 × ℝ) × Angle) :
      scalarRayKernelD c I z j p.1.2 (p.1.1,p.2) =
        rayDerivative p.1.1 p.2 p.1.2 * scalarRayWeight c I z j (p.1.1,p.2) := rfl
  have hD : Continuous (fun p : (Space3 × ℝ) × Angle => rayDerivative p.1.1 p.2 p.1.2) := by
    unfold rayDerivative rayPhase raySlope cis
    fun_prop
  have hW := (scalarRayWeight_continuous c I hz j).comp
    (continuous_fst.fst.prodMk continuous_snd (f := fun p : (Space3 × ℝ) × Angle => p.1.1))
  simpa only [derivativeProjection, ← h, setIntegral_univ, Function.uncurry] using
    (continuous_parametric_integral_of_continuous (μ := solid) (s := univ) (hD.mul hW) isCompact_univ)

private theorem derivativeProjection_eq (c : Constants) (I : Band) (z : Amp) (j : ModeIndex)
    {k : Space3} (hk : k ≠ 0) (r : ℝ) :
    derivativeProjection c I z j k r =
      ((4*Real.pi : ℝ) : ℂ) * (modes.atMode j (‖k‖⁻¹ • k) : ℂ) *
        raiseAll j.degree (fun t => cis (2*‖k‖*t)) r *
        (phaseTime k (2*I.center) * annularScalar c z k) := by
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let e : Angle := ⟨‖k‖⁻¹ • k, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])⟩
  have hs (n : Angle) : raySlope k n = 2*‖k‖*zonalCoordinate e.val n.val := by
    have hE : k = ‖k‖ • e.val := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    unfold raySlope zonalCoordinate
    have hi : ⟪k,n.val⟫_ℝ = ‖k‖ * ⟪e.val,n.val⟫_ℝ := by
      conv_lhs => rw [hE]
      rw [real_inner_smul_left]
    rw [hi]
    ring
  have hPoint (n : Angle) :
      scalarRayKernelD c I z j r (k,n) =
        ((modes.atMode j n.val : ℂ) *
          ((1+(Complex.I*(2*‖k‖ : ℝ))*(r : ℂ)*(zonalCoordinate e.val n.val : ℂ)) *
            Complex.exp ((Complex.I*(2*‖k‖ : ℝ))*(r : ℂ)*(zonalCoordinate e.val n.val : ℂ)))) *
          (phaseTime k (2*I.center) * annularScalar c z k) := by
    unfold scalarRayKernelD scalarRayWeight rayDerivative rayPhase cis
    rw [hs]
    push_cast
    have h : Complex.I * (2 * (‖k‖ : ℂ) * (zonalCoordinate e.val n.val : ℂ) * (r : ℂ)) =
        Complex.I * (2 * (‖k‖ : ℂ)) * (r : ℂ) * (zonalCoordinate e.val n.val : ℂ) := by ring
    rw [h]
    ring
  simp_rw [derivativeProjection, hPoint, integral_mul_const, Harmonics.atMode]
  rw [scalarPhase_projection e j.degree j.component (Complex.I*(2*‖k‖ : ℝ)) r]
  have he : (fun t : ℝ => Complex.exp ((Complex.I*(2*‖k‖ : ℝ))*(t : ℂ))) =
      (fun t : ℝ => cis (2*‖k‖*t)) := by
    funext t
    unfold cis
    push_cast
    ring
  rw [he]

private theorem scalarPlaneFlux_otherBand (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) {J : Band} {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ J.range) :
    Integrable (fun r => deriv (flatScalarModeTrace c modes I z j) r * g r) ∧
    (∫ r, deriv (flatScalarModeTrace c modes I z j) r * g r) =
      fourierFactor * (∫ k : Space3, ∫ r : ℝ, derivativeProjection c I z j k r * (g r : ℂ)).re := by
  obtain ⟨_, b, _, hb⟩ := annularScalar_cutoff c hz
  let F (k : Space3) (r : ℝ) := derivativeProjection c I z j k r * (g r : ℂ)
  have hF : Integrable (Function.uncurry F) ((volume : Measure Space3).prod volume) := by
    have hc : Continuous (Function.uncurry F) :=
      (derivativeProjection_continuous c I hz j).mul (Complex.continuous_ofReal.comp (hg.comp continuous_snd))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) b).prod (isCompact_Icc (a := J.A) (b := J.B)))
    intro p hp
    by_cases hk : b < ‖p.1‖
    · simp [F, Function.uncurry, derivativeProjection, scalarRayKernelD, scalarRayWeight, hb p.1 hk]
    · have hr : p.2 ∉ Icc J.A J.B := fun h => hp ⟨by simpa using le_of_not_gt hk, h⟩
      have h0 := image_eq_zero_of_notMem_tsupport (f := g) (fun h => hr (Ioo_subset_Icc_self (hs h)))
      simp [F, Function.uncurry, h0]
  have hInt : Integrable (fun r => ∫ k : Space3, F k r) := hF.integral_prod_right
  have ht (r : ℝ) : deriv (flatScalarModeTrace c modes I z j) r * g r =
      fourierFactor * (∫ k : Space3, F k r).re := by
    have hdInt : Integrable (scalarRayKernelD c I z j r) momentumAngleMeasure := by
      refine integrable_momentumAngle (b := b) ?_ ?_
      · unfold scalarRayKernelD
        exact (show Continuous (fun p : Space3 × Angle => rayDerivative p.1 p.2 r) by
          unfold rayDerivative rayPhase raySlope cis
          fun_prop).mul (scalarRayWeight_continuous c I hz j)
      · exact fun p hp => by simp [scalarRayKernelD, scalarRayWeight, hb p.1 hp]
    rw [(flatScalarTrace_hasDeriv c I hz j r).deriv, integral_prod _ hdInt]
    simp only [F, derivativeProjection, integral_mul_const, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  simp_rw [ht]
  refine ⟨(Complex.reCLM.integrable_comp hInt).const_mul _, ?_⟩
  have hR := integral_re (𝕜 := ℂ) hInt
  simp only [RCLike.re_eq_complex_re] at hR
  rw [integral_const_mul, hR, ← integral_integral_swap hF]

end QG.Scalar.Measurements.Area.Cone
