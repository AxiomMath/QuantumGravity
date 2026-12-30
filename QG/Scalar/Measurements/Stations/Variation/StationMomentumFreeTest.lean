import QG.Scalar.Fields.Peierls.WaitBoundaryFourier
import QG.Scalar.Fields.Reconstruction.WaveWeakDerivative

/-! The angular-frequency first-order norm of real compact C¹ tests. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry (FourierLp)
open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularUnit angularUnit_pos
  angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private waveL2_fourier_derivative from QG.Scalar.Fields.Reconstruction.WaveWeakDerivative

set_option autoImplicit false

private theorem stationMomentumFree_sq {f : Space3 → ℝ} (hf : MemLp f 2 volume) :
    (∫ k, ‖angularFourierL2 (hf.toLp f) k‖^2) = ∫ x, (f x)^2 := by
  have h := angularFourierL2_real_inner (hf.toLp f) (hf.toLp f)
  simp only [L2.inner_def] at h
  have hleft : (fun k => ⟪angularFourierL2 (hf.toLp f) k, angularFourierL2 (hf.toLp f) k⟫_ℂ) =
      fun k => ((‖angularFourierL2 (hf.toLp f) k‖^2 : ℝ) : ℂ) := by
    funext k
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (angularFourierL2 (hf.toLp f) k)).trans
      (Complex.ofReal_pow _ _).symm
  have hright : (fun x => ⟪hf.toLp f x, hf.toLp f x⟫_ℝ) =ᵐ[volume] fun x => (f x)^2 := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, pow_two]
  rw [hleft, integral_complex_ofReal, Complex.ofReal_re, integral_congr_ae hright] at h
  exact h

private theorem stationMomentumFree_deriv {f : Space3 → ℝ} (hDiff : Differentiable ℝ f)
    (hf : MemLp f 2 volume) (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume) (i : Axis) :
    ⇑(angularFourierL2 ((hd i).toLp (partialD f i))) =ᵐ[volume]
      fun k => ((k i : ℝ) : ℂ) * Complex.I * angularFourierL2 (hf.toLp f) k := by
  let c (u : QG.Scalar.Geometry.PhysicalL2) := Complex.ofRealCLM.compLpL 2 volume u
  let F (u : QG.Scalar.Geometry.PhysicalL2) : FourierLp := 𝓕 (c u)
  let g (x : Space3) : ℂ := f x
  let u := hf.toLp f
  let v := (hd i).toLp (partialD f i)
  have hcast (x : Space3) : fderiv ℝ g x (axis i) = (partialD f i x : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ f) x (axis i) = _
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hDiff x), ContinuousLinearMap.fderiv]
    rfl
  have hu : ⇑(c u) =ᵐ[volume] g := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, hf.coeFn_toLp] with x h hx
    exact h.trans (congrArg Complex.ofReal hx)
  have hv : ⇑(c v) =ᵐ[volume] fun x => fderiv ℝ g x (axis i) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL v, (hd i).coeFn_toLp] with x h hx
    exact h.trans ((congrArg Complex.ofReal hx).trans (hcast x).symm)
  have hd' := waveL2_fourier_derivative (c u) (c v) i g
    (Complex.ofRealCLM.differentiable.comp hDiff) hu hv
  change ⇑(F v) =ᵐ[volume] (fun k => ((2 * Real.pi * k i : ℝ) : ℂ) * Complex.I * F u k) at hd'
  change ⇑(angularScaleLp (F v)) =ᵐ[volume] fun k => ((k i : ℝ) : ℂ) * Complex.I *
    angularScaleLp (F u) k
  filter_upwards [angularScaleLp_ae (F u), angularScaleLp_ae (F v),
    angularRep_qmp.ae hd'] with k hFu hFv hsymbol
  rw [hFu, hFv]
  change angularFactor • F v (angularUnit⁻¹ • k) =
    ((k i : ℝ) : ℂ) * Complex.I * (angularFactor • F u (angularUnit⁻¹ • k))
  rw [show F v (angularUnit⁻¹ • k) = _ from hsymbol]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
  have hscale : 2 * Real.pi * (angularUnit⁻¹ * k i) = k i := by
    rw [← mul_assoc, ← show angularUnit = 2 * Real.pi from rfl,
      mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
  rw [hscale]
  ring

/-- Compact C¹ tests have exactly the usual inhomogeneous first-order energy
when represented in the angular-frequency Fourier coordinates. -/
theorem stationMomentumFree_test {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) :
    ∃ h : MemLp f 2 volume,
      let F := angularFourierL2 (h.toLp f)
      MemLp (fun k => Real.sqrt (1 + ‖k‖^2) * ‖F k‖) 2 volume ∧
      (∫ k, (Real.sqrt (1 + ‖k‖^2) * ‖F k‖)^2) =
        ∫ x, (f x)^2 + ∑ i : Axis, (partialD f i x)^2 := by
  have h₀ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hd (i : Axis) : MemLp (partialD f i) 2 volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) (axis i))
  let F := angularFourierL2 (h₀.toLp f)
  let D (i : Axis) := angularFourierL2 ((hd i).toLp (partialD f i))
  have hEq : (fun k => (Real.sqrt (1 + ‖k‖^2) * ‖F k‖)^2) =ᵐ[volume]
      fun k => ‖F k‖^2 + ∑ i : Axis, ‖D i k‖^2 := by
    filter_upwards [ae_all_iff.mpr (stationMomentumFree_deriv (hf.differentiable one_ne_zero) h₀ hd)]
      with k hk
    have hDi (i : Axis) : ‖D i k‖^2 = (k i)^2 * ‖F k‖^2 := by
      rw [show D i k = _ from hk i, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
    simp_rw [hDi, ← Finset.sum_mul]
    ring
  have hInt {A : FourierLp} : Integrable (fun k => ‖A k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp A).aestronglyMeasurable).1 (Lp.memLp A)
  have hIntD := integrable_finsetSum _ (fun i (_ : i ∈ Finset.univ) => hInt (A := D i))
  refine ⟨h₀, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq ?_).2
    · exact (hInt.add hIntD).congr hEq.symm
    · exact (by fun_prop : Continuous (fun k : Space3 => Real.sqrt (1 + ‖k‖^2))).aestronglyMeasurable.mul
        (Lp.memLp F).aestronglyMeasurable.norm
  · change (∫ k, (Real.sqrt (1 + ‖k‖^2) * ‖F k‖)^2) = _
    rw [integral_congr_ae hEq, integral_add hInt hIntD, integral_finsetSum _ (fun i _ => hInt (A := D i))]
    rw [stationMomentumFree_sq h₀, integral_add
      ((memLp_two_iff_integrable_sq h₀.aestronglyMeasurable).1 h₀)
      (integrable_finsetSum _ (fun i (_ : i ∈ Finset.univ) =>
        (memLp_two_iff_integrable_sq (hd i).aestronglyMeasurable).1 (hd i))),
      integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq (hd i).aestronglyMeasurable).1 (hd i))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => stationMomentumFree_sq (hd i)

end QG.Scalar.Measurements.Stations
