import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiate the left symbol acting on the demodulated Schwartz packet. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel QG.Scalar.Laboratory Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace SchwartzMap Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor from QG.Boson.Labels.Fourier

private def symbolDerivative_phase (z : Space3) : Space3 →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp ((innerSL ℝ).flip z)

private theorem symbolDerivative_phase_apply (x z : Space3) :
    symbolDerivative_phase z x = Complex.I * (⟪x,z⟫_ℝ : ℂ) := rfl

private theorem symbolDerivative_phase_continuous : Continuous symbolDerivative_phase :=
  (continuous_const (y := Complex.I)).smul
    (((ContinuousLinearMap.compL ℝ Space3 ℝ ℂ) Complex.ofRealCLM).continuous.comp
      (innerSL ℝ).flip.continuous)

private theorem symbolDerivative_phase_norm (z : Space3) : ‖symbolDerivative_phase z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [symbolDerivative_phase_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm v z).trans_eq (mul_comm _ _)

private theorem symbolDerivative_weight (g : 𝓢(Space3, ℂ)) (n : ℕ) :
    Integrable (fun z => (1 + ‖z‖)^n * ‖g z‖) := by
  let b (i : ℕ) (z : Space3) := ((n.choose i : ℝ) * (‖z‖^i * ‖g z‖))
  have h := integrable_finsetSum (Finset.range (n+1))
    (f := b) fun i _ => (g.integrable_pow_mul volume i).const_mul (n.choose i : ℝ)
  convert h using 1
  ext z
  rw [add_comm (1 : ℝ), add_pow, Finset.sum_mul]
  simp only [b, one_pow, mul_one]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem symbolDerivative_slice (x : Space3) :
    (fun z : Space3 => (x,z)).HasTemperateGrowth := by
  have h := (Function.HasTemperateGrowth.const (x,(0 : Space3))).add
    (ContinuousLinearMap.inr ℝ Space3 Space3).hasTemperateGrowth
  change Function.HasTemperateGrowth
    (fun z : Space3 => (x,(0 : Space3)) + ContinuousLinearMap.inr ℝ Space3 Space3 z) at h
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h

private theorem symbolDerivative_fourier (g : 𝓢(Space3, ℂ)) (D : Space3 × Space3 → ℂ)
    (x : Space3) (hD : (fun z : Space3 => D (x,z)).HasTemperateGrowth) :
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z : Space3 => D (x,z))
        (faceFlatComplexFourier g)) (-x) =
      (fourierFactor : ℂ) * ∫ z, Complex.exp (symbolDerivative_phase z x) *
        (D (x,z) * faceFlatComplexFourier g z) := by
  rw [faceFlatComplexFourier_apply]
  congr 1
  exact integral_congr_ae (.of_forall fun z => by
    simp only [SchwartzMap.smulLeftCLM_apply_apply hD, smul_eq_mul, symbolDerivative_phase_apply,
      inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg])

theorem pilotGrazingSymbolDerivative (g : 𝓢(Space3, ℂ))
    (R : Space3 × Space3 → ℂ) (hR : R.HasTemperateGrowth) :
    let A := fun (D : Space3 × Space3 → ℂ) (x : Space3) =>
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z : Space3 => D (x,z))
        (faceFlatComplexFourier g)) (-x)
    Differentiable ℝ (A R) ∧ ∀ (x v : Space3),
      fderiv ℝ (A R) x v = A (fun p =>
        fderiv ℝ R p (v,0) + Complex.I * (⟪v,p.2⟫_ℝ:ℂ) * R p) x := by
  intro A
  let f := faceFlatComplexFourier g
  let j := ContinuousLinearMap.inl ℝ Space3 Space3
  let P (x z : Space3) := Complex.exp (symbolDerivative_phase z x)
  let F (x z : Space3) := P x z * (R (x,z) * f z)
  let F' (x z : Space3) : Space3 →L[ℝ] ℂ :=
    (P x z * f z) • ((fderiv ℝ R (x,z)).comp j + R (x,z) • symbolDerivative_phase z)
  have hCont : Continuous R := hR.1.continuous
  have hCont' : Continuous (fderiv ℝ R) := hR.1.continuous_fderiv (by simp)
  have hf : Continuous (fun z : Space3 => f z) := f.continuous
  have hP (x : Space3) : Continuous (P x) :=
    (symbolDerivative_phase_continuous.clm_apply continuous_const).cexp
  have hF (x : Space3) : Continuous (F x) := by
    dsimp only [F]
    exact (hP x).mul ((hCont.comp (continuous_const.prodMk continuous_id)).mul hf)
  have hF' (x : Space3) : Continuous (F' x) := by
    have hEval : Continuous (fun z : Space3 => (x,z)) := continuous_const.prodMk continuous_id
    have hComp : Continuous (fun z => (fderiv ℝ R (x,z)).comp j) :=
      ((ContinuousLinearMap.compL ℝ Space3 (Space3 × Space3) ℂ).flip j).continuous.comp
        (hCont'.comp hEval)
    exact ((hP x).mul hf).smul
      (hComp.add ((hCont.comp hEval).smul symbolDerivative_phase_continuous))
  have hPhase (x z : Space3) : ‖P x z‖ = 1 := by
    change ‖Complex.exp (symbolDerivative_phase z x)‖ = 1
    rw [symbolDerivative_phase_apply, Complex.norm_exp_I_mul_ofReal]
  have hFDeriv (x z : Space3) : HasFDerivAt (fun y => F y z) (F' x z) x := by
    have hSlice : HasFDerivAt (fun y : Space3 => (y,z)) j x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
    have hD := (hR.1.differentiable (by simp) (x,z)).hasFDerivAt.comp x hSlice
    convert ((symbolDerivative_phase z).hasFDerivAt.cexp.mul (hD.mul_const (f z))) using 1
    · funext y
      rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp only [F', P, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        smul_apply, smul_eq_mul]
      ring
  obtain ⟨k,C,hC,hGrowth⟩ := hR.norm_iteratedFDeriv_le_uniform 1
  have hR₀ (p : Space3 × Space3) : ‖R p‖ ≤ C * (1+‖p‖)^k := by
    simpa only [norm_iteratedFDeriv_zero] using hGrowth 0 (by decide) p
  have hR₁ (p : Space3 × Space3) : ‖fderiv ℝ R p‖ ≤ C * (1+‖p‖)^k := by
    simpa only [norm_iteratedFDeriv_one] using hGrowth 1 le_rfl p
  have hRep : A R = fun x => (fourierFactor : ℂ) * ∫ z, F x z :=
    funext fun x => symbolDerivative_fourier g R x (hR.comp (symbolDerivative_slice x))
  have hIntegral (x : Space3) : Integrable (F x) := by
    have hSlice : (fun z : Space3 => R (x,z)).HasTemperateGrowth :=
      hR.comp (symbolDerivative_slice x)
    let s := SchwartzMap.smulLeftCLM ℂ (fun z : Space3 => R (x,z)) f
    apply (s.integrable (μ := volume)).mono (hF x).aestronglyMeasurable
    exact .of_forall fun z => by
      change ‖P x z * (R (x,z) * f z)‖ ≤ ‖(SchwartzMap.smulLeftCLM ℂ (fun w => R (x,w)) f) z‖
      rw [SchwartzMap.smulLeftCLM_apply_apply hSlice, smul_eq_mul, norm_mul, hPhase, one_mul]
  have hUnder (x : Space3) : Integrable (F' x) ∧
      HasFDerivAt (fun y => ∫ z, F y z) (∫ z, F' x z) x := by
    let M := C * (2+‖x‖)^k
    let bound (z : Space3) := M * ((1+‖z‖)^(k+1) * ‖f z‖)
    have hBoundInt : Integrable bound := (symbolDerivative_weight f (k+1)).const_mul M
    have hLocal (y z : Space3) (hy : y ∈ ball x 1) :
        C * (1+‖(y,z)‖)^k ≤ M * (1+‖z‖)^k := by
      have hyNorm : ‖y‖ ≤ ‖x‖+1 := by
        rw [mem_ball, dist_eq_norm] at hy
        calc
          ‖y‖ = ‖y-x+x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y-x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖+1 := by linarith
      have hp : ‖(y,z)‖ ≤ ‖x‖+1+‖z‖ := by
        rw [Prod.norm_def]
        exact max_le (hyNorm.trans (le_add_of_nonneg_right (norm_nonneg _)))
          (le_add_of_nonneg_left (by positivity))
      have hProd : 1+‖(y,z)‖ ≤ (2+‖x‖)*(1+‖z‖) := by
        nlinarith only [hp, norm_nonneg x, norm_nonneg z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]
      calc
        _ ≤ C * ((2+‖x‖)*(1+‖z‖))^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hProd _) hC
        _ = _ := by rw [mul_pow, ← mul_assoc]
    have hBound (z y : Space3) (hy : y ∈ ball x 1) : ‖F' y z‖ ≤ bound z := by
      have hd : ‖(fderiv ℝ R (y,z)).comp j‖ ≤ M * (1+‖z‖)^k := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [← mul_one (M * (1+‖z‖)^k)]
        exact mul_le_mul ((hR₁ (y,z)).trans (hLocal y z hy))
          (ContinuousLinearMap.norm_inl_le_one ℝ Space3 Space3) (norm_nonneg _)
          (by dsimp only [M]; positivity)
      have hr := (hR₀ (y,z)).trans (hLocal y z hy)
      simp only [F', norm_smul, norm_mul, hPhase, one_mul]
      calc
        _ ≤ ‖f z‖ * (‖(fderiv ℝ R (y,z)).comp j‖ + ‖R (y,z) • symbolDerivative_phase z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖f z‖ * (M * (1+‖z‖)^k + M * (1+‖z‖)^k * ‖z‖) := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (add_le_add hd (mul_le_mul hr (symbolDerivative_phase_norm z) (norm_nonneg _)
              (by dsimp only [M]; positivity))) (norm_nonneg _)
        _ = bound z := by dsimp only [bound]; rw [pow_succ]; ring
    refine ⟨hBoundInt.mono' (hF' x).aestronglyMeasurable
      (.of_forall fun z => hBound z x (mem_ball_self one_pos)), ?_⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (bound := bound) (ball_mem_nhds x one_pos)
      (.of_forall fun y => (hF y).aestronglyMeasurable) (hIntegral x)
      (hF' x).aestronglyMeasurable (.of_forall hBound) hBoundInt
      (.of_forall fun z y _ => hFDeriv y z)
  have hDerivative (x : Space3) :
      HasFDerivAt (A R) ((fourierFactor : ℂ) • ∫ z, F' x z) x := by
    rw [hRep]
    exact (hUnder x).2.const_mul (fourierFactor : ℂ)
  refine ⟨fun x => (hDerivative x).differentiableAt, fun x v => ?_⟩
  have hRT : (fderiv ℝ R).HasTemperateGrowth := by
    refine ⟨hR.1.fderiv_right (by simp), fun n => ?_⟩
    obtain ⟨m,B,hB⟩ := hR.2 (n+1)
    exact ⟨m,B,fun p => by rw [norm_iteratedFDeriv_fderiv]; exact hB p⟩
  have hD₁ : (fun z : Space3 => fderiv ℝ R (x,z) (v,0)).HasTemperateGrowth :=
    (ContinuousLinearMap.apply ℝ ℂ (v,(0 : Space3))).hasTemperateGrowth.comp
      (hRT.comp (symbolDerivative_slice x))
  have hD₂ : (fun z : Space3 => Complex.I * (⟪v,z⟫_ℝ : ℂ)).HasTemperateGrowth := by
    have h := (symbolDerivative_phase v).hasTemperateGrowth
    change (fun z : Space3 => symbolDerivative_phase v z).HasTemperateGrowth at h
    simpa only [symbolDerivative_phase_apply, real_inner_comm v] using h
  let D (p : Space3 × Space3) := fderiv ℝ R p (v,0) + Complex.I * (⟪v,p.2⟫_ℝ : ℂ) * R p
  have hD : (fun z : Space3 => D (x,z)).HasTemperateGrowth :=
    hD₁.add (hD₂.mul (hR.comp (symbolDerivative_slice x)))
  change fderiv ℝ (A R) x v = A D x
  rw [(hDerivative x).fderiv]
  change (fourierFactor : ℂ) * (ContinuousLinearMap.apply ℝ ℂ v) (∫ z, F' x z) = _
  rw [← (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm (hUnder x).1]
  change _ = faceFlatComplexFourier
    (SchwartzMap.smulLeftCLM ℂ (fun z : Space3 => D (x,z)) (faceFlatComplexFourier g)) (-x)
  rw [symbolDerivative_fourier g D x hD]
  congr 1
  exact integral_congr_ae (.of_forall fun z => by
    simp only [F', D, P, f, j, ContinuousLinearMap.apply_apply, smul_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      symbolDerivative_phase_apply, smul_eq_mul]
    ring)

end QG.Scalar.Measurements.Stations
