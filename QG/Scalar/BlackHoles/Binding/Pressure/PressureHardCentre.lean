import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardWindow
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Momentum derivatives of the canonical hard-column Fourier transform. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ContDiff FourierTransform InnerProductSpace Topology
open QG.ScalarModel
open QG.ScalarModel.BH (K)
open QG.ScalarModel.Null QG.Canonical.ReleasedColumn

namespace QG.Scalar.Binding.PressureHardCentre

open QG.Scalar.Binding.PressureHardWindow (transform window)
open private momentum_formula momentumScale momentumScale_ne momentumNormalization fourier_ae
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {H : Hilbert}

/-- The canonical release Fourier separates the actual hard window from the
momentum analysis on every compact age and centre section in its integral domain. -/
theorem releaseFourier_eq (g : ℝ → ℝ) (hg : Continuous g) (hgi : Integrable g)
    (b : ℝ) (f : ReleaseIndex → H.E) (p : JointIndex)
    (hw : 0 < K p.1.1)
    (hf : ∀ X, Continuous (fun u => f (p.1,u,X)))
    (hfi : ∀ X, Integrable (fun u => f (p.1,u,X))) :
    releaseFourier g b f p =
      (cis (b*p.2.1^2/2) * transform (window g (K p.1.1)) (p.2.1 - p.2.2.1)) •
        momentumFourier (H := H)
          (fun X => negativeFourier (fun u => f (p.1,u,X)) p.2.2.1) p.2.2.2 := by
  let w := K p.1.1
  have hW : Continuous (window g w) := continuous_const.mul (hg.comp (continuous_id.div_const _))
  have hWI : Integrable (window g w) := by
    change Integrable (fun z : ℝ => (Real.sqrt w)⁻¹ * g (z / w))
    simp only [div_eq_inv_mul]
    exact (hgi.comp_mul_left' (inv_ne_zero hw.ne')).const_mul _
  unfold releaseFourier momentumFourier
  change _ • (∫ X, cis (-⟪X,p.2.2.2⟫_ℝ) •
    shiftedWindow (window g w) (fun u => f (p.1,u,X)) b p.2.1 p.2.2.1) = _
  have hEq (X : Space3) := PressureHardWindow.shiftedWindow_eq hW hWI (hf X) (hfi X)
    b p.2.1 p.2.2.1
  simp_rw [hEq]
  simp_rw [smul_comm (cis _) (_ : ℂ) (_ : H.E), integral_smul]
  exact smul_comm (_ : ℝ) (_ : ℂ) _

private def pairing : Space3 →L[ℝ] Space3 →L[ℝ] ℝ :=
  momentumScale • (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ)

private theorem pairing_apply (X p : Space3) : pairing X p = momentumScale * ⟪X,p⟫_ℝ := by
  change momentumScale * (innerSL ℝ X p) = momentumScale * ⟪X,p⟫_ℝ
  exact congrArg (momentumScale * ·) (innerSL_apply_apply ℝ X p)

private theorem momentum_eq_fourierIntegral (f : Space3 → H.E) :
    momentumFourier (H := H) f =
      momentumNormalization • VectorFourier.fourierIntegral Real.fourierChar
        volume pairing.toLinearMap₁₂ f := by
  funext p
  rw [momentum_formula, Real.fourier_eq]
  change _ = momentumNormalization • ∫ X, Real.fourierChar (-(pairing X p)) • f X
  simp only [pairing_apply, real_inner_smul_right]

private def moment {n : ℕ} (m : Fin n → Space3) (f : Space3 → H.E) (X : Space3) : H.E :=
  (-Complex.I) ^ n • (∏ i, ⟪X,m i⟫_ℝ) • f X

private theorem fourierPow_apply (f : Space3 → H.E) (n : ℕ) (m : Fin n → Space3) (X : Space3) :
    VectorFourier.fourierPowSMulRight pairing f X n m = moment m f X := by
  rw [VectorFourier.fourierPowSMulRight_apply]
  simp_rw [pairing_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_smul]
  have h (r : ℝ) (v : H.E) : r • v = (r : ℂ) • v := by exact RCLike.real_smul_eq_coe_smul (K := ℂ) r v
  rw [h (momentumScale ^ n), smul_smul, Complex.ofReal_pow, ← mul_pow]
  have hc : -(2 * (Real.pi : ℂ) * Complex.I) * (momentumScale : ℂ) = -Complex.I := by
    unfold momentumScale
    push_cast
    field_simp
  rw [hc]
  rfl

/-- The order-n momentum derivative inserts the full mixed spatial moment,
with the negative Fourier sign and unit physical scale. -/
theorem iteratedFDeriv_momentumFourier (f : Space3 → H.E) (n : ℕ)
    (hf : AEStronglyMeasurable f volume)
    (hMom : ∀ j ≤ n, Integrable (fun X => ‖X‖ ^ j * ‖f X‖))
    (p : Space3) (m : Fin n → Space3) :
    iteratedFDeriv ℝ n (momentumFourier (H := H) f) p m =
      momentumFourier (H := H) (moment m f) p := by
  have hMo : ∀ j : ℕ, j ≤ (n : ℕ∞) → Integrable (fun X : Space3 => ‖X‖ ^ j * ‖f X‖) :=
    fun j hj => hMom j (by exact_mod_cast hj)
  have hPow := VectorFourier.integrable_fourierPowSMulRight pairing (hMom n le_rfl) hf
  rw [momentum_eq_fourierIntegral, iteratedFDeriv_const_smul_apply,
    VectorFourier.iteratedFDeriv_fourierIntegral pairing hMo hf (by exact_mod_cast le_rfl : n ≤ (n : ℕ∞))]
  change momentumNormalization • VectorFourier.fourierIntegral Real.fourierChar
    volume pairing.toLinearMap₁₂ (fun X => VectorFourier.fourierPowSMulRight pairing f X n) p m = _
  rw [VectorFourier.fourierIntegral_continuousMultilinearMap_apply Real.continuous_fourierChar hPow,
    momentum_eq_fourierIntegral]
  · simp only [fourierPow_apply]
    rfl
  · exact (VectorFourier.contDiff_fourierIntegral pairing hMo).contDiffAt


private theorem lpNorm_square {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {m : Measure X} {u : X → E} (hu : AEStronglyMeasurable u m) :
    lpNorm u 2 m ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂m := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem momentum_factor :
    momentumNormalization ^ 2 * |(momentumScale ^ 3)⁻¹| = 1 := by
  let t := 2 * Real.pi
  have ht : 0 < t := by dsimp [t]; positivity
  change (t ^ (-3/2 : ℝ)) ^ 2 * |((t⁻¹)^3)⁻¹| = 1
  rw [← Real.rpow_mul_natCast ht.le, show (-3/2 : ℝ) * (2 : ℕ) = -3 by norm_num,
    Real.rpow_neg ht.le, Real.rpow_ofNat, abs_inv, abs_pow, abs_inv,
    abs_of_pos ht]
  rw [inv_pow, inv_inv]
  exact inv_mul_cancel₀ (pow_ne_zero _ ht.ne')

/-- Plancherel for the normalized negative-sign momentum analysis on
integrable Hilbert-valued square-integrable fields. -/
theorem momentum_plancherel {f : Space3 → H.E} (hfi : Integrable f) (hf : MemLp f 2 volume) :
    MemLp (momentumFourier (H := H) f) 2 volume ∧
      lpNorm (momentumFourier (H := H) f) 2 volume = lpNorm f 2 volume := by
  let U : Lp H.E 2 (volume : Measure Space3) := 𝓕 (hf.toLp f)
  have hEq : momentumFourier (H := H) f =ᵐ[volume]
      fun p => momentumNormalization • U (momentumScale • p) := by
    have hh := fourier_ae (hf.toLp f) (hfi.congr hf.coeFn_toLp.symm)
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      momentumScale_ne).ae hh] with p hp
    rw [momentum_formula, ← Real.fourier_congr_ae hf.coeFn_toLp, ← hp]
  have hMeas : AEStronglyMeasurable (momentumFourier (H := H) f) volume :=
    ((Lp.aestronglyMeasurable U).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume momentumScale_ne)).const_smul
        momentumNormalization |>.congr hEq.symm
  have hCont : 0 ≤ momentumNormalization := by unfold momentumNormalization; positivity
  have hSq : (fun p => ‖momentumFourier (H := H) f p‖ ^ 2) =ᵐ[volume]
      fun p => momentumNormalization ^ 2 * ‖U (momentumScale • p)‖ ^ 2 := by
    filter_upwards [hEq] with p hp
    rw [hp, norm_smul, Real.norm_of_nonneg hCont, mul_pow]
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).1 (Lp.memLp U)
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).2 ?_, ?_⟩
  · apply Integrable.congr _ hSq.symm
    exact ((integrable_comp_smul_iff volume _ momentumScale_ne).2 hI).const_mul _
  · apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).1
    rw [lpNorm_square hMeas, integral_congr_ae hSq, integral_const_mul,
      Measure.integral_comp_smul volume (fun p => ‖U p‖ ^ 2) momentumScale,
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, momentum_factor, one_mul,
      ← lpNorm_square (Lp.aestronglyMeasurable U)]
    change ‖U‖ ^ 2 = _
    rw [show U = 𝓕 (hf.toLp f) from rfl, Lp.norm_fourier_eq, Lp.norm_toLp, toReal_eLpNorm]

/-- Restricting the centre to a physical ball controls the mixed momentum
derivatives in the same Hilbert-valued Lebesgue square norm. -/
theorem momentum_derivative_le {f : Space3 → H.E} (hf : MemLp f 2 volume)
    {A : ℝ} (hA : 0 ≤ A) (hSupp : ∀ X, A < ‖X‖ → f X = 0) (n : ℕ)
    (m : Fin n → Space3) (hm : ∀ i, ‖m i‖ ≤ 1) :
    let D := fun p => iteratedFDeriv ℝ n (momentumFourier (H := H) f) p m
    MemLp D 2 volume ∧ lpNorm D 2 volume ≤ A ^ n * lpNorm f 2 volume := by
  have hEn (j : ℕ) : ∀ X : Space3, ‖‖X‖ ^ j * ‖f X‖‖ ≤ A ^ j * ‖f X‖ := by
    intro X
    by_cases hX : ‖X‖ ≤ A
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    · simp [hSupp X (lt_of_not_ge hX)]
  have hfi : Integrable f := by
    let E := Metric.closedBall (0 : Space3) A
    let _ : IsFiniteMeasure ((volume : Measure Space3).restrict E) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have he : E.indicator f = f := by
      funext X
      by_cases hX : ‖X‖ ≤ A
      · exact Set.indicator_of_mem (by simpa [E] using hX) _
      · rw [Set.indicator_of_notMem (by simpa [E] using hX) _, hSupp _ (lt_of_not_ge hX)]
    rw [← he]
    have hb : IntegrableOn f E := (hf.restrict E).integrable (by norm_num)
    exact hb.integrable_indicator measurableSet_closedBall
  have hMom (j : ℕ) (_ : j ≤ n) : Integrable (fun X : Space3 => ‖X‖ ^ j * ‖f X‖) :=
    (hfi.norm.const_mul _).mono' ((continuous_norm.pow j).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.norm) (ae_of_all _ (hEn j))
  have hMeas : AEStronglyMeasurable (moment m f) volume := by
    have hProd : Continuous (fun X : Space3 => ∏ i, ⟪X,m i⟫_ℝ) := by fun_prop
    exact (hProd.aestronglyMeasurable.smul hf.aestronglyMeasurable).const_smul _
  have hPoint (X : Space3) : ‖moment m f X‖ ≤ A ^ n * ‖f X‖ := by
    rw [moment, norm_smul, norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      Real.norm_eq_abs, Finset.abs_prod]
    by_cases hX : ‖X‖ ≤ A
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ∏ _i : Fin n, A := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
          (abs_real_inner_le_norm X (m i)).trans <| (mul_le_mul_of_nonneg_left (hm i) (norm_nonneg X)).trans
            (by rwa [mul_one]))
        _ = A ^ n := by simp
    · simp [hSupp X (lt_of_not_ge hX)]
  have hL1 := (hfi.norm.const_mul (A ^ n)).mono' hMeas (ae_of_all _ hPoint)
  have hDom : MemLp (fun X => A ^ n * ‖f X‖) 2 volume := (hf.norm.const_smul (A ^ n))
  have hL2 := hDom.mono' hMeas (ae_of_all _ hPoint)
  obtain ⟨hMem, hEval⟩ := momentum_plancherel hL1 hL2
  simp_rw [iteratedFDeriv_momentumFourier f n hf.aestronglyMeasurable hMom]
  refine ⟨hMem, hEval.le.trans ((lpNorm_mono_real hDom hPoint).trans_eq ?_)⟩
  change lpNorm (A ^ n • (fun X => ‖f X‖)) 2 volume = _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (pow_nonneg hA _), lpNorm_norm hf.aestronglyMeasurable]

end QG.Scalar.Binding.PressureHardCentre
