import QG.Scalar.Fields.Reconstruction.WaveUncutEquation
import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Spatial Fourier representation of the uncut distributional derivative
family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology LineDeriv SchwartzMap FourierTransform InnerProductSpace ContDiff NNReal

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

/-- The normalized Fourier symbol of the second derivative in one axis. -/
theorem wave_fourier_of_second_derivative (u v w : WaveFourierL2) (j : Axis)
    (h₁ : (v : 𝓢'(Space3, ℂ)) = ∂_{axis j} (u : 𝓢'(Space3, ℂ)))
    (h₂ : (w : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v : 𝓢'(Space3, ℂ))) :
    ⇑(F w) =ᵐ[volume] fun k => -(((2 * Real.pi) ^ 2 * (k j) ^ 2 : ℝ) : ℂ) * F u k := by
  filter_upwards [wave_fourier_of_distribution_derivative u v j h₁,
    wave_fourier_of_distribution_derivative v w j h₂] with k hv hw
  change F v k = _ at hv
  change F w k = _ at hw
  rw [hw, hv]
  push_cast
  linear_combination
    (2 * (Real.pi : ℂ)) ^ 2 * (k j : ℂ) ^ 2 * F u k * Complex.I_sq

/-- A distributional spatial derivative family gives an exact Lebesgue L²
representative of the Fourier weight (1 + |k|²). -/
def waveBracketStep (v : List Axis → WaveFourierL2) (w : List Axis) : WaveFourierL2 :=
  v w - (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ • (∑ j : Axis, v (w ++ [j,j]))

private theorem waveFourier_bracketSum (u : WaveFourierL2) (d : Axis → WaveFourierL2)
    (hs : ∀ j, ⇑(F (d j)) =ᵐ[volume] fun k =>
      -(((2 * Real.pi) ^ 2 * (k j) ^ 2 : ℝ) : ℂ) * F u k) :
    ⇑(F (u - (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ • ∑ j, d j)) =ᵐ[volume]
      fun k => ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) * F u k := by
  let C : ℂ := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  let f (j : Axis) := F (d j)
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ f
  have he : F (u - C⁻¹ • ∑ j, d j) = F u - C⁻¹ • ∑ j, f j := by
    simp [f]
  change ⇑(F (u - C⁻¹ • ∑ j, d j)) =ᵐ[volume] _
  rw [he]
  filter_upwards [Lp.coeFn_sub (F u) (C⁻¹ • ∑ j, f j),
    Lp.coeFn_smul C⁻¹ (∑ j, f j), hsum, ae_all_iff.mpr hs] with k hsub hsmul hsum hj
  rw [hsub]
  change F u k - (C⁻¹ • ∑ j, f j) k = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.mul_sum]
  have hf (j : Axis) : C⁻¹ * f j k = -((k j ^ 2 : ℝ) : ℂ) * F u k := by
    rw [hj j]
    push_cast
    have hc' : (2 * (Real.pi : ℂ)) ^ 2 = C := by simp [C]
    rw [hc']
    change C⁻¹ * (-(C * (k j : ℂ) ^ 2) * F u k) = _
    calc
      _ = -(C⁻¹ * C) * (k j : ℂ) ^ 2 * F u k := by ring
      _ = _ := by rw [inv_mul_cancel₀ hC, neg_one_mul]
  simp_rw [hf]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

def waveBracketPower (v : List Axis → WaveFourierL2) : ℕ → List Axis → WaveFourierL2
  | 0 => v
  | m + 1 => waveBracketStep (waveBracketPower v m)

/-- Each radial Fourier weight is represented by a finite combination of
the same actual distributional derivative family. -/
theorem waveBracketPower_fourier (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) (m : ℕ) :
    ⇑(F (waveBracketPower v m w)) =ᵐ[volume]
      fun k => ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) ^ m * F (v w) k := by
  have hSecond (w : List Axis) (j : Axis) : ⇑(F (v (w ++ [j,j]))) =ᵐ[volume]
      fun k => -(((2 * Real.pi) ^ 2 * (k j) ^ 2 : ℝ) : ℂ) * F (v w) k :=
    wave_fourier_of_second_derivative (v w) (v (w ++ [j])) (v (w ++ [j,j])) j (h w j)
      (by simpa [List.append_assoc] using h (w ++ [j]) j)
  induction m generalizing w with
  | zero => simp [waveBracketPower]
  | succ m ih =>
    have hs (j : Axis) : ⇑(F (waveBracketPower v m (w ++ [j,j]))) =ᵐ[volume]
        fun k => -(((2 * Real.pi) ^ 2 * (k j) ^ 2 : ℝ) : ℂ) * F (waveBracketPower v m w) k := by
      filter_upwards [ih (w ++ [j,j]), ih w, hSecond w j] with k hj hw hsec
      change F (waveBracketPower v m (w ++ [j,j])) k = _ at hj
      change F (waveBracketPower v m w) k = _ at hw
      change F (v (w ++ [j,j])) k = _ at hsec
      rw [hj, hw, hsec]
      ring
    filter_upwards [waveFourier_bracketSum _ _ hs, ih w] with k hk hw
    change F (waveBracketPower v m w) k = _ at hw
    change F (waveBracketStep (waveBracketPower v m) w) k = _
    change F (waveBracketStep (waveBracketPower v m) w) k = _ at hk
    rw [hk, hw, pow_succ']
    ring

private theorem momentumDecay_memLp :
    MemLp (fun k : Space3 => (1 + ‖k‖ ^ 2)⁻¹) 2 volume := by
  have hm : Measurable (fun k : Space3 => (1 + ‖k‖ ^ 2)⁻¹) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), Real.rpow_two, inv_pow]

/-- Fourier L¹ moments in three dimensions from the actual spatial L²
derivative family. The weight keeps both zero frequency and infinity. -/
theorem waveFourier_moment_integrable (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) (m : ℕ) :
    Integrable (fun k => ‖k‖ ^ m * ‖F (v w) k‖) := by
  have hf : Integrable (fun k : Space3 => (1 + ‖k‖ ^ 2)⁻¹ *
      ‖F (waveBracketPower v (m + 1) w) k‖) :=
    momentumDecay_memLp.integrable_mul (Lp.memLp _).norm
  refine hf.mono' ((measurable_norm.pow_const m).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable (F (v w))).norm)) ?_
  filter_upwards [waveBracketPower_fourier v h w (m + 1)] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  change F (waveBracketPower v (m + 1) w) k = _ at hk
  rw [hk, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← mul_assoc]
  rw [pow_succ' (1 + ‖k‖ ^ 2) m, inv_mul_cancel_left₀ (by positivity : 1 + ‖k‖ ^ 2 ≠ 0)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg k)
  nlinarith only [sq_nonneg (‖k‖ - 1 / 2)]

/-- The smooth representative recovered from the uncut Fourier jet. -/
def waveSmoothRepresentative (u : WaveFourierL2) : Space3 → ℂ :=
  𝓕⁻ (⇑(F u))

theorem waveSmoothRepresentative_smooth (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) : ContDiff ℝ ∞ (waveSmoothRepresentative (v w)) := by
  have he : waveSmoothRepresentative (v w) = fun x => 𝓕 (⇑(F (v w))) (-x) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [he]
  exact (Real.contDiff_fourier (fun m _ => waveFourier_moment_integrable v h w m)).comp contDiff_neg

theorem waveSmoothRepresentative_ae (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) : waveSmoothRepresentative (v w) =ᵐ[volume] ⇑(v w) := by
  have hI : Integrable (⇑(F (v w))) :=
    (integrable_norm_iff (Lp.aestronglyMeasurable _)).mp
      (by simpa only [pow_zero, one_mul] using waveFourier_moment_integrable v h w 0)
  have hm := Lp.memLp (F (v w))
  unfold waveSmoothRepresentative
  have hi := QG.Geometry.fourierInv_ae_eq_Lp hI hm
  rw [Lp.toLp_coeFn] at hi
  have h_inv : 𝓕⁻ (F (v w)) = v w := F.symm_apply_apply _
  rwa [h_inv] at hi

private def momentumDecay (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private def waveFourierKernel (x k : Space3) : ℂ :=
  star (Complex.exp ((↑(2 * Real.pi * ⟪k,x⟫_ℝ)) * Complex.I)) * (momentumDecay k : ℂ)

private theorem waveFourierKernel_norm (x k : Space3) : ‖waveFourierKernel x k‖ = momentumDecay k := by
  unfold waveFourierKernel
  rw [norm_mul]
  erw [norm_star]
  rw [Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg]
  unfold momentumDecay
  positivity

private theorem waveFourierKernel_memLp (x : Space3) : MemLp (waveFourierKernel x) 2 volume :=
  momentumDecay_memLp.mono' (by unfold waveFourierKernel momentumDecay; fun_prop)
    (Eventually.of_forall fun k => (waveFourierKernel_norm x k).le)

private def waveFourierKernelLp (x : Space3) : WaveFourierL2 :=
  (waveFourierKernel_memLp x).toLp _

/-- Evaluation after removing one positive radial Fourier bracket is a
bounded linear functional on spatial L². -/
def waveEvaluation (x : Space3) : WaveFourierL2 →L[ℂ] ℂ :=
  (innerSL ℂ (waveFourierKernelLp x)).comp F.toContinuousLinearEquiv.toContinuousLinearMap

theorem waveEvaluation_bracket (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) (x : Space3) :
    waveEvaluation x (waveBracketStep v w) = waveSmoothRepresentative (v w) x := by
  unfold waveEvaluation waveSmoothRepresentative
  rw [Real.fourierInv_eq']
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waveBracketPower_fourier v h w 1,
    (waveFourierKernel_memLp x).coeFn_toLp] with k hk hl
  change F (waveBracketStep v w) k = _ at hk
  change waveFourierKernelLp x k = waveFourierKernel x k at hl
  rw [hl, hk, pow_one]
  let e : ℂ := Complex.exp ((↑(2 * Real.pi * ⟪k,x⟫_ℝ)) * Complex.I)
  change (((1 + ‖k‖ ^ 2 : ℝ) : ℂ) * F (v w) k) * star (waveFourierKernel x k) =
    e * F (v w) k
  have he : star (waveFourierKernel x k) = (momentumDecay k : ℂ) * e := by
    change star (star e * (momentumDecay k : ℂ)) = _
    rw [star_mul, star_star]
    simp
  rw [he]
  have hd : (momentumDecay k : ℂ) * ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, momentumDecay, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  linear_combination (F (v w) k * Complex.exp ((↑(2 * Real.pi * ⟪k,x⟫_ℝ)) * Complex.I)) * hd

/-- Inverse Fourier reconstruction intertwines the true spatial derivative
with ordinary pointwise differentiation. -/
theorem waveSmoothRepresentative_partial (v : List Axis → WaveFourierL2)
    (h : ∀ w j, (v (w ++ [j]) : 𝓢'(Space3, ℂ)) = ∂_{axis j} (v w : 𝓢'(Space3, ℂ)))
    (w : List Axis) (j : Axis) (x : Space3) :
    fderiv ℝ (waveSmoothRepresentative (v w)) x (axis j) =
      waveSmoothRepresentative (v (w ++ [j])) x := by
  let L : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := -(innerSL ℝ (E := Space3))
  let f := ⇑(F (v w))
  have he (g : Space3 → ℂ) (y : Space3) :
      𝓕⁻ g y = VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ g y := by
    simp [Real.fourierInv_eq, VectorFourier.fourierIntegral, L]
    rfl
  have hf : Integrable f :=
    (integrable_norm_iff (Lp.aestronglyMeasurable _)).mp
      (by simpa only [pow_zero, one_mul] using waveFourier_moment_integrable v h w 0)
  have hf' : Integrable (fun k => ‖k‖ * ‖f k‖) := by
    simpa only [pow_one] using waveFourier_moment_integrable v h w 1
  unfold waveSmoothRepresentative
  rw [show (𝓕⁻ (⇑(F (v w)))) = _ from funext (he _), he, VectorFourier.fderiv_fourierIntegral L hf hf']
  have hd : Integrable (VectorFourier.fourierSMulRight L f) := by
    refine (hf'.const_mul (2 * Real.pi * ‖L‖)).mono'
      hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with k
    exact (VectorFourier.norm_fourierSMulRight_le L f k).trans (le_of_eq (by ring))
  rw [Real.fourierIntegral_continuousLinearMap_apply' hd]
  unfold VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards [wave_fourier_of_distribution_derivative (v w) (v (w ++ [j])) j (h w j)] with k hk
  rw [hk]
  congr 1
  rw [VectorFourier.fourierSMulRight_apply]
  have hi : (innerSL ℝ (E := Space3)) k (axis j) = k j := by
    simpa [axis] using (EuclideanSpace.inner_single_right j (1 : ℝ) k)
  simp only [L, neg_apply, hi, f, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem waveEvaluation_integral (x : Space3) (u : WaveFourierL2) :
    waveEvaluation x u = ∫ k, star (waveFourierKernel x k) * F u k := by
  change ⟪waveFourierKernelLp x, F u⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(waveFourierKernel_memLp x).coeFn_toLp] with k hk
  change waveFourierKernelLp x k = waveFourierKernel x k at hk
  rw [hk]
  exact mul_comm _ _

private theorem waveEvaluation_lipschitz (x : Space3) :
    LipschitzWith ‖waveFourierKernelLp 0‖₊ (waveEvaluation x) := by
  have he : ‖waveFourierKernelLp x‖ = ‖waveFourierKernelLp 0‖ := by
    simp only [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(waveFourierKernel_memLp x).coeFn_toLp,
      (waveFourierKernel_memLp 0).coeFn_toLp] with k hk hl
    change waveFourierKernelLp x k = _ at hk
    change waveFourierKernelLp 0 k = _ at hl
    rw [hk, hl, waveFourierKernel_norm, waveFourierKernel_norm]
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖⟪waveFourierKernelLp x, F (u - v)⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans_eq (by rw [he, F.norm_map]; rfl)

/-- Joint continuity of the bracket-regularized evaluation, with no
restriction on the complex spatial L² argument. -/
theorem waveEvaluation_continuous :
    Continuous (fun z : WaveFourierL2 × Space3 => waveEvaluation z.2 z.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ ‖waveFourierKernelLp 0‖₊
    _ waveEvaluation_lipschitz
  intro u
  simp_rw [waveEvaluation_integral]
  refine continuous_of_dominated (bound := fun k => momentumDecay k * ‖F u k‖)
    (fun x => ?_) (fun x => Eventually.of_forall fun k => ?_) ?_ (Eventually.of_forall fun k => ?_)
  · have hd : Continuous momentumDecay := (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun k : Space3 => by positivity : ∀ k : Space3, (1 + ‖k‖ ^ 2 : ℝ) ≠ 0)
    have he : Continuous (fun k : Space3 => Complex.exp ((↑(2 * Real.pi * ⟪k,x⟫_ℝ)) * Complex.I)) := by
      fun_prop
    have hk : Continuous (waveFourierKernel x) := he.star.mul (Complex.continuous_ofReal.comp hd)
    exact hk.star.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  · rw [norm_mul, norm_star, waveFourierKernel_norm]
  · exact momentumDecay_memLp.integrable_mul (Lp.memLp (F u)).norm
  · unfold waveFourierKernel
    fun_prop

end QG.Scalar.Fields
