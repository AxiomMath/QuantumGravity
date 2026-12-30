import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxPhysicalEnd
import QG.Geometry.Constraints.SignMultiplier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Physical L² Plancherel control of reconstructed rates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private abbrev radianScale : ℝ := 2 * Real.pi

private theorem radianScale_pos : 0 < radianScale := by unfold radianScale; positivity

private theorem inverseModeAux (b : Space3 → ℂ) (x : Space3) :
    (∫ k, cis ⟪k,x⟫_ℝ * b k) = (𝓕⁻ b) (radianScale⁻¹ • x) := by
  rw [Real.fourierInv_eq']
  exact integral_congr_ae (.of_forall fun k => by
    change cis ⟪k,x⟫_ℝ * b k =
      Complex.exp (↑(radianScale * ⟪k, radianScale⁻¹ • x⟫_ℝ) * Complex.I) • b k
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ radianScale_pos.ne', one_mul]
    simp [cis, smul_eq_mul, mul_comm Complex.I])

private theorem scaledMode_memLp_two (Q t : ℝ) {b : ModeDensity} (l : ℤ)
    (h₁ : Integrable (b l)) (h₂ : MemLp (b l) 2 volume) :
    let f := fun x => (auxFourierNormalization : ℂ) * auxFourierMode Q b t x l
    MemLp f 2 volume ∧ eLpNorm f 2 volume = eLpNorm (b l) 2 volume := by
  let f := fun x => (auxFourierNormalization : ℂ) * auxFourierMode Q b t x l
  let g : Space3 → ℂ := 𝓕⁻ (b l)
  let J := auxFourierNormalization
  have hJ : 0 < J := Real.rpow_pos_of_pos radianScale_pos _
  have hJac : J ^ 2 * radianScale ^ 3 = 1 := by
    change (radianScale ^ (-3 / 2 : ℝ)) ^ 2 * radianScale ^ 3 = 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul radianScale_pos.le, ← Real.rpow_natCast _ 3,
      ← Real.rpow_add radianScale_pos]
    norm_num
  have hF : Continuous g := by
    rw [show g = (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr h₁).toLp :
          Space3 → ℂ) from (Real.Lp.fourierTransformInv_toLp _).symm]
    exact BoundedContinuousFunction.continuous _
  have hfForm : f = fun x => (J : ℂ) *
      (cis ((l : ℝ) * (t + Q * x 2)) * g (radianScale⁻¹ • x)) := by
    funext x
    change (J : ℂ) * auxFourierMode Q b t x l = _
    rw [auxFourierMode_eq_phase_mul, inverseModeAux]
  have hfm : AEStronglyMeasurable f volume := by
    rw [hfForm]
    apply Continuous.aestronglyMeasurable
    apply continuous_const.mul
    apply Continuous.mul
    · unfold cis
      fun_prop
    · exact hF.comp (continuous_const_smul radianScale⁻¹)
  have hnorm (x : Space3) : ‖f x‖ = J * ‖g (radianScale⁻¹ • x)‖ := by
    rw [hfForm]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hJ.le, cis,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have hgAE := QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂
  have hgM : MemLp g 2 volume := (memLp_congr_ae hgAE).2 (Lp.memLp _)
  have hgNorm : eLpNorm g 2 volume = eLpNorm (b l) 2 volume := by
    rw [eLpNorm_congr_ae hgAE, ← Lp.enorm_def, ← eLpNorm_congr_ae h₂.coeFn_toLp, ← Lp.enorm_def]
    exact (Lp.fourierTransformₗᵢ Space3 ℂ).symm.enorm_map _
  have gInt : Integrable (fun x => ‖g x‖ ^ (2 : ℕ)) :=
    (memLp_two_iff_integrable_sq_norm hgM.aestronglyMeasurable).mp hgM
  have hInt : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) := by
    simp_rw [hnorm, mul_pow]
    exact ((integrable_comp_smul_iff volume (fun x => ‖g x‖ ^ (2 : ℕ))
      (inv_ne_zero radianScale_pos.ne')).mpr gInt).const_mul _
  have hfM := (memLp_two_iff_integrable_sq_norm hfm).mpr hInt
  refine ⟨hfM, ?_⟩
  rw [← hgNorm, ← ofReal_lpNorm hfM, ← ofReal_lpNorm hgM]
  congr 1
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hfm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hgM.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  simp_rw [hnorm, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖g x‖ ^ (2 : ℕ))
    radianScale_pos.le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, hJac, one_mul]

/-- The fixed-phase Fourier synthesis maps absolute mode L² mass to
physical L², with its unitary normalization. -/
theorem evalMode_memLp_two {s : ℕ} (Q t : ℝ) {b : ModeDensity}
    (hb : ∀ l, Measurable (b l)) (h₁ : modeSourceNorm s 1 b < ∞)
    (h₂ : modeSourceNorm s 2 b < ∞) : MemLp (evalMode Q b t) 2 volume := by
  let μ : Measure Space3 := volume
  let f (l : ℤ) (x : Space3) := (auxFourierNormalization : ℂ) * auxFourierMode Q b t x l
  have hsum₂ : (∑' l, eLpNorm (b l) 2 μ) < ∞ := by
    have hzero := (modeSourceNorm_order_mono (Nat.zero_le s) 2 b).trans_lt h₂
    have he (l : ℤ) : weightedMode 0 b l = b l := by funext x; simp [weightedMode, auxModeWeight]
    simpa only [modeSourceNorm, he] using hzero
  obtain ⟨hint, _⟩ := modeSourceNorm_L1_integrable (fun l => (hb l).aestronglyMeasurable) h₁
  have hLm (l : ℤ) : MemLp (b l) 2 μ :=
    (ENNReal.le_tsum l).trans_lt hsum₂
  have hFm (l : ℤ) := scaledMode_memLp_two Q t l (hint l) (hLm l)
  let L (l : ℤ) : Lp ℂ 2 μ := (hFm l).1.toLp (f l)
  have hL (l : ℤ) : ‖L l‖ₑ = eLpNorm (b l) 2 μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hFm l).1.coeFn_toLp]
    exact (hFm l).2
  have hs : (∑' l, ‖L l‖ₑ) ≠ ∞ := by simp_rw [hL]; exact hsum₂.ne
  apply (memLp_congr_ae ?_).mp (Lp.memLp (∑' l, L l))
  have hAE : ∀ᵐ x ∂μ, ∀ l, L l x = f l x := ae_all_iff.mpr fun l => (hFm l).1.coeFn_toLp
  filter_upwards [Lp.coeFn_tsum hs, hAE] with x hx hf
  rw [hx]
  change (∑' l, L l x) = (auxFourierNormalization : ℂ) * ∑' l, auxFourierMode Q b t x l
  simp_rw [hf, f, tsum_mul_left]

theorem evalMode_re_memLp_two {Q t : ℝ} {b : ModeDensity}
    (hf : MemLp (evalMode Q b t) 2 volume) :
    MemLp (Complex.re ∘ evalMode Q b t) 2 volume := by
  have hm := Complex.continuous_re.measurable.comp_aemeasurable hf.aemeasurable
  exact hf.mono hm.aestronglyMeasurable (.of_forall fun x => Complex.abs_re_le_norm (evalMode Q b t x))

theorem reconstructedAux_graph_slot_partialD_memLp_two {s : ℕ} (hs : 1 ≤ s) (Q t : ℝ)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) (i : Axis) :
    MemLp (partialD (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) i)
      2 volume := by
  let b := affineAuxJetMode s z (.inr (j,i))
  have hf := evalMode_memLp_two Q t (affineAuxJetMode_measurable s z (.inr (j,i)))
    ((affineAuxJetMode_norm_le s z (.inr (j,i))).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top))
    ((affineAuxJetMode_derivative_norm_le s z j i).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top))
  have he : partialD (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) i =
      Complex.re ∘ evalMode Q b t := funext fun x => reconstructedAux_graph_slot_partialD Q t hs z j i x
  rw [he]
  exact evalMode_re_memLp_two hf

end QG.Scalar.Geometry.AuxiliaryPrice
