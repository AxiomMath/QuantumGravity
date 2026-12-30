import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseBody

/-! Exact change of norm from sorted body waves to all Bose labels. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

set_option maxHeartbeats 700000

private abbrev SpinWave (b : Bool) := Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)
private abbrev BoseSpinWave (b : Bool) := Lp (FixedTotalSpin 1) 2 (tripleBoseCoefficientMeasure b)

private theorem tripleBoseMeasure_eq (b : Bool) :
    tripleBoseCoefficientMeasure b = (6 : ℝ≥0∞) • tripleCoefficientMeasure b := by
  rw [tripleBoseCoefficientMeasure, tripleLabelMeasure_univ]

private theorem tripleBoseAE_eq (b : Bool) :
    ae (tripleBoseCoefficientMeasure b) = ae (tripleCoefficientMeasure b) := by
  rw [tripleBoseMeasure_eq, Measure.ae_ennreal_smul_measure_eq (by norm_num : (6 : ℝ≥0∞) ≠ 0)]

private def readBoseSpin (b : Bool) : SpinWave b →L[ℝ] BoseSpinWave b :=
  Lp.LpToLpOfMeasureLeSMul (c := 6) (by simp) (tripleBoseMeasure_eq b).le

private theorem ae_readBoseSpin (b : Bool) (f : SpinWave b) :
    ⇑(readBoseSpin b f) =ᵐ[tripleBoseCoefficientMeasure b] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

private theorem norm_readBoseSpin (b : Bool) (f : SpinWave b) :
    ‖readBoseSpin b f‖ = Real.sqrt 6 * ‖f‖ := by
  have hs : eLpNorm f 2 (tripleBoseCoefficientMeasure b) =
      (6 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 (tripleCoefficientMeasure b) := by
    rw [tripleBoseMeasure_eq, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by simp), smul_eq_mul]
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_readBoseSpin b f), hs, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  change (6 : ℝ≥0∞).toReal ^ (1 / (2 : ℝ≥0∞)).toReal * ‖f‖ = Real.sqrt 6 * ‖f‖
  norm_num [Real.sqrt_eq_rpow]

private theorem boseNormalizedWave_screen (b : Bool) (f : TripleBodyScreenLp b) :
    ∀ᵐ z ∂tripleBoseCoefficientMeasure b, SpinScreened (tripleBodyMomentum b z.2)
      ((((Real.sqrt 6 : ℂ)⁻¹) • readBoseSpin b f.val : BoseSpinWave b) z).ofLp := by
  have hf : ∀ᵐ z ∂tripleBoseCoefficientMeasure b,
      SpinScreened (tripleBodyMomentum b z.2) (f.val z).ofLp := by
    rw [tripleBoseAE_eq]
    exact f.property
  filter_upwards [hf, ae_readBoseSpin b f.val,
    Lp.coeFn_smul ((Real.sqrt 6 : ℂ)⁻¹) (readBoseSpin b f.val)] with z hf hz ha
  rw [ha, Pi.smul_apply, hz, WithLp.ofLp_smul]
  intro l i
  exact screen_smul ((Real.sqrt 6 : ℂ)⁻¹) (hf l i)

private def boseNormalizedWave (b : Bool) (f : TripleBodyScreenLp b) : TripleBoseBodyLp b :=
  ⟨(Real.sqrt 6 : ℂ)⁻¹ • readBoseSpin b f.val, boseNormalizedWave_screen b f⟩

theorem ae_boseNormalizedWave (b : Bool) (f : TripleBodyScreenLp b) :
    ⇑(boseNormalizedWave b f).val =ᵐ[tripleBoseCoefficientMeasure b]
      fun z => (Real.sqrt 6 : ℂ)⁻¹ • f.val z := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt 6 : ℂ)⁻¹) (readBoseSpin b f.val),
    ae_readBoseSpin b f.val] with z h₁ h₂
  change (((Real.sqrt 6 : ℂ)⁻¹) • readBoseSpin b f.val : BoseSpinWave b) z = _
  rw [h₁, Pi.smul_apply, h₂]

/-- The six labelled copies require one factor `1 / √6` in the physical
body-coefficient waves. -/
def tripleBoseBodyNormalization (b : Bool) : TripleBodyScreenLp b →ₗᵢ[ℂ] TripleBoseBodyLp b where
  toFun := boseNormalizedWave b
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    have hfg := Lp.coeFn_add f.val g.val
    rw [← tripleBoseAE_eq b] at hfg
    filter_upwards [hfg, ae_boseNormalizedWave b (f + g), ae_boseNormalizedWave b f,
      ae_boseNormalizedWave b g, Lp.coeFn_add (boseNormalizedWave b f).val (boseNormalizedWave b g).val]
      with z hfg h₁ h₂ h₃ h₄
    change (boseNormalizedWave b (f + g)).val z =
      ((boseNormalizedWave b f).val + (boseNormalizedWave b g).val) z
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    change (Real.sqrt 6 : ℂ)⁻¹ • (f.val + g.val) z = _
    rw [hfg, Pi.add_apply, smul_add]
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    have haf := Lp.coeFn_smul a f.val
    rw [← tripleBoseAE_eq b] at haf
    filter_upwards [haf, ae_boseNormalizedWave b (a • f), ae_boseNormalizedWave b f,
      Lp.coeFn_smul a (boseNormalizedWave b f).val] with z haf h₁ h₂ h₃
    change (boseNormalizedWave b (a • f)).val z = (a • (boseNormalizedWave b f).val) z
    rw [h₁, h₃, Pi.smul_apply, h₂]
    change (Real.sqrt 6 : ℂ)⁻¹ • (a • f.val) z = _
    rw [haf, Pi.smul_apply, smul_comm ((Real.sqrt 6 : ℂ)⁻¹) a]
  norm_map' f := by
    change ‖((Real.sqrt 6 : ℂ)⁻¹) • readBoseSpin b f.val‖ = ‖f.val‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      norm_readBoseSpin, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne', one_mul]

theorem ae_tripleBoseBodyNormalization (b : Bool) (f : TripleBodyScreenLp b) :
    ⇑(tripleBoseBodyNormalization b f).val =ᵐ[tripleBoseCoefficientMeasure b]
      fun z => (Real.sqrt 6 : ℂ)⁻¹ • f.val z :=
  ae_boseNormalizedWave b f

end QG.Scalar.Scattering.AnnularFrame
