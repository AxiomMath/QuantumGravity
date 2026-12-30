import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceFilter

/-! Transport of the weighted label by physical dilation on the ambient L² space. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Records.OldRegister (legMultiply legMultiply_ae legMultiply_norm)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private def openingDilatedValue (l : ℝ) (u : RealFrameAmbient) (k : Space3) : RealFrameFibre :=
  l ^ (3/2 : ℝ) • u (l • k)

private theorem openingDilated_memLp {l : ℝ} (hl : 0 < l) (u : RealFrameAmbient) :
    MemLp (openingDilatedValue l u) 2 volume := by
  have h : MemLp u 2 (Measure.map (fun k : Space3 => l • k) volume) := by
    rw [Measure.map_addHaar_smul _ hl.ne']
    exact (Lp.memLp u).smul_measure ENNReal.ofReal_ne_top
  exact (h.comp_of_map (measurable_const_smul l).aemeasurable).const_smul (l ^ (3/2 : ℝ))

private def openingDilatedLp {l : ℝ} (hl : 0 < l) (u : RealFrameAmbient) : RealFrameAmbient :=
  (openingDilated_memLp hl u).toLp _

private theorem openingDilated_ae {l : ℝ} (hl : 0 < l) (u : RealFrameAmbient) :
    openingDilatedLp hl u =ᵐ[volume] openingDilatedValue l u :=
  (openingDilated_memLp hl u).coeFn_toLp

private theorem openingLp_norm_sq (u : RealFrameAmbient) : ‖u‖ ^ 2 = ∫ k, ‖u k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun k => (norm_sq_eq_re_inner (𝕜 := ℂ) (u k)).symm)

private def openingAmbientDilation {l : ℝ} (hl : 0 < l) :
    RealFrameAmbient →ₗᵢ[ℝ] RealFrameAmbient where
  toFun := openingDilatedLp hl
  map_add' u v := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hl.ne').ae
      (Lp.coeFn_add u v)
    filter_upwards [openingDilated_ae hl (u + v), openingDilated_ae hl u, openingDilated_ae hl v,
      Lp.coeFn_add (openingDilatedLp hl u) (openingDilatedLp hl v), h] with k h₁ h₂ h₃ h₄ h₅
    change openingDilatedLp hl (u + v) k = (openingDilatedLp hl u + openingDilatedLp hl v) k
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    simp only [openingDilatedValue, h₅, Pi.add_apply, smul_add]
  map_smul' a u := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hl.ne').ae
      (Lp.coeFn_smul a u)
    filter_upwards [openingDilated_ae hl (a • u), openingDilated_ae hl u,
      Lp.coeFn_smul a (openingDilatedLp hl u), h] with k h₁ h₂ h₃ h₄
    change openingDilatedLp hl (a • u) k = (a • openingDilatedLp hl u) k
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp only [openingDilatedValue, h₄, Pi.smul_apply, smul_comm a]
  norm_map' u := by
    change ‖openingDilatedLp hl u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [openingLp_norm_sq, openingLp_norm_sq]
    calc
      _ = ∫ k, ‖openingDilatedValue l u k‖ ^ 2 :=
        integral_congr_ae ((openingDilated_ae hl u).mono fun _ hk =>
          congrArg (fun z : RealFrameFibre => ‖z‖ ^ 2) hk)
      _ = _ := by
        have hPow : (l ^ (3/2 : ℝ)) ^ (2 : ℕ) = l ^ (3 : ℕ) := by
          rw [pow_two, ← Real.rpow_add hl, show (3/2 : ℝ) + 3/2 = 3 by norm_num]
          exact Real.rpow_natCast l 3
        simp only [openingDilatedValue, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
          mul_pow, hPow, integral_const_mul]
        rw [Measure.integral_comp_smul_of_nonneg volume (fun k => ‖u k‖ ^ 2) l (hR := hl.le),
          finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]

private theorem opening_labelWeight_le {l : ℝ} (hl : 1 ≤ l) (m : ℕ) (k : Space3) :
    labelWeight m k ≤ l ^ (3/4 : ℝ) * labelWeight m (l • k) := by
  have hp := zero_lt_one.trans_le hl
  have hNorm : ‖l • k‖ = l * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hp.le]
  have hCoeff : l ^ (3/4 : ℝ) * l ^ (-3/4 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]
    norm_num
  have hSing : 1 + ‖k‖ ^ (-3/4 : ℝ) ≤ l ^ (3/4 : ℝ) * (1 + (l * ‖k‖) ^ (-3/4 : ℝ)) := by
    rw [Real.mul_rpow hp.le (norm_nonneg _), mul_add, mul_one, ← mul_assoc, hCoeff, one_mul]
    exact add_le_add (Real.one_le_rpow hl (by norm_num)) le_rfl
  have hLin : 1 + ‖k‖ ≤ 1 + l * ‖k‖ :=
    add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg k) hl)
  have hPoly : (1 + ‖k‖)^m ≤ (1 + l * ‖k‖)^m :=
    pow_le_pow_left₀ (by positivity) hLin m
  simp only [labelWeight, hNorm]
  rw [mul_left_comm _ ((1 + l * ‖k‖)^m)]
  exact mul_le_mul hPoly hSing (by positivity) (by positivity)

/-- At fixed dilation, weighted labels are transported by a bounded real-linear
operator. The infrared factor costs at most the three-quarter power of the scale. -/
theorem broad_weight_dilate {l : ℝ} (hl : 1 ≤ l) (m : ℕ) :
    ∃ A : RealFrameAmbient →L[ℝ] RealFrameAmbient, ‖A‖ ≤ l ^ (3/4 : ℝ) ∧
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight m) f) →
        Amplitude (weightAmp (labelWeight m) (dilate l f)) ∧
        A (ampLp (weightAmp (labelWeight m) f)) = ampLp (weightAmp (labelWeight m) (dilate l f)) := by
  have hp := zero_lt_one.trans_le hl
  have hPos (k : Space3) : 0 < labelWeight m k := by unfold labelWeight; positivity
  let q (k : Space3) : ℝ := labelWeight m k / labelWeight m (l • k)
  have hq : Measurable q :=
    (LabelBounds.measurable_labelWeight m).div
      ((LabelBounds.measurable_labelWeight m).comp (measurable_const_smul l))
  have hqBound (k : Space3) : ‖(q k : ℂ)‖ ≤ l ^ (3/4 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hPos _).le (hPos _).le)]
    exact (div_le_iff₀ (hPos _)).mpr (opening_labelWeight_le hl m k)
  have hqLp : MemLp (fun k => (q k : ℂ)) ∞ volume :=
    memLp_top_of_bound hq.complex_ofReal.aestronglyMeasurable _ (ae_of_all _ hqBound)
  let D := openingAmbientDilation hp
  let A := (legMultiply (H := RealFrameFibre) hqLp).restrictScalars ℝ
  refine ⟨A.comp D.toContinuousLinearMap, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hp.le _)
    intro u
    change ‖legMultiply hqLp (D u)‖ ≤ _
    refine ((legMultiply hqLp).le_opNorm (D u)).trans ?_
    rw [D.norm_map]
    exact mul_le_mul_of_nonneg_right
      (legMultiply_norm hqLp (Real.rpow_nonneg hp.le _) hqBound) (norm_nonneg _)
  · intro f hf hfW
    let u := ampLp (weightAmp (labelWeight m) f)
    have hd := (response_dilated_label_weight_bound hl hf m hfW).1
    refine ⟨hd, ?_⟩
    apply frameRep_ext
    have hInput := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hp.ne').ae
      (frameRep_ampLp hfW)
    filter_upwards [legMultiply_ae hqLp (D u), openingDilated_ae hp u,
      hInput, frameRep_ampLp hd] with k hMul hD hIn hOut
    funext i
    change legMultiply hqLp (D u) k i = frameRep (ampLp (weightAmp (labelWeight m) (dilate l f))) k i
    rw [hMul, hOut]
    change ((q k : ℂ) • D u k) i = weightAmp (labelWeight m) (dilate l f) k i
    rw [show D u k = openingDilatedValue l u k from hD]
    simp only [openingDilatedValue, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, weightAmp]
    change (q k : ℂ) * ((l ^ (3/2 : ℝ) : ℝ) * frameRep u (l • k) i) = _
    rw [hIn]
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, q, Complex.ofReal_div, dilate]
    field_simp [Complex.ofReal_ne_zero.mpr (hPos (l • k)).ne']

end QG.Scalar.Dynamics.Radiation
