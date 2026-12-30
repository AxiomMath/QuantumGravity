import QG.Scalar.Fields.Operators.Centres
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! Exact frequency units for the true shear center of an opening. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem newton_drift_eq_correction {c : Constants} (A : Shear c) (u : Amp) :
    (A.form (shift u)).drift (-1 / c.hbar) = correction A u := by
  apply ext_inner_right ℝ
  intro v
  let b : realFrameSpace →L[ℝ] ℝ := (A.form (shift u)).L
  change ⟪(-(-1 / c.hbar)) • riesz b, v⟫_ℝ = _
  calc
    _ = (-(-1 / c.hbar)) * ⟪riesz b, v⟫_ℝ :=
      real_inner_smul_left (riesz b) v _
    _ = (-(-1 / c.hbar)) * b v := congrArg ((-(-1 / c.hbar)) * ·) (riesz_apply b v)
    _ = _ := by dsimp only [b]; rw [A.form_L, correction_inner]; ring

private theorem newton_normAmp_sq_integral (f : Amp) :
    normAmp f ^ 2 = ∫ k, sq f k := by
  have hp : (pairAmp f f).re = ∫ k, sq f k := by
    simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re]
  rw [normAmp, hp]
  exact Real.sq_sqrt (integral_nonneg fun k => Finset.sum_nonneg fun i _ => sq_nonneg (‖f k i‖))

/-- The physical frequency-square of the true shear center is the
normalized coherent square center multiplied by the squared length unit. -/
theorem newton_center_frequency_identity {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) (f : Amp) :
    normAmp (weightedAmp (centre A (L • dilate L f)) (ScalarModel.BH.frequency c)) ^ 2 =
      c.length ^ 2 * responseCoherentSquareCenter (responseLargeKickCenterLabel A hL f) := by
  let g := dilate L (L • f)
  let F := responseLargeKickCenterLabel A hL f
  let w := ScalarModel.BH.frequency c
  have hLinear (b : ℝ) (a : Amp) : dilate L (b • a) = b • dilate L a :=
    dilate_smul_amp L b a
  have hPhysical :
      L • dilate L (QG.Scalar.Integration.selectedCutCenter A L g) = centre A (L • dilate L f) := by
    rw [QG.Scalar.Integration.selectedCutCenter, hLinear, dilate_inverse hL,
      smul_smul, mul_inv_cancel₀ hL.ne', one_smul, QG.Scalar.Integration.cutWeylOrdinaryLabel]
    rw [show g = L • dilate L f from hLinear L f, newton_drift_eq_correction, centre]
  have hCenter : centre A (L • dilate L f) =ᵐ[volume] L • dilate L F := by
    have he := dilate_congr_amp hL (QG.Scalar.Integration.selectedCutCenter_ae_responseLargeKickCenter A hL f)
    rw [← hPhysical]
    exact he.mono fun _ hk => congrArg (fun z : Fibre => L • z) hk
  have hWeight : weightedAmp (L • dilate L F) w = dilate L (weightedAmp F w) := by
    funext k i
    have hNorm : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
    simp only [weightedAmp, w, ScalarModel.BH.frequency, dilate, Pi.smul_apply, Complex.real_smul,
      hNorm, Complex.ofReal_mul]
    ring
  have hWeighted : weightedAmp (centre A (L • dilate L f)) w =ᵐ[volume]
      weightedAmp (L • dilate L F) w :=
    hCenter.mono fun k hk => by simp only [weightedAmp, hk]
  have hSq (k : Space3) :
      sq (weightedAmp F w) k = c.length ^ 2 * (‖k‖ ^ 2 * sq F k) := by
    simp only [ScalarModel.sq, weightedAmp, w, ScalarModel.BH.frequency, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum, mul_assoc]
  change normAmp (weightedAmp (centre A (L • dilate L f)) w) ^ 2 =
    c.length ^ 2 * responseCoherentSquareCenter F
  rw [normAmp_congr hWeighted, hWeight]
  have hD : normAmp (dilate L (weightedAmp F w)) = normAmp (weightedAmp F w) := by
    simp only [normAmp, dilate_pair hL]
  rw [hD, newton_normAmp_sq_integral]
  simp_rw [hSq]
  rw [integral_const_mul, responseCoherentSquareCenter]

end QG.Scalar.Fields
