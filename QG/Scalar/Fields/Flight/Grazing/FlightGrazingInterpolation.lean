import QG.Scalar.Geometry.Flow.AmplitudeDerivative
import QG.Scalar.Geometry.Flow.AmplitudeAdjoint
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

/-! Interpolation between the reciprocal momentum weights of the grazing error. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet (amplitude_velocity amplitude_norm_of_X vectorField_X0)
open private toAmp_complex_smul from QG.Scalar.Geometry.Flow.AmplitudeAdjoint
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private amplitude_ae normAmp_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The grazing error is controlled by its reciprocal physical and energy weights. -/
theorem flight_grazing_interpolation (c : Constants) {κ : ℝ} (hκ : 0 < κ)
    {g u : Amp} (hg : X 2 g) (hu : Amplitude u)
    (hu₀ : Amplitude (toAmp c u)) (hu₁ : Amplitude (toEnergy c u)) :
    let e := ((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField g) - u
    Amplitude e ∧
    normAmp e ^ 2 ≤
      ((κ*c.hbar)⁻¹ * normAmp (g - (Complex.I * ↑(κ*c.hbar)) • toAmp c u)) *
      (κ⁻¹ * normAmp (vectorField g) + normAmp (toEnergy c u)) := by
  intro e
  let K := κ*c.hbar
  have hK : 0 < K := mul_pos hκ c.quantum
  let r : ℂ := (-Complex.I) * (K : ℂ)⁻¹
  let f := g - (Complex.I * (K : ℂ)) • toAmp c u
  have hV : Amplitude (vectorField g) := X_zero_iff.mp (vectorField_X0 hg)
  have he : Amplitude e :=
    amplitude_sub (amplitude_smul _ (amplitude_velocity c hg)) hu
  refine ⟨he, ?_⟩
  have hDouble : toAmp c (toAmp c (vectorField g)) =ᵐ[volume]
      ((-Complex.I) * (c.hbar : ℂ)⁻¹) • g := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let q := Real.sqrt (c.hbar * ‖k‖)
    have hKn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have hSq : (q : ℂ)^2 = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k))
    have hCancel : ((q : ℂ)⁻¹)^2 * (‖k‖ : ℂ) = (c.hbar : ℂ)⁻¹ := by
      rw [inv_pow, hSq, mul_inv_rev, mul_comm (‖k‖ : ℂ)⁻¹ (c.hbar : ℂ)⁻¹,
        mul_assoc, inv_mul_cancel₀ hKn, mul_one]
    funext i
    change (q⁻¹ : ℝ) • ((q⁻¹ : ℝ) • (-Complex.I * (‖k‖ : ℂ) * g k i)) =
      (-Complex.I * (c.hbar : ℂ)⁻¹) * g k i
    simp only [Complex.real_smul, Complex.ofReal_inv]
    calc
      _ = (-Complex.I * (((q : ℂ)⁻¹)^2 * (‖k‖ : ℂ))) * g k i := by ring
      _ = _ := by rw [hCancel]
  have hLow : toAmp c e =ᵐ[volume] r • f := by
    have hScale : ((κ⁻¹ : ℝ) : ℂ) * (-Complex.I * (c.hbar : ℂ)⁻¹) = r := by
      dsimp only [r]
      rw [Complex.ofReal_inv, show (K : ℂ) = (κ : ℂ) * (c.hbar : ℂ) from Complex.ofReal_mul _ _,
        mul_inv_rev]
      ring
    have hRotate : r * (Complex.I * (K : ℂ)) = 1 := by
      have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
      calc
        _ = -Complex.I ^ 2 * ((K : ℂ)⁻¹ * (K : ℂ)) := by dsimp only [r]; ring
        _ = 1 := by rw [Complex.I_sq, neg_neg, inv_mul_cancel₀ hKc, mul_one]
    dsimp only [e]
    rw [toAmp_sub_eq, toAmp_complex_smul]
    refine (hDouble.const_smul _ |>.sub EventuallyEq.rfl).trans (EventuallyEq.of_eq ?_)
    dsimp only [f]
    rw [smul_sub, smul_smul, hScale, smul_smul, hRotate, one_smul]
  have hHigh : toEnergy c e =ᵐ[volume] ((κ⁻¹ : ℝ) : ℂ) • vectorField g - toEnergy c u := by
    filter_upwards [toEnergy_toAmp c (vectorField g)] with k hk
    let q := Real.sqrt (c.hbar * ‖k‖)
    change q • toAmp c (vectorField g) k = vectorField g k at hk
    change q • (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField g) k - u k) =
      ((κ⁻¹ : ℝ) : ℂ) • vectorField g k - q • u k
    rw [smul_sub, smul_comm q ((κ⁻¹ : ℝ) : ℂ), hk]
  have hf : Amplitude f :=
    amplitude_sub (amplitude_norm_of_X hg).1 (amplitude_smul _ hu₀)
  have hLowAmp : Amplitude (toAmp c e) := amplitude_ae (amplitude_smul r hf) hLow.symm
  have hVScaled := amplitude_smul ((κ⁻¹ : ℝ) : ℂ) hV
  have hHighRhs := amplitude_sub hVScaled hu₁
  have hHighAmp : Amplitude (toEnergy c e) := amplitude_ae hHighRhs hHigh.symm
  have hLowNorm : normAmp (toAmp c e) = K⁻¹ * normAmp f := by
    rw [normAmp_ae hLow, ← ampLp_norm (amplitude_smul r hf), ampLp_smul r hf,
      norm_smul, ampLp_norm hf]
    dsimp only [r]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
  have hHighNorm : normAmp (toEnergy c e) ≤ κ⁻¹ * normAmp (vectorField g) + normAmp (toEnergy c u) := by
    rw [normAmp_ae hHigh, ← ampLp_norm hHighRhs, ampLp_sub hVScaled hu₁, ampLp_smul _ hV]
    calc
      _ ≤ ‖((κ⁻¹ : ℝ) : ℂ) • ampLp (vectorField g)‖ + ‖ampLp (toEnergy c u)‖ :=
        norm_sub_le _ _
      _ = _ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
          ampLp_norm hV, ampLp_norm hu₁]
  have hPair : pairAmp (toAmp c e) (toEnergy c e) = pairAmp e e := by
    rw [← pair_toEnergy_left, realFrame_pair_congr (toEnergy_toAmp c e) EventuallyEq.rfl]
  change normAmp e ^ 2 ≤ (K⁻¹ * normAmp f) *
    (κ⁻¹ * normAmp (vectorField g) + normAmp (toEnergy c u))
  calc
    _ = (pairAmp e e).re := by rw [pair_norm_sq he, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (pairAmp (toAmp c e) (toEnergy c e)).re := congrArg Complex.re hPair.symm
    _ ≤ ‖pairAmp (toAmp c e) (toEnergy c e)‖ := Complex.re_le_norm _
    _ ≤ normAmp (toAmp c e) * normAmp (toEnergy c e) := pair_bound hLowAmp hHighAmp
    _ ≤ _ := by
      rw [hLowNorm]
      exact mul_le_mul_of_nonneg_left hHighNorm
        (mul_nonneg (inv_nonneg.mpr hK.le) (Real.sqrt_nonneg _))

end QG.Scalar.Fields
