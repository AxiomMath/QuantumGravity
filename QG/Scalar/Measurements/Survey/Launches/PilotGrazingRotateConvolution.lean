import QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

/-! Orthogonal covariance of the componentwise reflected convolution. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Matrix ScalarModel QG.Scalar.Geometry QG.Scalar.Binding.PressureFillingGateCovariance
open scoped ComplexConjugate Convolution

set_option autoImplicit false
set_option maxHeartbeats 1000000

open private frameConvolution_weighted from QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution
open private rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

private theorem rotateConvolution_conj (U : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    conj (componentRotation U a b) = componentRotation U a b := by
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨r,s⟩ | b <;> simp [componentRotation]

private theorem rotateConvolution_congr (d : Component → Space3 → ℂ) {f g : Amp}
    (h : f =ᵐ[volume] g) :
    (fun k a => radialAngularProductSpectrum (d a) (fun p => conj (f (-p) a)) k) =
      fun k a => radialAngularProductSpectrum (d a) (fun p => conj (g (-p) a)) k := by
  funext k a
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have he : (fun p => conj (f (-p) a)) =ᵐ[volume] fun p => conj (g (-p) a) := by
    filter_upwards [hNeg.ae h] with p hp
    rw [hp]
  simp only [radialAngularProductSpectrum, convolution_congr _ EventuallyEq.rfl he]

theorem pilotGrazingRotateConvolution (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (d : Component → Space3 → ℂ) (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (hRad : ∀ a b, componentRotation U a b ≠ 0 → (fun k => d a (U k)) =ᵐ[volume] d b)
    {f : Amp} (hf : Amplitude f) :
    let K := fun (v : Amp) k a => radialAngularProductSpectrum (d a) (fun p => conj (v (-p) a)) k
    K (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (K f) := by
  intro K
  let u (b : Component) : Lp ℂ 2 (volume : Measure Space3) :=
    (hf.1 b).toLp (fun k => f k b)
  let g : Amp := fun k b => u b k
  have hFg : f =ᵐ[volume] g := by
    have hCoord (b : Component) : (fun k => f k b) =ᵐ[volume] fun k => g k b :=
      (MemLp.coeFn_toLp (hf.1 b)).symm
    filter_upwards [ae_all_iff.mpr hCoord] with k hk
    exact funext hk
  have hK {v w : Amp} (h : v =ᵐ[volume] w) : K v = K w := rotateConvolution_congr d h
  rw [hK (rotate_ae U hFg), hK hFg]
  have hInt (b : Component) :
      ∀ᵐ x ∂volume, Integrable (fun q => d b q * conj (g (-(x-q)) b)) := by
    simpa only [g, pow_zero, one_smul] using
      (frameConvolution_weighted (hd b).1 (Lp.stronglyMeasurable (u b)).measurable le_rfl 0
        (by simpa only [pow_zero, one_mul] using (hd b).2.norm)
        (by simpa only [pow_zero, one_smul] using Lp.memLp (u b))).1
  filter_upwards [U.symm.measurePreserving.quasiMeasurePreserving.ae (ae_all_iff.mpr hInt)]
    with k hk
  funext a
  let x := U.symm k
  let A := componentRotation U
  let z (b : Component) (q : Space3) := conj (g (-(x-q)) b)
  have hRotate (q : Space3) :
      conj (QG.Scalar.Laboratory.facePastRotateAmp U g (-(k-U q)) a) = ∑ b, A a b * z b q := by
    simp only [QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec, dotProduct, map_neg, map_sub,
      U.symm_apply_apply, map_sum, map_mul, rotateConvolution_conj, A, z, x]
  have hEntry (b : Component) :
      (fun q => d a (U q) * (A a b * z b q)) =ᵐ[volume] fun q => A a b * (d b q * z b q) := by
    by_cases h : A a b = 0
    · exact EventuallyEq.of_eq (by funext q; simp only [h, zero_mul, mul_zero])
    · filter_upwards [hRad a b h] with q hq
      rw [hq, mul_left_comm]
  have hIntegrand :
      (fun q => d a (U q) * conj (QG.Scalar.Laboratory.facePastRotateAmp U g (-(k-U q)) a)) =ᵐ[volume]
        fun q => ∑ b, A a b * (d b q * z b q) := by
    filter_upwards [ae_all_iff.mpr hEntry] with q hq
    rw [hRotate, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hq b
  change (radialAngularFactor : ℂ) * (∫ q, d a q * conj (QG.Scalar.Laboratory.facePastRotateAmp U g (-(k-q)) a)) =
    ∑ b, A a b * ((radialAngularFactor : ℂ) * ∫ q, d b q * z b q)
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun q => d a q * conj (QG.Scalar.Laboratory.facePastRotateAmp U g (-(k-q)) a))]
  rw [integral_congr_ae hIntegrand, integral_finsetSum _ (fun b _ => (hk b).const_mul (A a b)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, mul_left_comm]

end QG.Scalar.Measurements.Stations
