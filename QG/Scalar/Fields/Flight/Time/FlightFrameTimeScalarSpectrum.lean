import QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum
import QG.Scalar.Geometry.Radial.Evolution.RadialContinuation

/-! The scalar time variation has an angular spectrum with eleven integrable moments. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private frameSpectrumWeight frameSpectrumWeight_memLp frameSpectrum_reality
  from QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum
open private radial_angularInverse_of_reality from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct
open private scalarDerivative_tendsto_cobounded from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_time_scalar_spectrum :
    ∃ C ≥ (0:ℝ), ∀ (u : ScalarCompletion 2) (f : Function3), ContDiff ℝ ∞ f →
    (∀ x, scalarDerivativeBCF [] (by simp) u x = f x) →
    (∀ i : Axis, SpatialLpJets 2 13 (partialD f i)) →
    ∀ {B : ℝ}, 0 ≤ B →
    (∀ i : Axis, ∀ a : List Axis, a.length ≤ 13 →
      lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ B) →
    ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (∀ x, radialAngularInverse d x = (f x : ℂ)) ∧
      (∀ i, derivWeight i d =ᵐ[volume]
        ⇑(angularFourierL2 (scalarDerivativeL2 [i] (by simp) (by simp) u))) ∧
      Integrable (fun k => (1+‖k‖)^11 * ‖d k‖) ∧
      (∫ k, (1+‖k‖)^11 * ‖d k‖) ≤ C * B := by
  let K : ℝ := (Fintype.card Axis : ℝ) *
    (2^13 * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^13)))
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨lpNorm frameSpectrumWeight 2 volume * K, mul_nonneg lpNorm_nonneg hK, ?_⟩
  intro u f hf hPoint H B _ hBound
  have hRep : ⇑(scalarDerivativeBCF [] (by simp) u) = f := funext hPoint
  have hEnd : Tendsto f (Bornology.cobounded Space3) (𝓝 0) :=
    hRep ▸ scalarDerivative_tendsto_cobounded [] (by simp) u
  obtain ⟨d, hd, hdInt, _, hPhys, hGrad⟩ :=
    radial_homogeneous_spectrum (hf.of_le (by simp)) hEnd
      (fun i => (H i).lower (by decide : 2 ≤ 13))
  have hGrad' (i : Axis) : derivWeight i d =ᵐ[volume] slotFourier (partialD f i) (H i).value :=
    hGrad i
  have hReal := frameSpectrum_reality (fun i => (H i).lower (by decide : 10 ≤ 13)) hGrad'
  have hScalarGrad (i : Axis) : derivWeight i d =ᵐ[volume]
      ⇑(angularFourierL2 (scalarDerivativeL2 [i] (by simp) (by simp) u)) := by
    have hPartial : partialD f i = ⇑(scalarDerivativeBCF [i] (by simp) u) := by
      rw [← hRep, scalarDerivativeBCF_partialD]
    have hSlot :
        (H i).value.toLp (partialD f i) = scalarDerivativeL2 [i] (by simp) (by simp) u := by
      apply Lp.ext
      exact ((H i).value.coeFn_toLp.trans (EventuallyEq.of_eq hPartial)).trans
        (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) u)
    simpa only [slotFourier, hSlot] using hGrad' i
  refine ⟨d, hd, hdInt, fun x => (radial_angularInverse_of_reality hReal x).trans
    (congrArg Complex.ofReal (congrFun hPhys x).symm), hScalarGrad, ?_⟩
  let p (k : Space3) := (1 + ‖k‖^2) * ((1 + ‖k‖)^11 * (‖k‖ * ‖d k‖))
  let q (k : Space3) := (1 + ‖k‖)^11 * ‖d k‖
  have hp : MemLp p 2 volume ∧ lpNorm p 2 volume ≤ K * B :=
    radial_homogeneous_spectrum_price (m := 11) hd H hBound hGrad'
  have hEq : q =ᵐ[volume] frameSpectrumWeight • p := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let r := ‖k‖ * (1 + ‖k‖ ^ 2)
    have hr : r ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hk) (by positivity)
    calc
      q k = r⁻¹ * (r * q k) := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      _ = (frameSpectrumWeight • p) k := by
        change r⁻¹ * (r * q k) = r⁻¹ * p k
        dsimp only [r, p, q]
        ring
  have hq : MemLp q 1 volume := (frameSpectrumWeight_memLp.smul hp.1).ae_eq hEq.symm
  have hHolder : lpNorm q 1 volume ≤ lpNorm frameSpectrumWeight 2 volume * lpNorm p 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul,
      eLpNorm_congr_ae hEq]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top frameSpectrumWeight_memLp.eLpNorm_ne_top
      hp.1.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm frameSpectrumWeight_memLp.aestronglyMeasurable
        hp.1.aestronglyMeasurable)
  have hIntegral : lpNorm q 1 volume = ∫ k, q k := by
    rw [lpNorm_one_eq_integral_norm hq.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun k => Real.norm_of_nonneg (by dsimp only [q]; positivity))
  refine ⟨memLp_one_iff_integrable.mp hq, ?_⟩
  change (∫ k, q k) ≤ (lpNorm frameSpectrumWeight 2 volume * K) * B
  rw [← hIntegral, mul_assoc]
  exact hHolder.trans (mul_le_mul_of_nonneg_left hp.2 lpNorm_nonneg)

end QG.Scalar.Fields
