import QG.Scalar.Fields.Flight.Columns.FlightFrameMateOperator
import QG.Scalar.Fields.Flight.Screen.FlightFrameSpatialProduct
import QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution
import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform

theorem flight_frame_position_spectrum {c : ℂ} {d : Space3 → ℂ}
    (hd : Measurable d) (hi : Integrable d) {P : FourierLp →L[ℂ] FourierLp}
    (hP : ∀ u : FourierLp, ∀ᵐ x ∂volume, (𝓕⁻ (P u)) x =
      (c + radialAngularInverse d ((2*Real.pi) • x)) * (𝓕⁻ u) x) :
    ∀ u : FourierLp, ⇑(P u) =ᵐ[volume] flightFrameSpatialProduct c d (⇑u) := by
  obtain ⟨C, hC, _, _⟩ := flight_frame_convolution hd hi
  obtain ⟨J,hJ,_,_,hSquare,_⟩ := flight_frame_mate_operator
  have hJJ (v : FourierLp) : (fun k => star ((J v) (-k))) =ᵐ[volume] ⇑v := by
    have h := (hJ (J v)).symm
    rw [hSquare] at h
    exact h
  have hConv (v : FourierLp) : ⇑(C (J v)) =ᵐ[volume] radialAngularProductSpectrum d (⇑v) :=
    (hC (J v)).trans (.of_forall fun k => by
      have he : (d ⋆[ContinuousLinearMap.mul ℂ ℂ] fun q => star ((J v) (-q))) =
          d ⋆[ContinuousLinearMap.mul ℂ ℂ] (⇑v) :=
        convolution_congr _ EventuallyEq.rfl (hJJ v)
      exact congrArg (fun g : Space3 → ℂ => (radialAngularFactor : ℂ) * g k) he)
  let S (v : FourierLp) := c • v + C (J v)
  have hS (v : FourierLp) : ⇑(S v) =ᵐ[volume] flightFrameSpatialProduct c d (⇑v) := by
    filter_upwards [hConv v, Lp.coeFn_add (c • v) (C (J v)), Lp.coeFn_smul c v] with
      k hProd hAdd hSmul
    change (S v) k = (c • v) k + (C (J v)) k at hAdd
    change (c • v) k = c * v k at hSmul
    rw [hAdd, hSmul, hProd, flightFrameSpatialProduct]
  have hCont : Continuous S := (continuous_id.const_smul c).add (C.continuous.comp J.continuous)
  have hScale : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hScale _).ne'
  have hEq (u : FourierLp) : P u = S u := by
    apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => P v = S v) u
    · exact isClosed_eq P.continuous hCont
    intro f
    let v : FourierLp := f.toLp 2 volume
    change P v = S v
    have hv : Integrable (⇑v) := f.integrable.congr (f.coeFn_toLp 2 volume).symm
    obtain ⟨hInt, hInv⟩ := flight_frame_spatial_product c hi hv
    have hSF := QG.Geometry.fourierInv_ae_eq_Lp (hInt.congr (hS v).symm) (Lp.memLp (S v))
    have hvF := QG.Geometry.fourierInv_ae_eq_Lp hv (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hSF hvF
    apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
    change (𝓕⁻ (P v) : FourierLp) = 𝓕⁻ (S v)
    apply Lp.ext
    filter_upwards [hP v, hSF, hvF] with x hPx hSx hvx
    rw [hPx, ← hSx, ← hvx, Real.fourierInv_congr_ae (hS v) x]
    have hInvx := hInv ((2 * Real.pi) • x)
    simp only [radialAngularInverse, inv_smul_smul₀ hScale.ne'] at hInvx
    apply mul_left_cancel₀ hFactor
    rw [hInvx]
    simp only [radialAngularInverse, inv_smul_smul₀ hScale.ne']
    ring
  intro u
  rw [hEq u]
  exact hS u

end QG.Scalar.Fields
