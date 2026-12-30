import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel
import QG.Scalar.Fields.Flight.Columns.FlightFrameFourier
import QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate SchwartzMap Convolution

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

open scoped BoundedContinuousFunction
open private frame_fourier_inv_conj_reflect from QG.Scalar.Fields.Flight.Columns.FlightFrameFourier

theorem flight_frame_physical_eq {p : Space3 →ᵇ ℝ} {d : Space3 → ℂ}
    (hd : Measurable d) (hi : Integrable d)
    (h : ∀ x, x ≠ 0 → radialAngularInverse d x = (p x : ℂ))
    {C : FourierLp →L[ℝ] FourierLp}
    (hC : ∀ u : FourierLp, ∀ᵐ x ∂volume,
      (𝓕⁻ (C u)) x = (p ((2*Real.pi) • x) : ℂ) * conj ((𝓕⁻ u) x)) :
    ∀ u : FourierLp, ⇑(C u) =ᵐ[volume] radialAngularProductSpectrum d (fun k => conj (u (-k))) := by

  obtain ⟨L, hL, _, _⟩ := flight_frame_convolution hd hi
  have hScale : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hScale _).ne'
  have hEq (u : FourierLp) : C u = L u := by
    apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => C v = L v) u
    · exact isClosed_eq C.continuous L.continuous
    intro f
    let v : FourierLp := f.toLp 2 volume
    change C v = L v
    let g (k : Space3) := conj (v (-k))
    let P := radialAngularProductSpectrum d g
    have hv : Integrable (⇑v) := f.integrable.congr (f.coeFn_toLp 2 volume).symm
    have hg : Integrable g :=
      (Measure.measurePreserving_neg (volume : Measure Space3)).integrable_comp_of_integrable
        (Complex.conjCLE.integrable_comp_iff.mpr hv)
    have hP : Integrable P :=
      (hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).const_mul (radialAngularFactor : ℂ)
    have hLP : ⇑(L v) =ᵐ[volume] P := hL v
    have hLF := QG.Geometry.fourierInv_ae_eq_Lp (hP.congr hLP.symm) (Lp.memLp (L v))
    have hvF := QG.Geometry.fourierInv_ae_eq_Lp hv (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hLF hvF
    apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
    change (𝓕⁻ (C v) : FourierLp) = 𝓕⁻ (L v)
    apply Lp.ext
    filter_upwards [hC v, hLF, hvF, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
      with x hCx hLx hvx hx
    rw [hCx, ← hLx, ← hvx, Real.fourierInv_congr_ae hLP x]
    have hScaled : (2 * Real.pi) • x ≠ 0 := smul_ne_zero hScale.ne' hx
    have hUndo : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • x) = x :=
      inv_smul_smul₀ hScale.ne' x
    have hProduct := radialAngularInverse_product hi hg ((2 * Real.pi) • x)
    rw [h _ hScaled] at hProduct
    simp only [radialAngularInverse, hUndo] at hProduct
    have hReflect : 𝓕⁻ g x = conj (𝓕⁻ (⇑v : Space3 → ℂ) x) :=
      frame_fourier_inv_conj_reflect _ x
    apply mul_left_cancel₀ hFactor
    rw [hProduct, hReflect]
    ring
  intro u
  rw [hEq u]
  exact hL u

end QG.Scalar.Fields
