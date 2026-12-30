import QG.Scalar.Fields.Flight.Columns.FlightFrameFourier
import QG.Scalar.Geometry.Dirichlet.Plancherel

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

open scoped FourierTransform ComplexConjugate

open private frame_fourier_inv_conj_reflect from QG.Scalar.Fields.Flight.Columns.FlightFrameFourier

theorem flight_frame_mate_operator :
    ∃ J : FourierLp →L[ℝ] FourierLp,
      (∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k))) ∧
      (∀ u : FourierLp, ∀ᵐ x ∂volume, (𝓕⁻ (J u)) x = conj ((𝓕⁻ u) x)) ∧
      (∀ a : ℂ, ∀ u : FourierLp, J (a • u) = conj a • J u) ∧
      (∀ u, J (J u) = u) ∧ ∀ u, ‖J u‖ = ‖u‖ := by
  let hNeg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  let N : FourierLp →ₗᵢ[ℝ] FourierLp := Lp.compMeasurePreservingₗᵢ ℝ _ hNeg
  let conjMap : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let C : FourierLp →L[ℝ] FourierLp := conjMap.compLpL 2 volume
  let J : FourierLp →L[ℝ] FourierLp := C ∘L N.toContinuousLinearMap
  have hJ (u : FourierLp) : ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)) := by
    have hN : ⇑(N u) =ᵐ[volume] fun k => u (-k) := Lp.coeFn_compMeasurePreserving u hNeg
    exact (conjMap.coeFn_compLpL (N u)).trans (hN.mono fun _ h => congrArg conj h)
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  let backward : FourierLp →L[ℝ] FourierLp :=
    F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hIntertwine (u : FourierLp) : backward (J u) = C (backward u) := by
    apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => backward (J v) = C (backward v)) u
    · exact isClosed_eq (backward.comp J).continuous (C.comp backward).continuous
    intro f
    let v : FourierLp := f.toLp 2 volume
    change backward (J v) = C (backward v)
    have hv : Integrable (⇑v) := f.integrable.congr (f.coeFn_toLp 2 volume).symm
    have hReflected : Integrable (fun k => conj (v (-k))) :=
      hNeg.integrable_comp_of_integrable (Complex.conjCLE.integrable_comp_iff.mpr hv)
    have hJv : Integrable (⇑(J v)) := hReflected.congr (hJ v).symm
    have hvF := QG.Geometry.fourierInv_ae_eq_Lp hv (Lp.memLp v)
    have hJF := QG.Geometry.fourierInv_ae_eq_Lp hJv (Lp.memLp (J v))
    rw [Lp.toLp_coeFn] at hvF hJF
    apply Lp.ext
    filter_upwards [hvF, hJF, conjMap.coeFn_compLpL (𝓕⁻ v)] with x hx hJx hConj
    change (𝓕⁻ (J v)) x = (conjMap.compLpL 2 volume (𝓕⁻ v)) x
    rw [← hJx, hConj]
    change 𝓕⁻ (⇑(J v)) x = conj ((𝓕⁻ v : FourierLp) x)
    rw [← hx, Real.fourierInv_congr_ae (hJ v) x]
    exact frame_fourier_inv_conj_reflect (⇑v) x
  refine ⟨J, hJ, ?_, ?_, ?_, ?_⟩
  · intro u
    change ⇑(backward (J u)) =ᵐ[volume] fun x => conj ((𝓕⁻ u) x)
    rw [hIntertwine u]
    exact conjMap.coeFn_compLpL (backward u)
  · intro a u
    apply Lp.ext
    filter_upwards [hJ (a • u), hJ u, Lp.coeFn_smul (conj a) (J u),
      hNeg.quasiMeasurePreserving.ae (Lp.coeFn_smul a u)] with k h₁ h₂ h₃ h₄
    rw [h₁, h₃]
    change conj ((a • u) (-k)) = conj a * J u k
    change (a • u) (-k) = a * u (-k) at h₄
    rw [h₄, h₂, map_mul]
  · intro u
    apply Lp.ext
    filter_upwards [hJ (J u), hNeg.quasiMeasurePreserving.ae (hJ u)] with k h₁ h₂
    change J u (-k) = conj (u (-(-k))) at h₂
    rw [h₁, h₂, neg_neg, starRingEnd_self_apply]
  · intro u
    have hNorm : (fun k => ‖J u k‖) =ᵐ[volume] fun k => ‖N u k‖ := by
      filter_upwards [conjMap.coeFn_compLpL (N u)] with k hk
      change J u k = conj (N u k) at hk
      rw [hk, Complex.norm_conj]
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le hNorm.le)
      (Lp.norm_le_norm_of_ae_le hNorm.symm.le)).trans (N.norm_map u)

end QG.Scalar.Fields
