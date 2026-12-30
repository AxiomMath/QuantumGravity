import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameMateOperator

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

local notation "Op" => FourierLp →L[ℂ] FourierLp

open scoped RealInnerProductSpace

private theorem frame_carrier_fourierInv_translate (u : Space3 → ℂ) (q x : Space3) :
    𝓕⁻ (fun k => u (k - q)) x = (𝐞 ⟪q, x⟫ : ℂ) * 𝓕⁻ u x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  calc
    _ = ∫ k : Space3, 𝐞 ⟪k + q, x⟫ • u k := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (μ := volume)
          (fun k : Space3 => 𝐞 ⟪k, x⟫ • u (k - q)) q).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun k => by
        simp only [inner_add_left, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul, smul_eq_mul]
        rw [mul_assoc, mul_left_comm]

theorem flight_frame_carrier :
    ∃ T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp,
      (∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q)) ∧
      ∀ {f : Space3 → ℂ}, Measurable f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
        ∀ q u, T q (flightFramePositionOp f u) = flightFramePositionOp f (T q u) := by
  let hTranslate (q : Space3) : MeasurePreserving (fun k : Space3 => k - q) volume volume :=
    measurePreserving_sub_right volume q
  let T (q : Space3) : FourierLp →ₗᵢ[ℂ] FourierLp :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (hTranslate q)
  have hT (q : Space3) (u : FourierLp) : ⇑(T q u) =ᵐ[volume] fun k => u (k - q) :=
    Lp.coeFn_compMeasurePreserving u (hTranslate q)
  let U := Lp.fourierTransformₗᵢ Space3 ℂ
  let backward : Op := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let phase (q x : Space3) : ℂ := (𝐞 ⟪q, x⟫ : ℂ)
  let C (q : Space3) : Op := flightFrameMomentumOp (phase q)
  have hPhase (q : Space3) : Measurable (phase q) :=
    (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).measurable
  have hRep (q : Space3) (u : FourierLp) : ⇑(C q u) =ᵐ[volume] fun x => phase q x * u x :=
    (flight_frame_momentum_op (hPhase q) (M := 1) (fun x => (Circle.norm_coe (𝐞 ⟪q, x⟫)).le)).2 u
  have hIntertwine (q : Space3) (u : FourierLp) : backward (T q u) = C q (backward u) := by
    apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun v => backward (T q v) = C q (backward v)) u
    · exact isClosed_eq (backward.comp (T q).toContinuousLinearMap).continuous
        ((C q).comp backward).continuous
    intro f
    let v : FourierLp := f.toLp 2 volume
    change backward (T q v) = C q (backward v)
    have hv : Integrable (⇑v) := f.integrable.congr (f.coeFn_toLp 2 volume).symm
    have hShift : Integrable (fun k => v (k - q)) := (hTranslate q).integrable_comp_of_integrable hv
    have hTv : Integrable (⇑(T q v)) := hShift.congr (hT q v).symm
    have hvF := QG.Geometry.fourierInv_ae_eq_Lp hv (Lp.memLp v)
    have hTF := QG.Geometry.fourierInv_ae_eq_Lp hTv (Lp.memLp (T q v))
    rw [Lp.toLp_coeFn] at hvF hTF
    apply Lp.ext
    filter_upwards [hvF, hTF, hRep q (𝓕⁻ v)] with x hvx hTx hCx
    change (𝓕⁻ (T q v)) x = (C q (𝓕⁻ v)) x
    rw [← hTx, hCx, ← hvx, Real.fourierInv_congr_ae (hT q v) x]
    exact frame_carrier_fourierInv_translate (⇑v) q x
  refine ⟨T, hT, ?_⟩
  intro f hf M h q u
  apply U.symm.injective
  change backward (T q (flightFramePositionOp f u)) = backward (flightFramePositionOp f (T q u))
  rw [hIntertwine]
  have hPos := (flight_frame_position_op hf h).2
  apply Lp.ext
  filter_upwards [hRep q (backward (flightFramePositionOp f u)), hPos u,
    hPos (T q u), hRep q (backward u)] with x hC hPu hPT hCu
  change backward (flightFramePositionOp f u) x =
    f ((2 * Real.pi) • x) * backward u x at hPu
  change backward (flightFramePositionOp f (T q u)) x =
    f ((2 * Real.pi) • x) * backward (T q u) x at hPT
  rw [hC, hPu, hPT, hIntertwine q u, hCu, mul_left_comm]

end QG.Scalar.Fields
