import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateSlots
import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrier

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

private def rotateSchwartz (R : Rot) : 𝓢(Space3,ℂ) →L[ℂ] 𝓢(Space3,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv

private theorem rotateLp_toLp (R : Rot) (u : 𝓢(Space3,ℂ)) :
    flightFrameRotateLp R (u.toLp 2 volume) = (rotateSchwartz R u).toLp 2 volume := by
  apply Lp.ext
  have hBack : ∀ᵐ k ∂volume, u.toLp 2 volume (R.symm k) = u (R.symm k) :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae (u.coeFn_toLp 2 volume)
  filter_upwards [flight_frame_rotate_lp R (u.toLp 2 volume), hBack,
    (rotateSchwartz R u).coeFn_toLp 2 volume] with k hRotate hBack hRep
  exact hRotate.trans (hBack.trans hRep.symm)

theorem flight_frame_rotate_schwartz (R : Rot) (u : 𝓢(Space3,ℂ)) :
    ∃ v : 𝓢(Space3,ℂ), flightFrameRotateLp R (u.toLp 2 volume) = v.toLp 2 volume := by
  exact ⟨rotateSchwartz R u, rotateLp_toLp R u⟩

theorem flight_frame_rotate_carrier {T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp}
    (hT : ∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q))
    (R : Rot) (q : Space3) (u : FourierLp) :
    flightFrameRotateLp R (T q u) = T (R q) (flightFrameRotateLp R u) := by
  apply Lp.ext
  have hPull : ∀ᵐ k ∂volume, T q u (R.symm k) = u (R.symm k - q) :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae (hT q u)
  have hShift : ∀ᵐ k ∂volume, flightFrameRotateLp R u (k - R q) = u (R.symm (k - R q)) :=
    (measurePreserving_sub_right volume (R q)).quasiMeasurePreserving.ae
      (flight_frame_rotate_lp R u)
  filter_upwards [flight_frame_rotate_lp R (T q u), hT (R q) (flightFrameRotateLp R u),
    hPull, hShift] with k hLeft hRight hPull hShift
  rw [hLeft, hRight, hPull, hShift, map_sub, R.symm_apply_apply]

private theorem fourierInv_rotateLp (R : Rot) (u : FourierLp) :
    (𝓕⁻ (flightFrameRotateLp R u) : FourierLp) = flightFrameRotateLp R (𝓕⁻ u) := by
  let backward : FourierLp →L[ℂ] FourierLp :=
    (Lp.fourierTransformₗᵢ Space3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).induction_on
    (p := fun v => backward (flightFrameRotateLp R v) = flightFrameRotateLp R (backward v)) u
  · exact isClosed_eq (backward.comp (flightFrameRotateLp R).toContinuousLinearMap).continuous
      ((flightFrameRotateLp R).toContinuousLinearMap.comp backward).continuous
  intro f
  change (𝓕⁻ (flightFrameRotateLp R (f.toLp 2 volume)) : FourierLp) =
    flightFrameRotateLp R (𝓕⁻ (f.toLp 2 volume))
  rw [rotateLp_toLp, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq, rotateLp_toLp]
  apply congrArg (fun g : 𝓢(Space3,ℂ) => g.toLp 2 volume)
  apply SchwartzMap.ext
  intro x
  calc
    (𝓕⁻ (rotateSchwartz R f)) x = 𝓕⁻ ((f : Space3 → ℂ) ∘ R.symm) x :=
      congrFun (SchwartzMap.fourierInv_coe _) x
    _ = (𝓕⁻ (f : Space3 → ℂ)) (R.symm x) :=
      Real.fourierInv_comp_linearIsometry R.symm _ x
    _ = rotateSchwartz R (𝓕⁻ f) x :=
      (congrFun (SchwartzMap.fourierInv_coe f) (R.symm x)).symm

theorem flight_frame_rotate_position (R : Rot) {f : Space3 → ℂ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (u : FourierLp) :
    flightFramePositionOp f (flightFrameRotateLp R u) =
      flightFrameRotateLp R (flightFramePositionOp (f ∘ R) u) := by
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
  change (𝓕⁻ (flightFramePositionOp f (flightFrameRotateLp R u)) : FourierLp) =
    𝓕⁻ (flightFrameRotateLp R (flightFramePositionOp (f ∘ R) u))
  rw [fourierInv_rotateLp]
  have hPos := (flight_frame_position_op hf hM).2 (flightFrameRotateLp R u)
  have hPosBack : ∀ᵐ x ∂volume,
      (𝓕⁻ (flightFramePositionOp (f ∘ R) u)) (R.symm x) =
        (f ∘ R) ((2 * Real.pi) • R.symm x) * (𝓕⁻ u) (R.symm x) :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae
      ((flight_frame_position_op (hf.comp R.continuous.measurable) (fun x => hM (R x))).2 u)
  apply Lp.ext
  filter_upwards [hPos, hPosBack, flight_frame_rotate_lp R (𝓕⁻ u),
    flight_frame_rotate_lp R (𝓕⁻ (flightFramePositionOp (f ∘ R) u))]
    with x hPos hPosBack hRotate hRotatePos
  rw [hPos, hRotatePos, hPosBack, fourierInv_rotateLp, hRotate, Function.comp_apply,
    map_smul, R.apply_symm_apply]

end QG.Scalar.Fields
