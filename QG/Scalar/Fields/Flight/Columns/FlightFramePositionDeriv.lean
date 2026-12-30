import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfinityDerivative
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem FlightFrameAtInfinity.position_deriv {f : E → Function3} {c : ℝ}
    (hf : FlightFrameAtInfinity I f c) (hI : IsOpen I) {t : E} (ht : t ∈ I) (v : E) :
    let A := fun q => flightFramePositionOp (fun x => (f q x : ℂ))
    ContDiffAt ℝ ∞ A t ∧
    fderiv ℝ A t v =
      flightFramePositionOp (fun x => (fderiv ℝ (fun z => f z x) t v : ℂ)) := by
  dsimp only
  let B := BoundedContinuousFunction Space3 ℝ
  let op (u : B) : Op := flightFramePositionOp fun x => (u x : ℂ)
  have hMeas (u : B) : Measurable (fun x : Space3 => (u x : ℂ)) :=
    (Complex.continuous_ofReal.comp u.continuous).measurable
  have hNorm (u : B) (x : Space3) : ‖(u x : ℂ)‖ ≤ ‖u‖ := by
    simpa only [Complex.norm_real] using u.norm_coe_le_norm x
  have hAdd (u w : B) : op (u + w) = op u + op w := by
    change flightFramePositionOp (fun x => ((u x + w x : ℝ) : ℂ)) = op u + op w
    simp only [Complex.ofReal_add]
    exact flight_frame_position_add (hMeas u) (hNorm u) (hMeas w) (hNorm w)
  have hSmul (r : ℝ) (u : B) : op (r • u) = r • op u := by
    have hPoint : (fun x : Space3 => ((r • u) x : ℂ)) =
        (fun _ => (r : ℂ)) * (fun x => (u x : ℂ)) := by
      funext x
      change ((r * u x : ℝ) : ℂ) = (r : ℂ) * (u x : ℂ)
      exact Complex.ofReal_mul _ _
    change flightFramePositionOp (fun x => ((r • u) x : ℂ)) = r • op u
    rw [hPoint, ← flight_frame_position_mul
      (measurable_const : Measurable (fun _ : Space3 => (r : ℂ)))
      (fun _ => le_rfl) (hMeas u) (hNorm u), flight_frame_position_const]
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.coe_smul]
    rfl
  let L : B →L[ℝ] Op :=
    ({ toFun := op, map_add' := hAdd, map_smul' := hSmul } : B →ₗ[ℝ] Op).mkContinuous 1
      (fun u => by
        change ‖op u‖ ≤ 1 * ‖u‖
        rw [one_mul]
        exact (flight_frame_position_op (hMeas u) (hNorm u)).1)
  have hCoefficient : FlightFrameCoefficient I (fun q x => f q x - c) := hf
  obtain ⟨b, hb, hB⟩ := hCoefficient.uniform hI
  let C : B := BoundedContinuousFunction.const Space3 c
  have hbAt : ContDiffAt ℝ ∞ b t := hb.contDiffAt (hI.mem_nhds ht)
  have hNear : (fun q => flightFramePositionOp (fun x => (f q x : ℂ))) =ᶠ[nhds t]
      fun q => L (b q + C) := by
    filter_upwards [hI.mem_nhds ht] with q hq
    change flightFramePositionOp (fun x => (f q x : ℂ)) =
      flightFramePositionOp (fun x => ((b q + C) x : ℂ))
    apply congrArg flightFramePositionOp
    funext x
    change (f q x : ℂ) = ((b q x + c : ℝ) : ℂ)
    rw [(hB q hq).1 x, sub_add_cancel]
  have hSmooth := L.contDiff.contDiffAt.comp t (hbAt.add (contDiffAt_const (c := C)))
  have hDeriv := (L.hasFDerivAt.comp t
    ((hbAt.differentiableAt (by simp)).hasFDerivAt.add_const C)).congr_of_eventuallyEq hNear
  refine ⟨hSmooth.congr_of_eventuallyEq hNear, ?_⟩
  rw [hDeriv.fderiv]
  change flightFramePositionOp (fun x => ((fderiv ℝ b t v) x : ℂ)) = _
  apply congrArg flightFramePositionOp
  funext x
  rw [(hB t ht).2 v x, fderiv_sub_const]

end QG.Scalar.Fields
