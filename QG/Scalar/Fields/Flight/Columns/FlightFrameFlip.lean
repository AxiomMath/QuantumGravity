import QG.Scalar.Fields.Flight.Columns.FlightFrameColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameMateOperator
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain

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

def flightFrameJ : FourierLp →L[ℝ] FourierLp := flight_frame_mate_operator.choose


theorem flight_frame_J :
    FlightFrameReflection flightFrameJ ∧
      ∀ a : ℂ, ∀ u : FourierLp, flightFrameJ (a • u) = conj a • flightFrameJ u := by
  obtain ⟨hFourier, hPosition, hScale, hInvol, hNorm⟩ :=
    flight_frame_mate_operator.choose_spec
  exact ⟨⟨hFourier, hPosition, hInvol, hNorm⟩, hScale⟩


def flightFrameFlip : (Op) →ₗᵢ[ℝ] (Op) := by
  let flip (A : Op) : Op :=
    { toLinearMap :=
        { toFun := fun u => flightFrameJ (A (flightFrameJ u))
          map_add' := fun u v => by simp only [map_add]
          map_smul' := fun z u => by
            simp only [RingHom.id_apply, flight_frame_J.2, map_smul, starRingEnd_self_apply] }
      cont := flightFrameJ.continuous.comp (A.continuous.comp flightFrameJ.continuous) }
  refine
    { toLinearMap :=
        { toFun := flip
          map_add' := fun A B => by
            apply ContinuousLinearMap.ext
            intro u
            change flightFrameJ ((A + B) (flightFrameJ u)) =
              flightFrameJ (A (flightFrameJ u)) + flightFrameJ (B (flightFrameJ u))
            rw [add_apply, map_add]
          map_smul' := fun r A => by
            apply ContinuousLinearMap.ext
            intro u
            change flightFrameJ ((r • A) (flightFrameJ u)) = r • flightFrameJ (A (flightFrameJ u))
            rw [smul_apply, map_smul] }
      norm_map' := ?_ }
  intro A
  have hInvol := flight_frame_J.1.2.2.1
  have hNorm := flight_frame_J.1.2.2.2
  change ‖flip A‖ = ‖A‖
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
    change ‖flightFrameJ (A (flightFrameJ u))‖ ≤ ‖A‖ * ‖u‖
    simpa only [hNorm] using A.le_opNorm (flightFrameJ u)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    have h := (flip A).le_opNorm (flightFrameJ u)
    change ‖flightFrameJ (A (flightFrameJ (flightFrameJ u)))‖ ≤
      ‖flip A‖ * ‖flightFrameJ u‖ at h
    simpa only [hInvol, hNorm] using h


theorem flight_frame_flip_apply (A : Op) (u : FourierLp) :
    flightFrameFlip A u = flightFrameJ (A (flightFrameJ u)) := by
  rfl


theorem flight_frame_flip_scale (z : ℂ) (A : Op) :
    flightFrameFlip (z • A) = conj z • flightFrameFlip A := by
  apply ContinuousLinearMap.ext
  intro u
  rw [flight_frame_flip_apply, smul_apply, smul_apply, flight_frame_flip_apply, flight_frame_J.2]


theorem FlightFrameApproximation.flip {E : Type*} {K : Set E}
    {A B : E → ℝ → Op} {m : ℕ} (h : FlightFrameApproximation K m A B) :
    FlightFrameApproximation K m (fun t l => flightFrameFlip (A t l))
      (fun t l => flightFrameFlip (B t l)) := by
  obtain ⟨N, C, hC, hError⟩ := h
  refine ⟨N, C, hC, ?_⟩
  intro t ht l hl p hp hp' u R hu
  have hReflected := hu.mate flight_frame_J.1.1
  rw [flight_frame_flip_apply, flight_frame_flip_apply, ← map_sub, flight_frame_J.1.2.2.2]
  exact hError t ht hl (-p) (by simpa only [norm_neg] using hp)
    (by simpa only [norm_neg] using hp') hReflected

end QG.Scalar.Fields
