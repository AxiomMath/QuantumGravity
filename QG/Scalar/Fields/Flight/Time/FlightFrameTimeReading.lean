import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead
import QG.Scalar.Geometry.ForwardRates.PositionInput

/-! Scalar gradient readings on the free and auxiliary Dirichlet data. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "Phase" => Canonical.BH.RegularFlow.Phase
local notation "Slot" => Component ⊕ AuxiliarySlot

private def flightFrameTimeScalarInput : Slot → (Phase × Auxiliary 2) →L[ℝ] ScalarCompletion 2
  | .inl j => (positionInput j).comp (ContinuousLinearMap.fst ℝ Phase (Auxiliary 2))
  | .inr j => (slot j).comp (ContinuousLinearMap.snd ℝ Phase (Auxiliary 2))

def flightFrameTimeReading (i : Slot) (a : Axis) (g : FourierLp) :
    (Phase × Auxiliary 2) →L[ℝ] ℝ :=
  ((innerSL ℝ (E := PhysicalL2)).flip (flightFrameSpatialRead g)).comp
    ((scalarDerivativeL2 [a] (by simp) (by simp)).comp (flightFrameTimeScalarInput i))

theorem flight_frame_time_reading (i : Slot) (a : Axis) :
    ∃ C ≥ (1:ℝ), ∀ g : FourierLp, ‖flightFrameTimeReading i a g‖ ≤ C * ‖g‖ ∧
      (∀ (v : Phase) (d : Auxiliary 2), flightFrameTimeReading i a g (v,d) =
        (⟪angularFourierL2 (scalarDerivativeL2 [a] (by simp) (by simp)
          (Sum.elim (fun j => positionInput j v) (fun j => slot j d) i)),g⟫_ℂ).re) ∧
      ∀ {v : Amp}, SmoothEnergy v → ∀ d : Auxiliary 2,
        let P := partialD (Sum.elim (position v) (auxiliarySlot (realizeAux d)) i) a
        Integrable (fun x => flightFrameSpatialRead g x * P x) ∧
        (∫ x, flightFrameSpatialRead g x * P x) = flightFrameTimeReading i a g (coordinates 2 v,d) := by
  let D := (scalarDerivativeL2 [a] (by simp) (by simp)).comp (flightFrameTimeScalarInput i)
  have hSelect (v : Phase) (d : Auxiliary 2) : D (v,d) =
      scalarDerivativeL2 [a] (by simp) (by simp)
        (Sum.elim (fun j => positionInput j v) (fun j => slot j d) i) := by
    cases i <;> rfl
  refine ⟨max 1 ‖D‖, le_max_left _ _, ?_⟩
  intro g
  refine ⟨?_, ?_, ?_⟩
  · let L := (innerSL ℝ (E := PhysicalL2)).flip (flightFrameSpatialRead g)
    have hL : ‖L‖ ≤ ‖g‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
      change ‖⟪u, flightFrameSpatialRead g⟫_ℝ‖ ≤ ‖g‖ * ‖u‖
      rw [real_inner_comm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (flight_frame_spatial_norm g) (norm_nonneg u))
    change ‖L.comp D‖ ≤ max 1 ‖D‖ * ‖g‖
    calc
      _ ≤ ‖L‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖D‖ * ‖L‖ := mul_comm _ _
      _ ≤ max 1 ‖D‖ * ‖g‖ := mul_le_mul (le_max_right _ _) hL (norm_nonneg _) (by positivity)
  · intro v d
    change ⟪D (v,d), flightFrameSpatialRead g⟫_ℝ = _
    rw [hSelect]
    exact flight_frame_spatial_pair _ _
  · intro v hv d
    let P := partialD (Sum.elim (position v) (auxiliarySlot (realizeAux d)) i) a
    let u := D (coordinates 2 v,d)
    change Integrable (fun x => flightFrameSpatialRead g x * P x) ∧
      (∫ x, flightFrameSpatialRead g x * P x) = ⟪u, flightFrameSpatialRead g⟫_ℝ
    have hRep : ⇑u =ᵐ[volume] P := by
      dsimp only [u, P]
      rw [hSelect]
      cases i with
      | inl j => exact positionInput_derivative_ae hv j [a] (by simp) (by simp)
      | inr j =>
        change ⇑(scalarDerivativeL2 [a] (by simp) (by simp) (slot j d)) =ᵐ[volume]
          partialD (auxiliarySlot (realizeAux d) j) a
        rw [auxiliarySlot_realizeAux, scalarDerivativeBCF_partialD]
        exact (scalarDerivativeBCF_ae_L2 [a] (by simp) (by simp) (slot j d)).symm
    have hProd : (fun x => flightFrameSpatialRead g x * u x) =ᵐ[volume]
        (fun x => flightFrameSpatialRead g x * P x) :=
      hRep.mono fun x hx => congrArg (flightFrameSpatialRead g x * ·) hx
    refine ⟨((Lp.memLp (flightFrameSpatialRead g)).integrable_mul (Lp.memLp u)).congr hProd, ?_⟩
    rw [← integral_congr_ae hProd, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change flightFrameSpatialRead g x * u x = ⟪u x, flightFrameSpatialRead g x⟫_ℝ
      rw [Real.inner_apply, mul_comm]

end QG.Scalar.Fields
