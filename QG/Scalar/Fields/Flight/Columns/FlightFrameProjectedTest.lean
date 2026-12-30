import QG.Scalar.Fields.Flight.Columns.FlightFrameForcePair
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection

/-! For a free test only the projected component of either load
enters. The physical projection here is U V on Cartesian slots. -/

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

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace
open private radialMeshFibreProjection_inner from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

theorem flight_frame_projected_test {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (u v : Slots) (hu : ∀ᵐ k ∂volume, Screen k (fun i => u i k)) :
    (∑ i, ⟪u i,v i⟫_ℂ) = ∑ i, ⟪u i,U (V v) i⟫_ℂ := by
  have hi (w : Slots) (i : Component) : Integrable (fun k => conj (u i k) * w i k) :=
    (Lp.memLp (u i)).star.integrable_mul (Lp.memLp (w i))
  simp only [L2.inner_def,RCLike.inner_apply']
  rw [← integral_finsetSum _ (fun i _ => hi v i),
      ← integral_finsetSum _ (fun i _ => hi (U (V v)) i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hU (V v)), hV v, hu,
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k h₁ h₂ h₃ hk
  have h := radialMeshFibreProjection_inner k (fun i => u i k) (fun i => v i k)
  rw [radialMeshFibreProjection_eq_of_screen hk h₃] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => by rw [h₁ i,h₂])

theorem flight_frame_projected_price {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {u : Component → PhysicalL2} (hu : ∀ᵐ k ∂volume, Screen k (fun i => angularFourierL2 (u i) k))
    {B L : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖u i‖ ≤ B) {v : Slots} (hv : ∀ i, ‖U (V v) i‖ ≤ L) :
    ‖∑ i, ⟪angularFourierL2 (u i),v i⟫_ℂ‖ ≤ Fintype.card Component * (B * L) := by
  rw [flight_frame_projected_test hU hV (fun i => angularFourierL2 (u i)) v hu]
  calc
    _ ≤ ∑ _i : Component, B * L := by
      refine norm_sum_le_of_le _ fun i _ => (norm_inner_le_norm _ _).trans ?_
      rw [flight_frame_angular_norm]
      exact mul_le_mul (h i) (hv i) (norm_nonneg _) hB
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end QG.Scalar.Fields
