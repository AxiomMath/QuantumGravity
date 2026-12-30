import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection

/-! Read an angular L² entry as the real field in spatial variables.
The dual identity works for arbitrary complex Fourier entries. -/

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

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet

open private angularRep angularFactor angularUnit angularRep_qmp angularUnit_pos
  realInverseAngular realInverseAngular_ae realInverseAngular_norm realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_pair from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection

def flightFrameSpatialRead : FourierLp →L[ℝ] PhysicalL2 := realInverseAngular

theorem flight_frame_spatial_pair (g : PhysicalL2) (v : FourierLp) :
    ⟪g,flightFrameSpatialRead v⟫_ℝ = (⟪angularFourierL2 g,v⟫_ℂ).re :=
  real_inverse_pair g v

theorem flight_frame_spatial_norm (v : FourierLp) : ‖flightFrameSpatialRead v‖ ≤ ‖v‖ :=
  realInverseAngular_norm v

theorem flight_frame_spatial_read {f : Space3 → ℂ} {v : FourierLp}
    (hi : Integrable f) (hv : f =ᵐ[volume] ⇑v) :
    ⇑(flightFrameSpatialRead v) =ᵐ[volume] inverseReal f := by
  have h := (Lp.memLp v).ae_eq hv.symm
  have he : h.toLp f = v := Lp.ext (h.coeFn_toLp.trans hv)
  exact he ▸ realInverseAngular_toLp_ae hi h

theorem flight_frame_spatial_position {p : Function3} (hp : Measurable p)
    {M : ℝ} (hB : ∀ x, ‖p x‖ ≤ M) (v : FourierLp) :
    ⇑(flightFrameSpatialRead (flightFramePositionOp (fun x => (p x:ℂ)) v)) =ᵐ[volume]
      fun x => p x * flightFrameSpatialRead v x := by
  let P := flightFramePositionOp (fun x => (p x:ℂ))
  have h := (flight_frame_position_op (Complex.continuous_ofReal.measurable.comp hp)
    (M := M) (fun x => by simpa only [Function.comp_apply,Complex.norm_real] using hB x)).2 v
  filter_upwards [realInverseAngular_ae (P v),realInverseAngular_ae v,angularRep_qmp.ae h]
    with x h₁ h₂ h₃
  change realInverseAngular (P v) x = p x * realInverseAngular v x
  change (𝓕⁻ (P v)) (angularUnit⁻¹ • x) =
    (p (angularUnit • (angularUnit⁻¹ • x)) : ℂ) * (𝓕⁻ v) (angularUnit⁻¹ • x) at h₃
  rw [h₁,h₂,angularRep,angularRep,h₃,smul_inv_smul₀ angularUnit_pos.ne']
  simp only [Complex.real_smul,Complex.re_ofReal_mul]
  ring

end QG.Scalar.Fields
