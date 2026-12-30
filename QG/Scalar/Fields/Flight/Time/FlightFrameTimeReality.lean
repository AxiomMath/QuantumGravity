import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

/-! A real spatial test sees twice the real Fourier pairing after reflection. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private angularRep angularRep_qmp angularUnit realInverseAngular realInverseAngular_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel

theorem flight_frame_time_reality (u : PhysicalL2) (g : FourierLp) :
    (⟪angularFourierL2 u,g + flightFrameJ g⟫_ℂ).re = 2 * (⟪g,angularFourierL2 u⟫_ℂ).re := by
  have hRead : flightFrameSpatialRead (flightFrameJ g) = flightFrameSpatialRead g := by
    apply Lp.ext
    filter_upwards [realInverseAngular_ae (flightFrameJ g), realInverseAngular_ae g,
      angularRep_qmp.ae (flight_frame_J.1.2.1 g)] with x hJ hG hInv
    change (𝓕⁻ (flightFrameJ g)) (angularUnit⁻¹ • x) =
      conj ((𝓕⁻ g) (angularUnit⁻¹ • x)) at hInv
    change realInverseAngular (flightFrameJ g) x = realInverseAngular g x
    rw [hJ, hG, angularRep, angularRep, hInv]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.conj_re]
  have hPair : (⟪angularFourierL2 u,flightFrameJ g⟫_ℂ).re =
      (⟪angularFourierL2 u,g⟫_ℂ).re := by
    rw [← flight_frame_spatial_pair, hRead, flight_frame_spatial_pair]
  have hSymm : (⟪angularFourierL2 u,g⟫_ℂ).re = (⟪g,angularFourierL2 u⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [inner_add_right, Complex.add_re, hPair, hSymm]
  ring

end QG.Scalar.Fields
