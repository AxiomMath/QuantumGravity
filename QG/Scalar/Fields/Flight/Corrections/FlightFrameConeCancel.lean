import QG.Scalar.Fields.Flight.Corrections.FlightFrameInverseSpeed
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCone

/-! The reflected column cancels the defect at every nonzero
frequency on the same Einstein chart as the carrier estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_cone_cancel (H : DensityValues) (hr : 0 < flightFrameInverseSpeed H)
    {k : Space3} (hk : k ≠ 0) (C : ℂ) :
    let g := fun p => -Complex.I * flightFrameCone H p
    let b := -((Complex.I * (flightFrameInverseSpeed H:ℂ) / (2*(‖k‖:ℂ))) * C)
    C + g k * b - b * conj (g (-k)) = 0 := by
  intro g b
  let r := flightFrameInverseSpeed H
  have hInv : (1 + H.lapseCorrection)/(flightFrameRoot H)^2 = r⁻¹ := (inv_div ..).symm
  have hD : g k - conj (g (-k)) = -Complex.I * (2*(r:ℂ)⁻¹ * (‖k‖:ℂ)) := by
    simp only [g,flightFrameCone,norm_neg,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib,
      hInv,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have h₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  calc
    _ = C + (g k - conj (g (-k))) * b := by ring
    _ = C + (Complex.I * Complex.I) * C := by
      rw [hD]
      change C + _ * -((Complex.I * (r:ℂ) / (2*(‖k‖:ℂ))) * C) = _
      field_simp
    _ = _ := by rw [Complex.I_mul_I,neg_one_mul,add_neg_cancel]

end QG.Scalar.Fields
