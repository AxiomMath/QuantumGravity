import QG.Scalar.Fields.Flight.Columns.FlightFrameStrongScalar
import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead

import QG.Scalar.Geometry.Dirichlet.AuxInputRecovery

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

theorem flight_frame_strong_aux {l : ℝ} (hl : 2 ≤ l) (v : AuxiliarySlot → FourierLp)
    (hv : ∀ i, flightFrameBandCut l (v i) = v i) :
    ∃ a : Auxiliary 2, ∀ i, let f := auxiliarySlot (realizeAux a) i
      (⇑(flightFrameSpatialRead (v i)) =ᵐ[volume] f) ∧
      ∀ j, ⇑(flightFrameSpatialRead ((l:ℂ)^2 • flightFrameBandD l j (v i))) =ᵐ[volume]
        partialD f j := by
  have hsupport (i : AuxiliarySlot) : ∀ᵐ k ∂volume, l ^ 4 < ‖k‖ → v i k = 0 := by
    have hcut := flight_frame_band_cut hl (v i)
    rw [hv i] at hcut
    filter_upwards [hcut] with k hk hout
    have hk' : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l ^ 4} :=
      fun h => (not_le_of_gt hout) h.2
    exact hk.trans (indicator_of_notMem hk' _)
  have hlpos : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hscalar (i : AuxiliarySlot) :=
    flight_frame_strong_scalar (pow_pos hlpos 4) (hsupport i)
  have hx (i : AuxiliarySlot) :=
    (hscalar i).2.1
  choose u hu using hx
  refine ⟨assembleAux u, fun i => ?_⟩
  dsimp only
  have hreal : auxiliarySlot (realizeAux (assembleAux u)) i = inverseReal (v i) := by
    rw [auxiliarySlot_realizeAux, slot_assembleAux]
    exact funext (hu i)
  rw [hreal]
  refine ⟨flight_frame_spatial_read (hscalar i).1 (EventuallyEq.rfl), fun j => ?_⟩
  obtain ⟨hIntegrable, hDerivative⟩ := (hscalar i).2.2 j
  have hband := flight_frame_band_D hl j (v i)
  rw [hv i] at hband
  rw [hDerivative]
  exact flight_frame_spatial_read hIntegrable hband.symm

end QG.Scalar.Fields
