import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxJet

import QG.Scalar.Fields.Peierls.WaitAngularFourierJets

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

theorem flight_frame_aux_spectrum (d : TestAux) (hd : compactAux d) (i : AuxiliarySlot) :
    let a := testAux d
    let f := auxiliarySlot a i
    ∃ u : PhysicalL2, ⇑u =ᵐ[volume] f ∧
      ∀ j : Axis, ∃ w : PhysicalL2, (⇑w =ᵐ[volume] partialD f j) ∧ ‖w‖ ≤ dirichlet a ∧
        (⇑(angularFourierL2 w) =ᵐ[volume] derivWeight j (angularFourierL2 u)) := by
  intro a f
  have ha : QG.ScalarModel.variation a := hd
  have hSlot : f ∈ auxFields a := auxiliarySlot_mem a i
  obtain ⟨hCompact, hSmooth⟩ := ha f hSlot
  have hJets : SpatialLpJets 2 1 f := by
    refine ⟨hSmooth, fun ds hds => ?_⟩
    cases ds with
    | nil => exact (hSmooth 0).continuous.memLp_of_hasCompactSupport hCompact
    | cons j ds =>
      have hEmpty : ds = [] :=
        List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ hds))
      subst ds
      exact compact_partialD_memLp (hSmooth 1) hCompact 2 j
  refine ⟨hJets.value.toLp f, hJets.value.coeFn_toLp, fun j => ?_⟩
  let hj := (hJets.diff j).value
  refine ⟨hj.toLp (partialD f j), hj.coeFn_toLp, ?_, ?_⟩
  · rw [Lp.norm_toLp, toReal_eLpNorm]
    exact auxField_partialD_le_dirichlet ha hSlot j
  · change ⇑(angularFourierL2 ((hJets.diff j).value.toLp (partialD f j))) =ᵐ[volume]
        fun k => (k j : ℂ) * Complex.I * angularFourierL2 (hJets.value.toLp f) k
    simpa only [mul_comm Complex.I] using angularFourierL2_partialD hJets j

end QG.Scalar.Fields
