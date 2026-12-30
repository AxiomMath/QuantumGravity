import QG.Scalar.Measurements.Stations.Writing.StationWriterGram
import QG.Scalar.Measurements.Stations.Writing.StationWriterLift
import QG.Scalar.Measurements.Stations.Writing.StationWriterStability

/-! Contractive finite-row approximation through the two resolvent equations. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory

set_option autoImplicit false


variable {H : Hilbert}

private theorem writerEntry_right (T : Between H (joint H ℕ)) (R : Op H) (j : ℕ) :
    faceWriterEntry (T.comp R) j = faceWriterEntry T j * R := rfl

/-- A single vector of a rectangular contraction with entries in the
generated algebra can be approximated by a contraction with finitely
many rows in the original star algebra. Both operators use the same idle. -/
theorem stationWriterContraction (S : StarSubalgebra ℂ (Op H))
    (T : Between H (joint H ℕ)) (hT : ‖T‖ ≤ 1)
    (hGen : ∀ j, faceWriterEntry T j ∈ generated (S : Set (Op H)))
    (o : H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (B : Between H (joint H ℕ)), ‖B‖ ≤ 1 ∧
      (∀ j, faceWriterEntry B j ∈ S) ∧
      (∀ j ∉ s, faceWriterEntry B j = 0) ∧ ‖B o - T o‖ < δ := by
  have hε : 0 < δ / 6 := by positivity
  obtain ⟨s,U,hU,hEntries,hRows,hCut⟩ :=
    stationWriterTruncation_exists S T hGen hT o hε
  obtain ⟨C,hC,hSolve⟩ := stationWriterLift_exists S U hU
    (stationWriterGram_generated S U s hEntries hRows)
  obtain ⟨x,hx,he⟩ := hSolve o
  let y := U (C x)
  have hGenerated (j : ℕ) : faceWriterEntry (U.comp C) j ∈ generated (S : Set (Op H)) := by
    rw [writerEntry_right]
    exact fun D hD => (hEntries j D hD).mul_left (hC D hD)
  have hSupported (j : ℕ) (hj : j ∉ s) : faceWriterEntry (U.comp C) j = 0 := by
    rw [writerEntry_right, hRows j hj, zero_mul]
  obtain ⟨A,hA,hz,hForward,hAdjoint⟩ := stationWriterRows_exists S _ s hGenerated hSupported x y hε
  obtain ⟨R,hR,hNorm,hError⟩ := stationWriterInv_exists_approx_at A x o y S
    (stationWriterGram_mem S A s hA hz) hε
  refine ⟨s,A.comp R,hNorm,fun j => ?_,fun j hj => ?_,?_⟩
  · rw [writerEntry_right]
    exact S.mul_mem (hA j) hR
  · rw [writerEntry_right,hz j hj,zero_mul]
  · have hResidual : x + A.adjoint y - o = A.adjoint y - (U.comp C).adjoint y := by
      conv_lhs => rhs; rw [← he]
      change x + A.adjoint y - (x + (U.comp C).adjoint y) = _
      abel
    rw [hResidual] at hError
    have hDist : ‖A (R o) - U o‖ < δ / 6 +
        2 * (‖A x - y‖ + ‖A.adjoint y - (U.comp C).adjoint y‖) := by
      rw [← hx]
      exact hError
    change ‖A x - y‖ < δ / 6 at hForward
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U o) _).trans_lt ?_
    change ‖A (R o) - U o‖ + _ < _
    linarith only [hCut,hForward,hAdjoint,hDist]

end QG.Scalar.Measurements.Stations
