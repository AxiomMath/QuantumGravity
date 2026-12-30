import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseBand

/-! The fixed-width packet is an isometry into the position fibres.
The adjoint band read inserts its forty high modes contractively. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private packetVector_norm from QG.Scalar.Laboratory.Communication.WorkingSpace.PulseBand

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} {S : Sectors x.H}
  {T : x.H.E →L[ℂ] FrameSpace x.H}

/-- Tensor a vector with the exact normalized packet including its carrier phase. -/
def packetMap (x : Realized c) (E : Envelopes) (j : ℕ) :
    x.H.E →ₗᵢ[ℂ] FrameSpace x.H where
  toFun v := (packet_vector_memLp E j v).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    exact Lp.ext (by
      filter_upwards [(packet_vector_memLp E j (v + w)).coeFn_toLp,
        ((packet_vector_memLp E j v).add (packet_vector_memLp E j w)).coeFn_toLp] with X h₁ h₂
      rw [h₁, h₂, smul_add, Pi.add_apply])
  map_smul' z v := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply Lp.ext
    filter_upwards [(packet_vector_memLp E j (z • v)).coeFn_toLp,
      ((packet_vector_memLp E j v).const_smul z).coeFn_toLp] with X h₁ h₂
    rw [h₁, h₂, Pi.smul_apply, smul_comm]
  norm_map' v := packetVector_norm E v

theorem packetMap_ae (E : Envelopes) (j : ℕ) (v : x.H.E) :
    packetMap x E j v =ᵐ[volume] fun X => packet E j X • v :=
  (packet_vector_memLp E j v).coeFn_toLp

def insertPacket (T : x.H.E →L[ℂ] FrameSpace x.H) (E : Envelopes) (j : ℕ) : Op x.H :=
  T.adjoint.comp (packetMap x E j).toContinuousLinearMap

theorem BandReader.insertPacket_norm (hT : BandReader x S j T) (E : Envelopes)
    (v : x.H.E) : ‖insertPacket T E j v‖ ≤ ‖v‖ :=
  (hT.adjoint_bound (packetMap x E j v)).trans_eq ((packetMap x E j).norm_map v)

theorem BandReader.insertPacket_commute (hT : BandReader x S j T)
    (E : Envelopes) {Q : Op x.H} (hQ : BandCommutes S (lowRegion x) Q) :
    Commute Q (insertPacket T E j) := by
  apply ContinuousLinearMap.ext
  intro v
  change Q (T.adjoint (packetMap x E j v)) = T.adjoint (packetMap x E j (Q v))
  rw [hT.insert hQ]
  congr 1
  apply Lp.ext
  filter_upwards [Q.coeFn_compLp (packetMap x E j v), packetMap_ae E j v,
    packetMap_ae E j (Q v)] with X hQ' hv hw
  rw [hQ', hv, hw, map_smul]

end QG.Scalar.Measurements.Laboratory
