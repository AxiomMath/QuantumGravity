import QG.Scalar.Laboratory.Communication.Apertures.PacketMap
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowTests
import QG.Scalar.Laboratory.Communication.Offers.ScaledSpares

/-! Pull the physical packet insertion back to the unit working
decomposition. The two errors in a row test bound its commutator. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {j : ℕ}
  {T : x.H.E →L[ℂ] FrameSpace x.H}

def insertedPullback (x : Realized c) (S : Sectors x.H) (j : ℕ)
    (T : x.H.E →L[ℂ] FrameSpace x.H) (E : Envelopes) (G : Unitary x.H x.H) : Op x.H :=
  let V := S.scaling (physicalS j)
  unitaryOp (V.trans G).symm * unitaryOp x.J * insertPacket T E j * unitaryOp V

theorem insertedPullback_apply (E : Envelopes) (G : Unitary x.H x.H) (v : x.H.E) :
    let V := S.scaling (physicalS j)
    G (V (insertedPullback x S j T E G v)) = x.J (insertPacket T E j (V v)) := by
  intro V
  exact (V.trans G).apply_symm_apply _

theorem BandReader.insertedPullback_norm (hT : BandReader x S j T)
    (E : Envelopes) (G : Unitary x.H x.H) : ‖insertedPullback x S j T E G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  let V := S.scaling (physicalS j)
  rw [one_mul, ← V.norm_map (insertedPullback _ _ _ _ _ _ v), ← G.norm_map, insertedPullback_apply,
    x.J.norm_map]
  exact (hT.insertPacket_norm E (V v)).trans_eq (V.norm_map v)

/-- The same intermediate matrix commutes with the inserted packet on
the physical side and approximates the unit matrix on the entrance side. -/
theorem BandReader.insertedPullback_commutator (hT : BandReader x S j T)
    (E : Envelopes) (G : Unitary x.H x.H) (Q : Op x.H) {δ C B : ℝ} {v : x.H.E}
    (hRow : let R := carry (S.scaling (physicalS j)) Q
            RowTest x S j 1 δ (carry G R) R)
    (hv : (S.jointEnergy c.hbar 1).graphBound 1 v C)
    (hInserted : (S.jointEnergy c.hbar 1).graphBound 1
      (insertPacket T E j (S.scaling (physicalS j) v)) B) :
    let U := insertedPullback x S j T E G
    ‖(U * Q - Q * U) v‖ ≤ δ * C + δ * B := by
  let V := S.scaling (physicalS j)
  let U := insertedPullback x S j T E G
  let Z := insertPacket T E j
  let R := carry V Q
  obtain ⟨W,hCom,_,hP,hO⟩ := hRow
  have hComm : Commute (pullOp x.J W) Z := hT.insertPacket_commute E hCom
  have hPull (u : x.H.E) : x.J (pullOp x.J W u) = W (x.J u) := x.J.apply_symm_apply _
  have h₁ : ‖Z (V (Q v)) - pullOp x.J W (Z (V v))‖ ≤ δ * C := by
    unfold RowDifference at hO
    rw [Nat.cast_one] at hO
    have hOrd := hO hv
    change ‖W (x.J (V v)) - x.J (V (V.symm (carry V Q (V v))))‖ ≤ _ at hOrd
    rw [carryAt, V.symm_apply_apply] at hOrd
    rw [show pullOp x.J W (Z (V v)) = Z (pullOp x.J W (V v)) from
      DFunLike.congr_fun hComm.eq (V v), ← map_sub]
    refine (hT.insertPacket_norm E _).trans ?_
    rw [norm_sub_rev, ← x.J.norm_map, map_sub, hPull]
    exact hOrd
  have h₂ : ‖W (x.J (Z (V v))) - carry G R (x.J (Z (V v)))‖ ≤ δ * B := by
    have hGraph : (physicalSpectrum x S).graphBound 1 (x.J (Z (V v))) B := by
      rw [physicalSpectrum_graphBound_iff, x.J.symm_apply_apply]
      exact hInserted
    rw [norm_sub_rev]
    unfold RowDifference at hP
    rw [Nat.cast_one] at hP
    exact hP hGraph
  change ‖U (Q v) - Q (U v)‖ ≤ _
  rw [← V.norm_map, ← G.norm_map, V.map_sub, G.map_sub,
    show G (V (U (Q v))) = x.J (Z (V (Q v))) from insertedPullback_apply E G (Q v)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (W (x.J (Z (V v)))) _).trans (add_le_add ?_ ?_)
  · rw [← hPull, ← map_sub, x.J.norm_map]
    exact h₁
  · have hc : carry G R (x.J (Z (V v))) = G (V (Q (U v))) := by
      rw [← show G (V (U v)) = x.J (Z (V v)) from insertedPullback_apply E G v, carryAt]
      exact congrArg G (carryAt V Q (U v))
    rw [← hc]
    exact h₂

end QG.Scalar.Measurements.Laboratory
