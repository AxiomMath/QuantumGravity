import QG.Scalar.Laboratory.Communication.Apertures.MonitorFlights
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredColumns
import QG.Scalar.Laboratory.Communication.Apertures.PacketMap

/-! The adjoint band read transfers the position-weighted flight bound
to the inserted packet at the nominal centre. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.Timing
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
  {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}

theorem BandReader.costThrough_insertPacket (hT : BandReader x S j T)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a t h L₀ : ℝ} (ht : t ∈ Icc (-physicalS j) (4 * physicalS j))
    (hh : |h| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (Q : Op x.H) (hQ : ‖Q‖ ≤ 1) (τ : State x.H) {v : ℕ → x.H.E} {R : ℝ≥0∞}
    (hf : FrameEstimate U.labels U.P (afterRow U τ Q t h) R)
    (hc : costThrough U q a v (afterRow U τ Q t h)) :
    centreColumnError v (fun i => cis (-baseMass j * (a + physicalS j)) •
      x.J (insertPacket T U.E j (lowWait U centres h (Q (lowWait U centres
        (t + physicalS j) (τ.vec i)))))) ≤
      2 * (2 * (ENNReal.ofReal ((j : ℝ)^(-2 * (q : ℤ))) + bandLoss j R) +
        ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2)) := by
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  have ht' : |t + physicalS j| ≤ 5 * physicalS j :=
    abs_le.mpr ⟨by linarith only [ht.1, hS], by linarith only [ht.2]⟩
  let f (i : ℕ) (X : Forty) :=
    lowWait U X h (Q (lowWait U X (t + physicalS j) (τ.vec i)))
  let z (i : ℕ) := f i centres
  let ph := cis (-baseMass j * (a + physicalS j))
  have hPosition :
      centreColumnError (physicalLift x T a j hf.finite)
        (fun i => ph • x.J (insertPacket T U.E j (z i))) ≤
        ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) := by
    have hp := centred_opened_columns_le U hB ht' hh hL Q hQ τ z
    have hzero : (∑' i, ENNReal.ofReal (‖f i centres - z i‖ ^ 2)) = 0 := by
      simp [z]
    change (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖f i X - z i‖ ^ 2)) ≤
      2 * (∑' i, ENNReal.ofReal (‖f i centres - z i‖ ^ 2)) +
        ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) at hp
    rw [hzero, mul_zero, zero_add] at hp
    refine le_trans (ENNReal.tsum_le_tsum ?_) hp
    intro i
    let u := afterRow U τ Q t h i
    let p : Forty → x.H.E := fun X => packet U.E j X • z i
    have hm : MemLp p 2 volume := packet_vector_memLp U.E j (z i)
    have hPacket : hm.toLp p = packetMap x U.E j (z i) := rfl
    have hSub :
        ENNReal.ofReal (‖(hf.finite i).toLp u - packetMap x U.E j (z i)‖ ^ 2) =
          ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖f i X - z i‖ ^ 2) := by
      rw [← hPacket, ← MemLp.toLp_sub, ← sectionMass_eq, sectionMass]
      refine lintegral_congr fun X => ?_
      change ENNReal.ofReal (‖u X - p X‖ ^ 2) = _
      have hu : u X = packet U.E j X • f i X := by
        simp only [u, f, afterRow, flight, Canonical.Timing.lowColumn, map_smul]
      rw [hu, show p X = packet U.E j X • z i from rfl, ← smul_sub, norm_smul, mul_pow]
    rw [← hSub]
    change ENNReal.ofReal (‖x.J (ph • T.adjoint ((hf.finite i).toLp u)) -
      ph • x.J (T.adjoint (packetMap x U.E j (z i)))‖ ^ 2) ≤ _
    have hPhase : ‖ph‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [map_smul, ← smul_sub, norm_smul, hPhase, one_mul, ← map_sub, x.J.norm_map, ← map_sub]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hT.adjoint_bound _) 2)
  exact (centreColumnError_le v (physicalLift x T a j hf.finite) _).trans
    (mul_le_mul' le_rfl (add_le_add (hT.costThrough_lift hf hc) hPosition))

end QG.Scalar.Measurements.Laboratory
