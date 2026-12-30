import QG.Scalar.Laboratory.Communication.Apertures.BandPairing
import QG.Scalar.Fields.Operators.MixedShift
import QG.Scalar.Laboratory.Dials.DialPacketAllocation
import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! The ordinary packet matrix units on the vacuum coincide with the
adjoint of the coherent band read on the specified incident column. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply
open OccupationSeries (matrixUnit)
open private Fields.packet_pair from QG.Scalar.Fields.Operators.MixedShift
open private QG.Scalar.Laboratory.dialOccupationCoefficient QG.Scalar.Laboratory.dialOccupationCoefficient_eq from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private QG.Scalar.Microscopic.visitRemainderSubmodule from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {w : Field x} {j : ℕ}

/-- The vacuum has zero occupation in the original packet modes. The
forty addressed creations on it give exactly the adjoint read of the
physical position packet multiplied by the ordinary vacuum. -/
theorem BandReader.packet_matrixUnit_vacuum {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}
    (hT : BandReader x S j T) (E : Envelopes)
    (hPackets : ∀ i,
      let f := packetAmp c E j i
      Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
        lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ) ∧ 0 < side i * k 2)
    (hDistinct : ∀ i l, i ≠ l →
      Disjoint (tsupport (packetAmp c E j i)) (tsupport (packetAmp c E j l)))
    (D : Columns x.H (Fin 40 → ℕ))
    (hQ : ∀ i, Stone (w.freeΦ (modeQ (packetAmp c E j i)))
      (fun t => S.displacement (t • modeQ (packetAmp c E j i))))
    (hP : ∀ i, Stone (w.freeΦ (modeP (packetAmp c E j i)))
      (fun t => S.displacement (t • modeP (packetAmp c E j i))))
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (packetAmp c E j i))) (w.freeΦ (modeP (packetAmp c E j i))) i)
    (hLp : MemLp (fun X => packet E j X • S.vac) 2 volume) (a : Fin 40 → ℕ) :
    matrixUnit D (fun _ => 1) a S.vac = if a = 0 then T.adjoint (hLp.toLp _) else 0 := by
  let e := packetAmp c E j
  have he (i : Fin 40) : Amplitude (e i) := (hPackets i).1.1
  have ho := Fields.packet_pair e (fun i => (hPackets i).2.1) hDistinct
  have hVac : S.vac ∈ Set.range (D.V 0) := by
    rw [QG.Scalar.Laboratory.dialLadder_zero_range (w := w) S D e he ho hQ hP hL]
    let z : QG.Scalar.Microscopic.RemainderAmplitude e := ⟨⟨0, zero_amplitude⟩, fun i => by simp [pairAmp]⟩
    change S.expVec 0 ∈ (Submodule.span ℂ
      (Set.range (fun f : QG.Scalar.Microscopic.RemainderAmplitude e => S.expVec f.val.val))).topologicalClosure
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self z))
  obtain ⟨u, hu⟩ := hVac
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_left rfl]
    have hAdj : (D.V 0).toContinuousLinearMap.adjoint S.vac = u := by
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪D.V 0 v, S.vac⟫_ℂ = _
      rw [← hu, (D.V 0).inner_map_map]
    simp only [matrixUnit, ContinuousLinearMap.comp_apply, hAdj, LinearIsometry.coe_toContinuousLinearMap]
    apply eqByTotal S.total
    intro f
    change ⟪S.expVec f.val, D.V (fun _ => 1) u⟫_ℂ = ⟪S.expVec f.val, T.adjoint (hLp.toLp _)⟫_ℂ
    have hSupport (i : Fin 40) (k : Space3) (hk : k ∈ tsupport (e i)) := (hPackets i).2.2 k hk
    rw [hT.packet_pairing E (fun i k hk => ⟨(hSupport i k hk).1, (hSupport i k hk).2.1⟩) hLp f.property]
    rw [← inner_conj_symm, QG.Scalar.Laboratory.dialLadder_coherent_allocation (w := w) S D e he f.property hQ hP hL,
      QG.Scalar.Laboratory.dialOccupationCoefficient_eq, QG.Scalar.Laboratory.dialOccupationCoefficient, hu]
    have hPair : ⟪S.vac, S.expVec f.val⟫_ℂ = 1 := by
      rw [Sectors.vac, S.coherent_pair zero_amplitude f.property]
      simp [pairAmp]
    simp [hPair, e]
  · rw [ite_eq_right ha]
    have hAdj : (D.V a).toContinuousLinearMap.adjoint S.vac = 0 := by
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪D.V a v, S.vac⟫_ℂ = _
      rw [← hu, D.orthogonal _ _ ha, inner_zero_right]
    simp only [matrixUnit, ContinuousLinearMap.comp_apply, hAdj, map_zero]

end QG.Scalar.Measurements.Laboratory
