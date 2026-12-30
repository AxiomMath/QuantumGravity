import QG.Scalar.Laboratory.Communication.Apertures.BandPairing

/-! The physical incident packet may carry any low coherent label. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Envelopes bandSlot packet)
open Canonical.InstalledSupply (lowEdge packetAmp)
open private bandScalar_packet_pairing bandProduct_packet_pairing
  from QG.Scalar.Laboratory.Communication.Apertures.BandPairing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

/-- Against an unrestricted coherent test, the adjoint packet read
pairs through the forty high overlaps and the low coherent overlap. -/
theorem BandReader.packet_pairing_expVec {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}
    (hT : BandReader x S j T) (E : Envelopes)
    (hSupport : ∀ i k, k ∈ tsupport (packetAmp c E j i) →
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ))
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0)
    (hLp : MemLp (fun X => packet E j X • S.expVec g) 2 volume) {f : Amp} (hf : Amplitude f) :
    ⟪S.expVec f, T.adjoint (hLp.toLp _)⟫_ℂ =
      conj (∏ i, pairAmp (packetAmp c E j i) f) * ⟪S.expVec f, S.expVec g⟫_ℂ := by
  obtain ⟨h, l, hh, hl, hhV, hlV, hsplit⟩ := split_coherent_labels (lowRegion_measurable x) hf
  have hRead : ⇑(T (S.expVec f)) =ᵐ[volume] (fun X => bandScalar c j h X • S.expVec l) :=
    hsplit ▸ hT.coherent h l hh hl hhV hlV
  have hLow : ⟪S.expVec l, S.expVec g⟫_ℂ = ⟪S.expVec f, S.expVec g⟫_ℂ := by
    rw [S.coherent_pair hl hg, S.coherent_pair hf hg, ← hsplit, pair_add_left hh hl hg,
      band_pair_zero hhV hgV, zero_add]
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  calc
    _ = ∫ X, (conj (bandScalar c j h X) * packet E j X) * ⟪S.expVec f, S.expVec g⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [hRead, hLp.coeFn_toLp] with X hX hP
      rw [hX, hP, inner_smul_left, inner_smul_right, hLow]
      ac_rfl
    _ = _ := by
      rw [integral_mul_const, bandScalar_packet_pairing E hh,
        bandProduct_packet_pairing E hsplit hlV hSupport]

end QG.Scalar.Measurements.Laboratory
