import QG.Scalar.Laboratory.Communication.Apertures.ModulatedPacket
import QG.Scalar.Laboratory.Communication.Apertures.PacketMap
import QG.Scalar.Laboratory.Communication.Apertures.PacketTotal
import QG.Spectral.Powers

/-! Spanning the position fibres on the nonzero set of the packet. -/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open QG.Spectral (graphExists powerSelfAdjoint)

set_option autoImplicit false

variable {c : Constants}

/-- The closed complex span of the forty-position modulations with
carriers in the domain of the first shifted number power. -/
def modulatedPacketSpan (x : Realized c) (E : Envelopes) :
    Submodule ℂ (FrameSpace x.H) :=
  (Submodule.span ℂ {u | ∃ (p : Forty) (v : x.H.E),
    (∃ z, Graph (x.F.number.power 1) v z) ∧
      u = packetMap x (modulatedEnvelopes E p) 0 v}).topologicalClosure

private theorem conj_cis_eq (a : ℝ) : conj (cis a) = cis (-a) := by
  simp [cis, ← Complex.exp_conj]

private theorem orthogonal_modulatedPacketSpan_ae {x : Realized c} {E : Envelopes}
    {y : FrameSpace x.H} (hy : y ∈ (modulatedPacketSpan x E)ᗮ) :
    ∀ᵐ X ∂volume, packet E 0 X ≠ 0 → y X = 0 := by
  have hDense : Dense {v : x.H.E | ∃ z, Graph (x.F.number.power 1) v z} :=
    (powerSelfAdjoint x.F.number 1).dense_domain.mono fun _ hv => graphExists.mp hv
  have hTest (p : Forty) (v : x.H.E) : ⟪packetMap x (modulatedEnvelopes E p) 0 v, y⟫_ℂ = 0 := by
    have hClosed : IsClosed {w : x.H.E |
        ⟪packetMap x (modulatedEnvelopes E p) 0 w, y⟫_ℂ = 0} :=
      isClosed_eq ((packetMap x (modulatedEnvelopes E p) 0).continuous.inner continuous_const)
        continuous_const
    apply closure_minimal ?_ hClosed (hDense v)
    intro w hw
    apply Submodule.inner_right_of_mem_orthogonal ?_ hy
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, w, hw, rfl⟩)
  let f (v : x.H.E) (X : Forty) := conj (packet E 0 X) * ⟪v, y X⟫_ℂ
  have hScalar (v : x.H.E) : f v =ᵐ[volume] 0 := by
    apply ae_zero_of_packet_characters
    · refine (L2.integrable_inner (𝕜 := ℂ) (packetMap x E 0 v) y).congr ?_
      filter_upwards [packetMap_ae E 0 v] with X hX
      rw [hX, inner_smul_left]
    · intro p
      rw [← hTest p v, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [packetMap_ae (modulatedEnvelopes E p) 0 v] with X hX
      rw [hX, packet_modulated, inner_smul_left, map_mul, conj_cis_eq, mul_assoc]
  let d := denseSeq x.H.E
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hScalar (d n))] with X hX hne
  apply (denseRange_denseSeq x.H.E).eq_of_inner_right ℂ
  intro n
  have hn : ⟪d n, y X⟫_ℂ = 0 :=
    (mul_eq_zero.mp (hX n)).resolve_left (by simpa using hne)
  simpa using hn

/-- A position-fibre vector lies in the closed span of the modulated
packets if it vanishes almost everywhere on the zero set of the packet. -/
theorem mem_modulatedPacketSpan_of_ae_zero {x : Realized c} (E : Envelopes)
    {u : FrameSpace x.H} (hu : ∀ᵐ X ∂volume, packet E 0 X = 0 → u X = 0) :
    u ∈ modulatedPacketSpan x E := by
  let S := modulatedPacketSpan x E
  change u ∈ S
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro y hy
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, orthogonal_modulatedPacketSpan_ae hy] with X huX hyX
  change ⟪y X, u X⟫_ℂ = 0
  by_cases hX : packet E 0 X = 0
  · rw [huX hX, inner_zero_right]
  · rw [hyX hX, inner_zero_left]

end QG.Scalar.Measurements.Laboratory
