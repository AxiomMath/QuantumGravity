import QG.Scalar.Laboratory.Communication.Apertures.PacketSpan

/-! Finite generator tests for a compact family of column vectors. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

/-- A finite list and its tolerance can be fixed before the operator
and its target Hilbert space are known. -/
theorem exists_compact_generator_tests {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} (v : ι → V) {K : Set V} (hK : IsCompact K)
    (hSpan : K ⊆ closure (Submodule.span ℂ (range v) : Set V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ι) (δ : ℝ), 0 < δ ∧
      ∀ (H : Hilbert) (B : V →L[ℂ] H.E), (∀ u, ‖B u‖ ≤ 2 * ‖u‖) →
        (∀ i ∈ I, ‖B (v i)‖ ≤ δ) → ∀ u ∈ K, ‖B u‖ ≤ ε := by
  have h8 : 0 < ε / 8 := by positivity
  obtain ⟨T, hsub, hfin, hCover⟩ := hK.finite_cover_balls h8
  let : Fintype T := hfin.fintype
  have hLocal (t : T) : ∃ u ∈ Submodule.span ℂ (range v), ‖t.val - u‖ < ε / 8 := by
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hSpan (hsub t.property)) _ h8
    exact ⟨u, hu, by rwa [dist_eq_norm] at hd⟩
  choose u hu hNear using hLocal
  choose a ha using fun t : T => Finsupp.mem_span_range_iff_exists_finsupp.mp (hu t)
  let I := Finset.univ.biUnion fun t : T => (a t).support
  let cost (t : T) := ∑ i ∈ (a t).support, ‖a t i‖
  have hCost (t : T) : 0 ≤ cost t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let D := 1 + ∑ t, cost t
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun t _ => hCost t))
  let δ := ε / 2 / D
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨I, δ, hδ, fun H B hB hTest w hw => ?_⟩
  obtain ⟨p, hp, hd⟩ := mem_iUnion₂.mp (hCover hw)
  let t : T := ⟨p, hp⟩
  have hDist : ‖w - t.val‖ < ε / 8 := by simpa only [Metric.mem_ball, dist_eq_norm] using hd
  have hClose : ‖w - u t‖ ≤ ε / 4 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ t.val _).trans
    linarith only [hDist, hNear t]
  have hL : cost t ≤ D := (Finset.single_le_sum (fun i _ => hCost i) (Finset.mem_univ t)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hSmall : ‖B (u t)‖ ≤ ε / 2 := by
    rw [← ha t, Finsupp.sum, map_sum]
    calc
      _ ≤ ∑ i ∈ (a t).support, ‖B (a t i • v i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ (a t).support, ‖a t i‖ * δ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hTest i (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ _, hi⟩)) (norm_nonneg _)
      _ = cost t * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ D * δ := mul_le_mul_of_nonneg_right hL hδ.le
      _ = _ := mul_div_cancel₀ _ hD.ne'
  have hRem := hB (w - u t)
  rw [map_sub] at hRem
  linarith only [hSmall, hRem, hClose, norm_le_norm_sub_add (B w) (B (u t))]

variable {c : Constants}

structure PacketTest (x : Realized c) where
  freq : Forty
  v : x.H.E
  z : x.H.E
  graph : Graph (x.F.number.power 1) v z

theorem exists_packet_tests {x : Realized c} (E : Envelopes)
    {K : Set (FrameSpace x.H)} (hK : IsCompact K)
    (hZero : ∀ u ∈ K, ∀ᵐ X ∂volume, packet E 0 X = 0 → u X = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (PacketTest x)) (δ : ℝ), 0 < δ ∧
      ∀ (H : Hilbert) (B : FrameSpace x.H →L[ℂ] H.E),
        (∀ u, ‖B u‖ ≤ 2 * ‖u‖) →
        (∀ i ∈ I, ‖B (packetMap x (modulatedEnvelopes E i.freq) 0 i.v)‖ ≤ δ) →
        ∀ u ∈ K, ‖B u‖ ≤ ε := by
  let v (p : PacketTest x) := packetMap x (modulatedEnvelopes E p.freq) 0 p.v
  refine exists_compact_generator_tests v hK (fun u hu => ?_) hε
  have h := mem_modulatedPacketSpan_of_ae_zero E (hZero u hu)
  refine closure_mono (Submodule.span_mono ?_) h
  rintro _ ⟨p, v, ⟨z, hz⟩, rfl⟩
  exact ⟨⟨p, v, z, hz⟩, rfl⟩

end QG.Scalar.Measurements.Laboratory
