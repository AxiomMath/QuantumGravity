import QG.Scalar.Laboratory.Communication.Apertures.ApertureCompact
import QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
import QG.Scalar.Laboratory.Communication.Apertures.AperturePacket
import QG.Scalar.Laboratory.Communication.Apertures.PacketMap

/-! Aperture leakage of the carried adjoint packet read is uniformly
small on compact ordinary sets once a fixed finite low list is retained. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Aperture Envelopes bandSlot packet projectOn)
open Canonical.InstalledSupply (lowEdge packetAmp)
open private eventually_resolved_low_list from QG.Scalar.Laboratory.Communication.Apertures.ApertureLow

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

set_option maxHeartbeats 1000000 in
/-- One finite list of unit-scale annular waves suffices for a compact
set of ordinary vectors. On a physical-stage tail all readers, packets
and apertures with the specified support and exact one-particle
projections satisfy the same Hilbert-norm leakage bound. -/
theorem exists_aperture_dilated_packet_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {K : Set x.H.E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp), (∀ i, Annular (g i)) ∧
      ∀ᶠ j : ℕ in atTop,
        ∀ (E : Envelopes) {T : x.H.E →L[ℂ] FrameSpace x.H} (_ : BandReader x S j T)
          {d : ℕ} (Z : Aperture w j d),
          (∀ i k, k ∈ tsupport (packetAmp c E j i) →
            lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ)) →
          (∀ i, Amplitude (packetAmp c E j i)) →
          (∀ i, projectOn Z.f (dilate (physicalS j) (g i)) =ᵐ[volume] dilate (physicalS j) (g i)) →
          (∀ i, projectOn Z.f (packetAmp c E j i) =ᵐ[volume] packetAmp c E j i) →
          ∀ v ∈ K, ‖(1 - Z.P) (T.adjoint ((packet_vector_memLp E j
            (S.scaling (physicalS j) v)).toLp _))‖ ≤ ε := by
  obtain ⟨m, g, hg, hNet⟩ := exists_annular_coherent_net S hK hε
  obtain ⟨R, _, hTail⟩ := eventually_resolved_low_list c g hg
  refine ⟨m, g, hg, hTail.mono fun j hj E T hT d Z hSupport hAmp hFixLow hFixHigh v hv => ?_⟩
  let U := S.scaling (physicalS j)
  let I := packetMap x E j
  let A : x.H.E →L[ℂ] x.H.E :=
    (1 - Z.P).comp (T.adjoint.comp (I.toContinuousLinearMap.comp U.toLinearIsometry.toContinuousLinearMap))
  have hA (u : x.H.E) : A u = (1 - Z.P) (T.adjoint ((packet_vector_memLp E j (U u)).toLp _)) := by
    simp only [A, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rfl
  have hProj : IsStarProjection Z.P := ⟨Z.finitePlane.2.1, Z.finitePlane.1⟩
  have hBound (u : x.H.E) : ‖A u‖ ≤ ‖u‖ := by
    change ‖(1 - Z.P) (T.adjoint (I (U u)))‖ ≤ ‖u‖
    calc
      _ ≤ ‖T.adjoint (I (U u))‖ := by
        simpa only [one_mul] using (1 - Z.P).le_of_opNorm_le hProj.one_sub.norm_le (T.adjoint (I (U u)))
      _ ≤ ‖I (U u)‖ := hT.adjoint_bound _
      _ = ‖u‖ := by rw [I.norm_map, U.norm_map]
  have hZero (i : Fin m) : A (S.expVec (g i)) = 0 := by
    have hScale := QG.Scalar.Laboratory.physicalS_pos_score j
    have hDilatedLow : ∀ᵐ k ∂volume, k ∉ lowRegion x → dilate (physicalS j) (g i) k = 0 := by
      refine ae_of_all _ fun k hk => ?_
      by_contra hz
      have hBelow : c.length * ‖k‖ < 1 := ((hj R le_rfl i).2 k hz).2.1
      exact hk (hBelow.trans_le (le_max_left _ _))
    have hCaptured := hT.aperture_fixes_packet_expVec hF Z E hSupport hAmp
      (dilate_valid hScale (hg i).1) hDilatedLow (hFixLow i) hFixHigh
    rw [hA, S.scalingLaw _ hScale _ (hg i).1]
    simp only [sub_apply, one_apply_eq_self, hCaptured, sub_self]
  have hSpan : Submodule.span ℂ (Set.range (fun i => S.expVec (g i))) ≤ A.toLinearMap.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hZero i
  obtain ⟨u, hu, hClose⟩ := hNet v hv
  have hAu : A u = 0 := hSpan hu
  have hSub : A (v - u) = A v := by rw [map_sub, hAu, sub_zero]
  rw [← hA, ← hSub]
  exact (hBound (v - u)).trans hClose

end QG.Scalar.Measurements.Laboratory
