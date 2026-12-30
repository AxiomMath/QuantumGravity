import QG.Scalar.Scattering.Clustering.FastPacketNet
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Radial.OccupationRadialValid
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! Compact enclosures for symmetrized two-body packet families. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

/-- If the ordered two-body injections have compact Hilbert closure, their
symmetrized labels lie in a sequentially compact packet family in the
Cartesian sector norm for shell volume. -/
theorem softPacket_family {c : Constants} {x : Realized c} (p : Packets x)
    {F : Set (Sector 2)} (hOrd : ∀ u ∈ F, Ordered (cartesian c u))
    (hCompact : IsCompact (closure (p.inject 2 '' F))) :
    ∃ G : Set (Sector 2), PacketCompact c G ∧ symmetrize '' F ⊆ G := by
  classical
  let K := closure (p.inject 2 '' F)
  let G : Set (Sector 2) :=
    {u | ∃ z ∈ K, x.F.wave 2 z =ᵐ[volume] cartesian c u}
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨z, _, hWave⟩ := hu
    exact ordered_of_ae_eq ⟨(x.F.valid 2 z).1, (x.F.valid 2 z).2.2⟩ hWave
  · intro u hu
    have hRepresent (i : ℕ) : ∃ z ∈ K, x.F.wave 2 z =ᵐ[volume] cartesian c (u i) :=
      hu i
    choose z hz hWave using hRepresent
    obtain ⟨w, hw, φ, hφ, hLim⟩ := hCompact.tendsto_subseq hz
    let v := invariant c (x.F.wave 2 w)
    have hV : x.F.wave 2 w =ᵐ[volume] cartesian c v :=
      (ae_cartesian_invariant c (x.F.wave 2 w)).symm
    refine ⟨v, ⟨w, hw, hV⟩, φ, hφ, ?_⟩
    have hDistance (j : ℕ) :
        normSector (cartesian c (u (φ j) - v)) ≤ ‖z (φ j) - w‖ := by
      have hCart : cartesian c (u (φ j) - v) =
          cartesian c (u (φ j)) - cartesian c v := by
        funext k i
        simp only [cartesian, Pi.sub_apply, sub_div]
      have hDiff : x.F.wave 2 (z (φ j) - w) =ᵐ[volume] cartesian c (u (φ j) - v) := by
        rw [hCart]
        exact (fock_wave_sub x.F 2 _ _).trans ((hWave (φ j)).sub hV)
      rw [normSector, ← Boson.sectorInner_congr hDiff hDiff]
      exact (Real.sqrt_le_sqrt (sectorInner_le_norm x 2 _)).trans_eq
        (Real.sqrt_sq (norm_nonneg _))
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) hDistance ?_
    simpa only [Function.comp_apply, dist_eq_norm] using
      (tendsto_iff_dist_tendsto_zero.mp hLim)
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨p.inject 2 u, subset_closure (mem_image_of_mem _ hu), ?_⟩
    rw [fastTimed_cartesian_symmetrize]
    exact p.same 2 u (hOrd u hu)

/-- Smooth two-body packets on a common compact support with a positive
momentum floor in each leg admit a compact enclosure after symmetrization. -/
theorem softPacket_smooth {c : Constants} {x : Realized c} (p : Packets x)
    {P : Set (Shell 2)} {F : Set (Sector 2)} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (hF : SmoothPackets c F P) :
    ∃ G : Set (Sector 2), PacketCompact c G ∧ symmetrize '' F ⊆ G := by
  have hOrd (u : Sector 2) (hu : u ∈ F) : Ordered (cartesian c u) := (hF.1 u hu).2.1
  apply softPacket_family p hOrd
  have hTotal : TotallyBounded (p.inject 2 '' F) := by
    refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
    obtain ⟨G, hG, hGF, hNet⟩ := smoothPackets_finite_net hP hδ hlegs hF ε hε
    refine ⟨p.inject 2 '' G, hG.image _, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, huv⟩ := hNet u hu
    refine mem_iUnion₂.mpr ⟨p.inject 2 v, mem_image_of_mem _ hv, Metric.mem_ball.mpr ?_⟩
    have hOrdSub : Ordered (cartesian c (u - v)) := by
      simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
        ordered_packet_linear c (hOrd v (hGF hv)) (hOrd u hu) (-1)
    have hInject : p.inject 2 (u - v) = p.inject 2 u - p.inject 2 v := by
      simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
        ordered_inject_linear p (hOrd v (hGF hv)) (hOrd u hu) (-1)
    rw [dist_eq_norm, ← hInject]
    exact (inject_norm_le_normSector p hOrdSub).trans_lt huv
  exact (totallyBounded_closure.mpr hTotal).isCompact_of_isClosed isClosed_closure

end QG.Scalar.Scattering
