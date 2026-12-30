import QG.Scalar.Laboratory.Communication.Apertures.AperturePairing
import QG.Scalar.Laboratory.Communication.Apertures.ApertureSpan
import QG.Scalar.Laboratory.Communication.Apertures.BandInstalled

/-! The aperture projection fixes the original adjoint packet read
whenever its one-particle plane contains the low and high labels. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition
open ScalarModel.Lab (Aperture Envelopes bandSlot projectOn)
open Canonical.InstalledSupply (lowEdge packetAmp)
open private modeSpan projectOn_valid ampLp_projectOn from QG.Scalar.Laboratory.Communication.Apertures.ApertureSpan

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}

private theorem aperture_pair_of_fixed (Z : Aperture w j d) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hFix : projectOn Z.f g =ᵐ[volume] g) :
    pairAmp (projectOn Z.f f) g = pairAmp f g := by
  have hMode (i : Fin d) : Amplitude (Z.f i) := (Z.finite.2 i).1.1
  let V := modeSpan Z.f
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hProj {u : Amp} (hu : Amplitude u) :
      ampLp (projectOn Z.f u) = V.starProjection (ampLp u) :=
    ampLp_projectOn hMode Z.basis hu
  rw [← ampLp_inner (projectOn_valid hMode f) hg, hProj hf, V.inner_starProjection_left_eq_right,
    ← hProj hg, ampLp_congr (projectOn_valid hMode g) hg hFix, ampLp_inner hf hg]

set_option maxHeartbeats 800000 in
/-- The aperture fixes the physical packet read with a low coherent
carrier as soon as it projects that carrier label and all forty packet
amplitudes exactly almost everywhere. -/
theorem BandReader.aperture_fixes_packet_expVec
    {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}
    (hT : BandReader x S j T) (hF : x.F = S.fock c.hbar) (Z : Aperture w j d) (E : Envelopes)
    (hSupport : ∀ i k, k ∈ tsupport (packetAmp c E j i) →
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ))
    (hAmp : ∀ i, Amplitude (packetAmp c E j i))
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0)
    (hFix : projectOn Z.f g =ᵐ[volume] g)
    (hHigh : ∀ i, projectOn Z.f (packetAmp c E j i) =ᵐ[volume] packetAmp c E j i) :
    Z.P (T.adjoint ((packet_vector_memLp E j (S.expVec g)).toLp _)) =
      T.adjoint ((packet_vector_memLp E j (S.expVec g)).toLp _) := by
  apply eqByTotal S.total
  rintro ⟨f, hf⟩
  have hProject : Z.P (S.expVec f) = S.expVec (projectOn Z.f f) := by
    have h := Z.finitePlane.2.2 f hf
    have hfock (a : Amp) : x.F.expVec a = S.expVec a :=
      congrArg (fun F : Fock x.H c.hbar => F.expVec a) hF
    simpa only [hfock] using h
  have hfProject := projectOn_valid (fun i => (Z.finite.2 i).1.1) f
  have hHighPair (i : Fin 40) :
      pairAmp (packetAmp c E j i) (projectOn Z.f f) = pairAmp (packetAmp c E j i) f := by
    rw [← pair_conj (projectOn Z.f f) (packetAmp c E j i), ← pair_conj f (packetAmp c E j i),
      aperture_pair_of_fixed Z hf (hAmp i) (hHigh i)]
  have hLowPair : ⟪S.expVec (projectOn Z.f f), S.expVec g⟫_ℂ = ⟪S.expVec f, S.expVec g⟫_ℂ := by
    rw [S.coherent_pair hfProject hg, S.coherent_pair hf hg, aperture_pair_of_fixed Z hf hg hFix]
  change ⟪S.expVec f, Z.P (T.adjoint ((packet_vector_memLp E j (S.expVec g)).toLp _))⟫_ℂ =
    ⟪S.expVec f, T.adjoint ((packet_vector_memLp E j (S.expVec g)).toLp _)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, Z.finitePlane.1.adjoint_eq, hProject,
    hT.packet_pairing_expVec E hSupport hg hgV _ hfProject,
    hT.packet_pairing_expVec E hSupport hg hgV _ hf]
  simp only [hHighPair, hLowPair]

end QG.Scalar.Measurements.Laboratory
