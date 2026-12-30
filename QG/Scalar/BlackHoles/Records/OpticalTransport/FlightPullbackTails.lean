import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowJacobian
import QG.Scalar.BlackHoles.Records.OpticalTransport.DrivenFlightApertureMargins
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketTails

/-! All-order spatial capture of the full-line optical transport on the
actual launch, flight and read calendar. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
open private opticalBplus_memLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

/-- A spatial set whose full characteristic image misses the original
packet center by r carries the same moment bound after pullback. -/
theorem aperturePullback_packet_tail (L : Route t) (hR : 0 < R)
    (u : t.Port) (q b : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r) {S : Set ℝ} (hS : MeasurableSet S)
    (hmargin : ∀ z ∈ S, r ≤ |L.slit.G b z - (Lw d R + (q - portTime t u))|) :
    (∫ z in S, ‖aperturePullback L.slit b (Bplus (packet L u q)) z‖ ^ 2) ≤
      (∫ y, ‖y‖ ^ N * ‖Bplus (fun k => (L.packet k : ℂ)) y‖ ^ 2) / (gap d R * r) ^ N := by
  rw [aperturePullback_mass L.slit hR b _ hS]
  have hb := opticalBplus_memLp (packet_positiveBand L hR u q)
  have hi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ ?_)).trans (packet_spatial_tail_le L hR u q N hr)
  rintro _ ⟨z, hz, rfl⟩
  exact hmargin z hz

/-- The uncompressed spatial solution has rapid squared mass outside
the exact sharp send and receive apertures throughout their pulses,
and outside the belt throughout flight. The common coefficient is the
fixed outgoing-profile moment and is independent of every finite rank. -/
theorem eventually_drivenFlight_pullback_tails (d : Mesh) (U : Refinement) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q : ℝ) (N : ℕ),
          let f := aperturePullback L.slit (L.m q) (Bplus (packet L u q))
          let A := ∫ y, ‖y‖ ^ N * ‖Bplus (fun k => (L.packet k : ℂ)) y‖ ^ 2
          (q ∈ Icc (relayLaunchFirst t u) (portTime t u) →
            (∫ z in (openingDistanceWindow d R 1)ᶜ, ‖f z‖ ^ 2) ≤
              A / (gap d R * (Lw d R / 40)) ^ N) ∧
          (q ∈ Icc (relayReadFirst L u) (L.recv u) →
            (∫ z in (openingDistanceWindow d R 4)ᶜ, ‖f z‖ ^ 2) ≤
              A / (gap d R * (Lw d R / 40)) ^ N) ∧
          (q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
            (∫ z in (apertureSpatialWindow d R)ᶜ, ‖f z‖ ^ 2) ≤
              A / (gap d R * (Lw d R / 3)) ^ N) := by
  filter_upwards [eventually_drivenFlight_aperture_margins d U B] with R h
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have h40 : 0 < Lw d R / 40 := by positivity
  have h3 : 0 < Lw d R / 3 := by positivity
  dsimp only
  intro u q N
  have hg (z : ℝ) := h t hR hgap optics hmass u q z
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · exact aperturePullback_packet_tail L hR u q (L.m q) N h40 measurableSet_Ioc.compl
      (fun z hz => (hg z).1 hq hz)
  · exact aperturePullback_packet_tail L hR u q (L.m q) N h40 measurableSet_Ioc.compl
      (fun z hz => (hg z).2.1 hq hz)
  · exact aperturePullback_packet_tail L hR u q (L.m q) N h3 measurableSet_Ioc.compl
      (fun z hz => (hg z).2.2 hq hz)

end QG.Scalar.Records
