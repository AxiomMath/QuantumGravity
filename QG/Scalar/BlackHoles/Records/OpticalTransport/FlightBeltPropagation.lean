import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalPropagation
import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltPacketEquation

/-! Comparison of the installed belt packet and the whole-line moving wave. -/

noncomputable section
open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open private opticalPhase from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private opticalCut_coordinates_error opticalCutDefect_norms from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpticalResidual
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

private theorem opticalProjectionDefect_toLp (O : Optics a) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) (v : (Dits O.n).E) :
    (opticalProjectionDefect O hR hf b v).toLp 2 =
      opticalTransportSpectrumLp a hR b hf - opticsSynthesis O v := by
  let E := opticalProjectionDefect O hR hf b v
  let G := opticalTransportSpectrumLp a hR b hf
  let V := opticsSynthesis O v
  apply Lp.ext
  filter_upwards [(E.memLp 2 volume).coeFn_toLp, Lp.coeFn_sub G V,
    opticalTransportSpectrumLp_ae a hR b hf, opticsSynthesis_ae O v] with p he hsub hg hv
  change (E.toLp 2) p = (G - V) p
  change (E.toLp 2) p = E p at he
  change (G - V) p = G p - V p at hsub
  change G p = opticalTransportSpectrum a b f p at hg
  change V p = O.V v p at hv
  rw [he, hsub, hg, hv, opticalProjectionDefect_apply]

/-- On the full Lebesgue line, the original finite phase propagates the
packet with rapid error at every fixed order, uniformly over ports,
flight dates, aperture ranks and the entire signed mass interval. -/
theorem eventually_drivenFlight_belt_propagation (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R → q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hf := packet_positiveBand L hR u q
          ‖opticalTransportSpectrumLp L.slit hR b hf -
            opticsSynthesis L.light
              (L.light.Z.bounded (forward 1 b) (opticsAnalysis L.light (radialLp hf)))‖ ≤ C * R^(-M) := by
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_drivenFlight_belt_graph_signed d U B (2*M) 0
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_drivenFlight_frequency_tails_signed d U B (2*M) 0
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_drivenFlight_optical_propagation d U B M
  refine ⟨Real.sqrt C₀ + Real.sqrt C₁ + C₂, by positivity, ?_⟩
  filter_upwards [h₀, h₁, h₂] with R h₀ h₁ h₂
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q b hb hq
  let hf := packet_positiveBand L hR u q
  let v := opticalCutCoordinates L.light hR b hf
  let w := opticalProjectedTransport L.light hR hf b
  let z := opticalPhase L b (opticsAnalysis L.light (radialLp hf))
  let G := opticalTransportSpectrumLp L.slit hR b hf
  let V := opticsSynthesis L.light
  have h₀' : ‖G - V v‖ ≤ Real.sqrt C₀ * R^(-M) := by
    rw [← opticalProjectionDefect_toLp]
    have hnorm := (opticalCutDefect_norms L.light hR hf b).1
    have hh := Eq.trans_le hnorm (h₀ t hR hgap O hmass u q b hb hq).2
    exact Eq.trans_le (Real.sqrt_sq (norm_nonneg _)).symm (sqrt_le_scaled_rpow hC₀ hR hh)
  have h₁' : ‖v - w‖ ≤ Real.sqrt C₁ * R^(-M) := by
    rw [norm_sub_rev]
    exact (opticalCut_coordinates_error L.light hR hf b).trans
      (sqrt_le_scaled_rpow hC₁ hR (h₁ t hR hgap O hmass u q b hb).2)
  have h₂' : ‖w - z‖ ≤ C₂ * R^(-M) := h₂ t hR hgap O hmass u q b hb hq
  change ‖G - V z‖ ≤ _
  calc
    _ ≤ ‖G - V v‖ + ‖V v - V z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖G - V v‖ + ‖v - z‖ := by rw [← map_sub, V.norm_map]
    _ ≤ ‖G - V v‖ + (‖v - w‖ + ‖w - z‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := (add_le_add h₀' (add_le_add h₁' h₂')).trans_eq (by ring)

/-- The actual reached `projected` input to both normalized openings
inherits the full-line propagation estimate at the route mean. -/
theorem eventually_drivenFlight_projected (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hf := packet_positiveBand L hR u q
          let hg : positiveBand (projected L u q) := (L.light.unit _ 0).2
          ‖opticalTransportSpectrumLp L.slit hR (L.m q) hf - radialLp hg‖ ≤ C * R^(-M) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_belt_propagation d U B M
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro u q hq
  let hg : positiveBand (projected L u q) := (L.light.unit _ 0).2
  have hrep : opticsSynthesis L.light (beltPacket L hR u q) = radialLp hg := by
    apply Lp.ext
    exact ((opticsSynthesis_ae L.light (beltPacket L hR u q)).trans
      (ae_of_all _ (congrFun (beltPacket_representative L hR u q)))).trans (radialLp_ae hg).symm
  rw [← hrep]
  have hm := (delayedEnergy_law t U hR).2.2 q
  have hb : |L.m q| ≤ B * R := by
    change |delayedEnergy t U q| ≤ _
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans hmass
  exact h t hR hgap O hmass u q (L.m q) hb hq

end QG.Scalar.Records
