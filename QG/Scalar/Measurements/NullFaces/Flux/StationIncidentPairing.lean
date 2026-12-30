import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarPole
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimSum
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxCurrent
import QG.Scalar.Measurements.Stations.Optics.StationInverseSeed

/-! Cancellation of the physical Komar charge against the affine endpoint terms. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ C : ℝ} {z : Label} {positive : Bool} {χ : Test} {θ : Param}

/-- The common signed field and its chosen affine read give exactly
the symplectic pairing, including the dipole and the equatorial cut. -/
theorem stationIncident_pairing (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    FacePolarCertified D → StationConeControl D →
    ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
      2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im =
        c.hbar*faceSigma D.B (U.read modes J.val) (U.read modes K.val) := by
  intro D hStrict hVac hCert hc U J K
  obtain ⟨⟨ξ,Y,hξ,hu,hY⟩,hJ⟩ := U.trace _ J.property
  obtain ⟨⟨η,Z,hη,hv,hZ⟩,hK⟩ := U.trace _ K.property
  obtain ⟨hRu,hAu,_⟩ := U.green J.slab
  obtain ⟨hRv,hAv,_⟩ := U.green K.slab
  obtain ⟨hf,he⟩ := hJ modes
  obtain ⟨hg,he'⟩ := hK modes
  obtain ⟨hr,_,h₁⟩ := stationGraphFlux_modeSum P hχ hz hc U J K ξ η hξ hη hu hv
  obtain ⟨ht,h₂⟩ := stationFluxAffine_hasSum D he he'
  have hE := P.signedGreen_stationFluxRim_hasSum hχ hz positive hStrict hVac hCert
    J.property hRu hAu K.property hRv hAv hξ hη hu hv (Y modes) (Z modes)
    (hY modes).2.1 (hZ modes).2.1
  have hF : U.read modes J.val = seedPhysicalAffineRead D modes (U.A J.slab-U.R J.slab)
      (movePoints D.g D.field (U.A J.slab-U.R J.slab) ξ) (Y modes) := (hY modes).1
  have hG : U.read modes K.val = seedPhysicalAffineRead D modes (U.A K.slab-U.R K.slab)
      (movePoints D.g D.field (U.A K.slab-U.R K.slab) η) (Z modes) := (hZ modes).1
  rw [← hF,← hG] at hE
  have hRadial := hE hf he hg he' hr ht _ (h₁.sub h₂)
  have hAngular := P.signedGreen_komarRim_hasSum hχ hz J.property hRu hAu K.property hRv hAv
    hξ hη hu hv
  have hRim := stationGraphCharge_rim P hχ hz J.property hRu hAu hRv hAv hξ hη hu hv
  rw [P.signedGreen_seedFluxKomarIntegral hχ hz J.property hRu hAu hξ hu
    K.property hRv hAv hη hv] at hRim
  have h := (hRadial.unique hAngular).trans hRim.symm
  linarith only [h]

variable {hχ : Completion χ} {center : Param}

/-- Both the vacuum and every positive member use the same harmonic
system as the network, before taking either closure. -/
theorem SeedBox.incident_pairing (B : SeedBox e hχ b τ center)
    (hθ : if positive then θ ∈ Metric.closedBall center B.r else θ = (0,center.2)) :
    let D := B.D θ
    StationConeControl D → ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
      2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im =
        c.hbar*faceSigma D.B (U.read modes J.val) (U.read modes K.val) := by
  have hs := (B.incident_kernel (positive := positive) (θ := θ) le_rfl hθ).1
  have hm : θ ∈ B.V := by
    cases positive
    · rw [show θ = (0,center.2) from hθ]
      exact B.reference
    · exact B.covers hθ
  have hv : positive = false → B.z θ = 0 ∧ θ.1 = 0 := by
    rintro rfl
    rw [show θ = (0,center.2) from hθ]
    exact ⟨(B.label _ B.reference).trans (seedLabel_zero_strength χ center.2),rfl⟩
  have hd := B.certified θ hm
  obtain ⟨P,hz,hP⟩ := B.raw θ hm
  rw [← hP] at hs hd ⊢
  exact stationIncident_pairing P hχ hz hs hv hd

/-- At the installed harmonics it suffices to approximate compact
finite-mode data and prove the two bounds on individual sources. -/
theorem SeedBox.inverse_of_bounds (B : SeedBox e hχ b τ center) (hC : B.C ≤ C)
    (hθ : if positive then θ ∈ Metric.closedBall center B.r else θ = (0,center.2)) :
    let D := B.D θ
    StationConeControl D → StationSourceKernel D → ∀ U : StationEnergyFamily D positive,
    (∀ G : Profile, (Function.support G).Finite → smoothList G (Ioo 0 D.B) →
      ∀ δ > (0:ℝ), ∃ J, completeIn D J ∧ energyForm positive D.B (U.read modes J-G) < ENNReal.ofReal δ) →
    (∀ i : StationCompactSource D,
      halfNorm (U.read modes i.val) / C ≤ normAmp (U.incident i) ∧
        normAmp (U.incident i) ≤ C * halfNorm (U.read modes i.val)) →
    (∀ i : StationCompactSource D, let d := c.hbar * (energyForm positive D.B (U.read modes i.val)).toReal
      d / C ≤ normAmp (U.v i.slab) ^ 2 ∧ normAmp (U.v i.slab) ^ 2 ≤ C * d) →
    ∃ V : Inverse modes D positive C, V.read = U.read modes ∧
      (∀ J : StationCompactSource D, V.f (V.read J.val) =ᵐ[volume] U.incident J) ∧
      (∀ F, ¬completed D.B F → V.f F = 0) := by
  intro D hc hk U hd
  exact B.inverse_of_sources (positive := positive) (θ := θ) (H := modes) hC hθ hc hk U hd
    (B.incident_pairing (positive := positive) (θ := θ) hθ hc U)

end QG.Scalar.Measurements.Stations
