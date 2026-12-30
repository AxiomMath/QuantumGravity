import QG.Scalar.Fields.Flight.Optics.FlightAffineSkew
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCompact

/-! The signed affine flux with an unrestricted second Green difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The geometric charge cancels for any signed second source.
Only the first read has Dirichlet data at the rim. -/
theorem flight_green_flux {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ (W : StationEnergyFamily D true) (J : StationCompactSource D)
      (U : SeedMasterMove P hχ hz (W.A J.slab - W.R J.slab)),
    W.read modes J.val = U.read modes →
    ∀ {K R A : Source}, Green c D.g D.field D.slab K R true →
      Green c D.g D.field D.slab K A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (g : Profile),
      (∀ j, EqOn (V.read modes j) (g j) (Ioo 0 D.B)) →
      (∀ j t, t ∈ Icc 0 D.B → ContDiffAt ℝ 1 (g j) t) →
      ∀ a : ℝ, HasSum (fun j =>
        ∫ t in (0:ℝ)..D.B, W.read modes J.val j t * deriv (g j) t) a →
        2*c.hbar*a = stationEquatorForm D (A-R) (W.A J.slab-W.R J.slab) := by
  intro D hStrict hCert hc W J U hU K R A hR hA V g hRead hg a ha
  obtain ⟨hRu,hAu,_⟩ := W.green J.slab
  obtain ⟨_,_,hRaw⟩ := stationGraphFlux_signedModeSum P hχ hz hc J.property hRu hAu hR hA
    U.ξ V.ξ U.gauge V.gauge U.bondi V.bondi
  have hF := (W.trace J.val J.property).2 modes
  have hAffine : HasSum (stationProbeSkew D (W.read modes J.val) (V.read modes))
      (2*c.hbar*a) := by
    refine (ha.mul_left (2*c.hbar)).congr_fun fun j => ?_
    exact flight_affine_skew D hF.2 j (hg j) (hRead j)
  rw [hU] at hF hAffine
  have hBalance := P.stationProbeEndpoint hχ hz hStrict hCert J.property hRu hAu hR hA U V
    hF.1 hF.2 _ (hRaw.sub hAffine)
  linarith only [hBalance]

end QG.Scalar.Fields
