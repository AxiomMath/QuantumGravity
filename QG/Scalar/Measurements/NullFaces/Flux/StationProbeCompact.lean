import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEndpoint
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeFlux
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeAffine

/-! The incident pairing for a compact read against a general Ward variation. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A compact Ward source supported in a single odd mode tests the
physical label derivative on the open face. Its probe may reach the rim. -/
theorem stationProbeCompact {C : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ (E : StationEnergyFamily D true) (J : StationCompactSource D)
      (U : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab)),
      E.read modes J.val = U.read modes →
      ∀ (w : Label) (m : ModeIndex), m.type = .odd →
        let F := E.read modes J.val
        (∀ j, j ≠ m → F j = 0) →
        ∀ {g : ℝ → ℝ}, (∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 1 g t) →
          (∀ r ∈ Ioo 0 D.rim, g (D.affine r) = oddProfile D modes (faceWardVariation D w).1 m r) →
          (∫ t in (0:ℝ)..D.B, F m t * deriv g t - deriv (F m) t * g t) =
            2 * (pairAmp (amplitude c.hbar w) (E.incident J)).im := by
  intro D hStrict hCert hc E J U hRead w m hm F hOnly g hg hMatch
  obtain ⟨hRu,hAu,_⟩ := E.green J.slab
  obtain ⟨K,R,A,hR,hA,hW⟩ := E.toStationEquatorFamily.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  have hG : EqOn (V.read modes m) g (Ioo 0 D.B) := by
    rw [← stationFluxAffine_image D]
    rintro _ ⟨r,hr,rfl⟩
    unfold SeedMasterMove.read
    rw [seedPhysicalAffineRead_eval D modes _ _ _ m (Ioo_subset_Ioc_self hr), ite_eq_left hm,
      hMatch r hr, hW]
  obtain ⟨_,hRaw⟩ := stationProbe_modeSum P hχ hz hd hc E J U w hR hA hW V
  have hF := (E.trace J.val J.property).2 modes
  have hSkew := stationProbeAffine D hF.2 m hOnly hg hG
  rw [hRead] at hF hSkew
  have hBalance := P.stationProbeEndpoint hχ hz hStrict hCert J.property hRu hAu hR hA U V
    hF.1 hF.2 _ (hRaw.sub hSkew)
  have hF' : F = U.read modes := hRead
  rw [hF']
  apply mul_left_cancel₀ c.quantum.ne'
  linarith only [hBalance]

end QG.Scalar.Measurements.Stations
