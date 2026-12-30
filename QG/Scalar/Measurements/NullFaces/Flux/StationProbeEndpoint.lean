import QG.Scalar.Measurements.NullFaces.Flux.StationProbeRim
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeBalance
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGroup
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarModes

/-! Cancellation of the mixed modal endpoint with the actual geometric charge. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Strict completeIn NullData rawEven φr φu)
open QG.Scalar.Measurements.Stations (stationGraphCharge)
open QG.Scalar.Barriers (modes)

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The first read belongs to the completed Dirichlet domain. The second
signed field may have a nonzero rim. The two high copies enter together. -/
theorem SeedDiamondRawInputs.stationProbeEndpoint {C : ℝ}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D →
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let R := D.rim
        let F := U.read modes
        let G := V.read modes
        NullData D modes true (Au-Ru) F → energyDomain true D.B F →
        ∀ L : ℝ, HasSum (fun j : ModeIndex =>
          (∫ r in Ioc 0 R, stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r) -
            stationProbeSkew D F G j) L →
          L = -stationGraphCharge D 0 v U.ξ b := by
  intro D hStrict hCert Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v R F G hF hE L hSum
  let X := P.polarLieCoordinate U.ξ
  let Y := seedTraceRawEven P V.K V.E modes
  let f (n : Space3) := (X ((0,R),n)).1.1 * seedFluxKomarReadA D v n -
    (X ((0,R),n)).1.2 * (c.gamma * R^2 * φr D R * V.E ((0,R),n))
  let C₀ := stationProbeBlock D u v
  let T := (R^2 * C₀ R - 2 * ∫ r in Ioc 0 R, r * C₀ r) / (2*R^2)
  let M := ∫ r in Ioc 0 R, stationProbeMoment D V.E X r
  let A := ∫ n : Angle, f n.val ∂solid
  let w (j : ModeIndex) :=
    let α := seedPolarLieAlpha modes j X (0,R)
    let β := seedPolarLieBeta modes j X (0,R)
    let Z := rawEven D modes v j R
    let N := seedProjectedMomentum D modes j v R
    α * (N 1 - R*φu D R*Z 1) +
      β * (2/R * (∫ r in Ioc 0 R, r^2 * φr D r * deriv (Y j) r 1) - R*φr D R*Z 1)
  have hTensor := P.stationProbeTensor hχ hz hRu hAu hRv hAv U V
  have hGroup : HasSum (fun j : ModeIndex => if j.type = .scalar then w j else 0)
      (L - T/c.gamma) :=
    P.stationProbeGroup hχ hz hStrict hCert hJu hRu hAu hRv hAv U V hF hE _ (hSum.sub hTensor)
  have hClock := (P.stationProbeClock hχ hz hJu hRu hAu hRv hAv U V).2
  have hRadial := (P.stationProbeRadial hχ hz hJu hRu hAu hRv hAv U V).2
  have hScalar : HasSum (fun j : ModeIndex => if j.type = .scalar then w j else 0)
      (A/c.gamma + 2/R*M) := by
    refine (hClock.add (hRadial.mul_left (2/R))).congr_fun fun j => ?_
    by_cases hj : j.type = .scalar
    · simp only [w, hj, ite_true, X, R, Y]
      ring
    · simp [hj]
  have hCharge : -stationGraphCharge D 0 v U.ξ b = (A + stationProbeCurrent D v X R)/c.gamma :=
    P.stationProbeRim hχ hz hJu hRu hAu hRv hAv U V
  have hBalance : stationProbeCurrent D v X R = T + 2*c.gamma/R*M :=
    P.stationProbeBalance hχ hz hJu hRu hAu hRv hAv U V
  rw [hCharge, hBalance]
  have h := hGroup.unique hScalar
  rw [sub_eq_iff_eq_add.mp h]
  field_simp [(QG.Geometry.gamma_pos c).ne', (show 0 < R from P.rim_pos).ne']
  ring

end QG.Scalar.Laboratory
