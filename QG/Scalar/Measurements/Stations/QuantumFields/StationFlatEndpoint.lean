import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarModes
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarLapseRim
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarVector
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarPole

/-! The mixed Komar correction at the marked vacuum rim. -/

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ a : ℝ} {χ : Test}

/-- A compact first source suffices. There is no rim condition on the
second source, which will represent an arbitrary annular probe. -/
theorem stationFlat_endpoint (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
      let u := movePoints D.g D.field (Au-Ru) U.ξ
      let v := movePoints D.g D.field (Av-Rv) V.ξ
      HasSum (fun j => if j.type = .scalar then 0 else
        stationFluxMode D u j D.rim * tensorT (stationFluxMode D v j) D.rim)
        (-stationGraphCharge D 0 v U.ξ b) := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v
  have hRim := stationGraphCharge_rim P hχ hz hJu hRu hAu hRv hAv
    U.gauge V.gauge U.bondi V.bondi
  have hShift := P.signedGreen_flatKomarRim hχ hz hJu hRu hAu hRv hAv U V
  have hVector := P.signedGreen_flatKomarVector hχ hz hJu hRu hAu hRv hAv U V
    (P.signedGreen_flatRicciLapse_zero hχ hz hRv hAv V)
  rw [hRim,hShift,hVector]
  exact P.signedGreen_flatKomarModes hχ hz hRu hAu hRv hAv U V

end QG.Scalar.Measurements.Stations
