import QG.Scalar.Measurements.NullFaces.Curvature.StationEvenShift

/-! Transport of the even Bondi master read between matching chart germs. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Matching chart and background germs give the same even master read of a common source. -/
theorem stationEvenChart {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P R : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} (hq : P.q =ᶠ[𝓝 a] R.q)
    (hk : P.fields.k =ᶠ[𝓝 a] R.fields.k) (hv : P.fields.V =ᶠ[𝓝 a] R.fields.V)
    (hφ : P.fields.φ =ᶠ[𝓝 a] R.fields.φ)
    (H : Harmonics) (W : Source) (j : ModeIndex) (hj : j.type ≠ .odd) :
    seedMasterBondiWave P hχ hz true H W j a = seedMasterBondiWave R hχ hz true H W j a := by
  simpa only [add_zero, Prod.mk.eta] using stationEvenShift P R hχ hz (a := a) (s := 0)
    (by simpa only [add_zero, Prod.mk.eta] using hq)
    (by simpa only [add_zero, Prod.mk.eta] using hk)
    (by simpa only [add_zero, Prod.mk.eta] using hv)
    (by simpa only [add_zero, Prod.mk.eta] using hφ) H W j hj

end QG.Scalar.Measurements.Stations
