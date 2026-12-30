import QG.Scalar.Geometry.Optical.Annulus
import QG.Scalar.Measurements.Stations.StationSelectedArrays

/-! Both physical optical families and their array estimates on the actual development. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {τ : ℝ}

/-- The analytic core precedes the smallness threshold. In particular the
threshold can be the minimum required by the occupied data word and the
survey. The comparison tests in the selected boxes belong to the same
marked development as the physical probes. -/
theorem stationPhysicalArrays (w : Field x) (hχ : Completion χ)
    {F : EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M) (hτ : 0 < τ) :
    ∃ U : Optical.Annulus e hχ τ, ∀ δ > (0:ℝ), StationChosenArrays w U hF hS hτ δ := by
  obtain ⟨U⟩ := Optical.annulus (e := e) hχ F hFlow hLift τ
  exact ⟨U,fun _ hδ => stationSelectedArrays w U hF hS hFlow hLift hRadius hGreen hτ hδ⟩

end QG.Scalar.Measurements.Stations
