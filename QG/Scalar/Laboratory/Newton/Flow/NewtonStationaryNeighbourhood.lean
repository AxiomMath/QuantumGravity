import QG.Scalar.Laboratory.Newton.Flow.NewtonStationaryExtension

/-! Stationary scaling on an open strong neighbourhood. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private stationaryScaleRegion stationaryScaleRegion_isOpen
  from QG.Scalar.Laboratory.Newton.Flow.NewtonStationaryExtension

set_option autoImplicit false

/-- The strong and weak strict bounds persist on a neighbourhood, so the
stationary scaling equality can be differentiated on the strong phase. -/
theorem newton_stationary_neighbourhood {c : Constants} (E : StationaryEnergy c)
    {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) (hr : 3 * Real.sqrt (c.mass * a) < E.radius)
    {x : ↥freeSpace}
    (hx : Real.sqrt (Fintype.card Component) * ‖x‖ < Real.sqrt (c.mass * a) / 4)
    (hu : s * weakNorm x ^ 2 < 2 * (c.mass * a)) :
    ∀ᶠ z in 𝓝 x, E.e (newtonPhaseDilation (zero_lt_one.trans_le hs) z : Phase) = s * E.e (z : Phase) := by
  have hMem : x ∈ stationaryScaleRegion c a s := ⟨hx, hu⟩
  filter_upwards [(stationaryScaleRegion_isOpen c a s).mem_nhds hMem] with z hz
  exact newton_stationary_scale_strong E ha hs hr hz.1 hz.2

end QG.Scalar.Laboratory
