import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! On the widening, the original diamond time supplies the smallness
parameter for the selected physical flow separately at each date. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Measurements.Stations
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false

theorem flight_frame_domain {c : Constants} (F : EinsteinFlow c) {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hFlow : e.flow = F.flow) (hSize : e.small ≤ F.size)
    (hTime : e.time ≤ F.time) (θ : Param) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    inBall F.gradient.radius (e.flow (energyData c (B.z θ)) t) := by
  have hSlab : t ∈ (B.D θ).slab := (B.slab θ).symm ▸ ht
  obtain ⟨δ,hδ,hz,hb,hd⟩ := diamond_regular_date hSlab
  have hStart : Canonical.restart e [(B.z θ, 0)] 0 = energyData c (B.z θ) := by
    simp [Canonical.restart, Canonical.follow]
  rw [hStart] at hz hb
  have hw : |t| ≤ F.time / δ := hd.trans (div_le_div_of_nonneg_right hTime hδ.1.le)
  have hBall := ((F.dynamics hz hb ⟨hδ.1,hδ.2.trans hSize⟩).1.2 t (abs_le.mp hw)).1
  rw [hFlow]
  exact ⟨hBall.1,hBall.2.trans_le F.subset⟩

end QG.Scalar.Fields
