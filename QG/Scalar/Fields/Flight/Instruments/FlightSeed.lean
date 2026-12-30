import QG.Scalar.Fields.Flight.Optics.FlightCarrier
import QG.Scalar.Fields.Flight.Instruments.FlightPrior
import QG.Scalar.Fields.Flight.Instruments.FlightPriorData
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices

/-! A size cap before the prior selection secures all weighted data
bounds, including the entire closed signed range of launch dates. -/

noncomputable section
open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations
open _root_.QG.Scalar.Geometry (EinsteinFlow)
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The cap is fixed before b and the prior. The scalar satisfies
finite speed on the physical solution and the tensor vanishes by
orthogonal covariance, transversality and trace freedom. -/
theorem flight_seed_good {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (htime : e.time ≤ G.time)
    {χ : Test} (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), d < min e.small (e.time / τ) ∧
      ∀ {b : ℝ} {p : Param} (B : SeedBox e hχ b τ p),
        (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) ≤ d) →
        Canonical.GoodFamily e
          ((fun q : Param × ℝ => [(B.z q.1,q.2)]) '' (Metric.closedBall p B.r ×ˢ Icc (-τ) τ)) := by
  obtain ⟨d₀,hd₀,hs,R,hR⟩ := flight_scalar_carrier G hχ
  have he := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ)
  let d := min d₀ (min e.small (e.time / τ) / 2)
  have hd : 0 < d := lt_min hd₀ (half_pos he)
  have hds : d ≤ d₀ := min_le_left _ _
  have hdc : d < min e.small (e.time / τ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self he)
  have hdSmall : d < e.small := hdc.trans_le (min_le_left _ _)
  have hWindow : τ*d < e.time := by
    rw [mul_comm]
    exact (lt_div_iff₀ hτ).mp (hdc.trans_le (min_le_right _ _))
  have heτ : τ ≤ e.time / d := (le_div_iff₀ hd).mpr hWindow.le
  have hgτ := heτ.trans (div_le_div_of_nonneg_right htime hd.le)
  refine ⟨d,hd,hdc,?_⟩
  intro b p B hSize
  refine flight_prior_good B hd hdSmall hSize hWindow hτ
    (flight_prior_data B G hFlow ⟨hd,hds.trans hs⟩ hSize hgτ ?_)
  refine ⟨R + 5 * (1 + τ),?_⟩
  intro θ hθ t ht y i r hr
  obtain ⟨_,hz,_⟩ := B.raw θ (B.covers hθ)
  have hT := abs_le.mpr ht
  rcases i with ⟨j,k⟩ | ⟨⟩
  · have hEd : d ∈ Ioc 0 e.small := ⟨hd,hdSmall.le⟩
    have hEt := hT.trans heτ
    have hStart := Canonical.CarrierLabels.smoothLabels c (B.z θ)
    have hSmooth := ((e.evolution _ d hStart (hSize θ hθ) hEd).1.2 t (abs_le.mp hEt)).2.1
    have hScalar := (QG.Scalar.Laboratory.facePast_radialFreeData_of_orthogonal hSmooth
      (fun U => QG.Scalar.Laboratory.facePast_seed_flow_orthogonal e U hχ hz hEd (hSize θ hθ) hEt)).1
    have hS : ScalarOnly y := by
      rw [hFlow] at hScalar
      exact hScalar
    obtain ⟨h₁,h₂⟩ := scalar_tensor_fields hS j k
    change position y (tt j k) r = 0 ∧ velocity y (tt j k) r = 0
    rw [h₁,h₂]
    exact ⟨rfl,rfl⟩
  · exact hR hz (hSize θ hθ) ⟨hd,hds⟩ (hT.trans hgτ) r (by linarith only [hT,hr])

end QG.Scalar.Fields
