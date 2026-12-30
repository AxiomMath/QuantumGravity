import QG.Scalar.Fields.Flight.Screen.FlightFrameMultiplier
import QG.Scalar.Fields.Flight.Screen.FlightFrameLogarithm
import QG.Scalar.Fields.Flight.Screen.FlightFrameMetricRate

/-! Operator norm derivative of the leading physical exponent
on the whole compact signed strip, with the prescribed value at zero. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped BoundedContinuousFunction Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

private theorem frame_derivative_on_image {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) :
    ∃ L ≥ (0:ℝ), ∀ {g : ℝ → E} {Y : ℝ → F} {t : ℝ},
      DifferentiableAt ℝ g t → (∀ᶠ s in 𝓝 t, Y s = P (g s)) →
      DifferentiableAt ℝ Y t ∧ ‖deriv Y t‖ ≤ L * ‖deriv g t‖ := by
  refine ⟨‖P‖,norm_nonneg _,?_⟩
  intro g Y t hg he
  have h : HasDerivAt Y (P (deriv g t)) t :=
    (P.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).congr_of_eventuallyEq he
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv]
  exact P.le_opNorm _

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

theorem flight_frame_leading_rate (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {d : ℝ} (hd : d < τ) :
    ∃ H ≥ (1:ℝ), ∀ {θ : Param}, θ ∈ K → ∀ {Y : ℝ → FrameOp} {D : ℝ},
    (∀ t, |t| < d → FlightFrameLogAt B θ t D (Y t)) →
    ∀ t, |t| < d → DifferentiableAt ℝ Y t ∧ ‖deriv Y t‖ ≤ H := by
  let I := Ioo (-d) d
  have hI : IsOpen I := isOpen_Ioo
  have hTime : Icc (-d) d ⊆ Ioo (-τ) τ := Icc_subset_Ioo (neg_lt_neg hd) hd
  have hSet := prod_mono hIn hTime
  obtain ⟨δ,hδ,_,_,hFloor⟩ := flight_frame_slab B E hLift hRadius
    (hK.prod isCompact_Icc) hSet
  obtain ⟨C,_,f,hf⟩ := flight_frame_metric_rate B E hLift hRadius
    (hK.prod isCompact_Icc) hSet
  obtain ⟨P,hP⟩ := flight_frame_multiplier
  obtain ⟨L,hL,hPrice⟩ := frame_derivative_on_image (E := Space3 →ᵇ ℝ) (F := FrameOp) P
  refine ⟨max 1 (L*(δ⁻¹*C)),le_max_left ..,?_⟩
  intro θ hθ Y D hY
  have hMetric (t) (ht : t ∈ I) := hf θ t ⟨hθ,Ioo_subset_Icc_self ht⟩
  have hMin (t) (ht : t ∈ I) (z : Space3) : δ ≤ 1 + f θ t z := by
    rw [← (hMetric t ht).2.2]
    exact ((hFloor (θ,t) ⟨hθ,Ioo_subset_Icc_self ht⟩).2.1 z).1
  obtain ⟨g,hg⟩ := flight_frame_logarithm hI (fun s hs => (hMetric s hs).1) hδ hMin
  have hEq (s) (hs : s ∈ I) : Y s = P (g s) := by
    refine (hP (hY s (abs_lt.mpr hs)) (g s) ?_).symm
    intro z hz
    rw [(hg s hs).2.1 z,← (hMetric s hs).2.2]
    exact congrArg Real.log ((flight_frame_halo B θ (hTime (Ioo_subset_Icc_self hs))).2.2 z hz).1
  intro t ht
  have ht' : t ∈ I := abs_lt.mp ht
  have hLocal : ∀ᶠ s in 𝓝 t, Y s = P (g s) := by
    filter_upwards [hI.mem_nhds ht'] with s hs
    exact hEq s hs
  obtain ⟨hdiff,hRate⟩ := hPrice (Y := Y) (g := g) (hg t ht').1 hLocal
  refine ⟨hdiff,?_⟩
  exact hRate.trans ((mul_le_mul_of_nonneg_left
    ((hg t ht').2.2.trans (mul_le_mul_of_nonneg_left (hMetric t ht').2.1 (inv_nonneg.mpr hδ.le)))
    hL).trans (le_max_right ..))

theorem flight_frame_derivative (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {θ : Param} (hθ : θ ∈ B.V ∩ {θ : Param | 0 < θ.1}) {d D : ℝ} (hd : d < τ)
    {Y : ℝ → FrameOp} (hY : ∀ t, |t| < d → FlightFrameLogAt B θ t D (Y t)) :
    ∀ t, |t| < d → DifferentiableAt ℝ Y t := by
  obtain ⟨_,_,h⟩ := flight_frame_leading_rate B E hLift hRadius
    isCompact_singleton (singleton_subset_iff.mpr hθ) hd
  exact fun t ht => (h (mem_singleton θ) hY t ht).1

end QG.Scalar.Fields
