import QG.Scalar.Fields.Flight.Columns.FlightFrameRateCoefficient

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

theorem flight_frame_rate_l2 {c : Constants} (B : StationaryEnergy c)
    {y : E → Amp} (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I)
    (hK : IsCompact K) (hKI : K ⊆ I) (i : RateIndex) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K,
      let p := fun x => (baseDensityRates c (y t) (B.lift (y t)) x).entry i
      MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C := by
  let z : E → Phase := coordinates 2 ∘ y
  let graph : E → FieldInput := fun t => (z t, B.w (z t))
  let R (t : E) := rateValue (fieldRate c i (graph t))
  have hz : ContinuousOn z I := (hcoords 2).continuousOn
  have hBall : MapsTo z I (Metric.ball 0 B.radius) :=
    fun t ht => reading_coordinates_ball B (hy t ht).1
  have hGraph : ContinuousOn B.w (Metric.ball 0 B.radius) :=
    fun q hq => (B.graph_analytic q hq).continuousAt.continuousWithinAt
  have hInput : ContinuousOn graph I := hz.prodMk (hGraph.comp hz hBall)
  have hR : ContinuousOn R I :=
    (rateValue.continuous.comp (fieldRate c i).continuous).comp_continuousOn hInput
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hR.mono hKI)
  refine ⟨max 0 D, le_max_left _ _, ?_⟩
  intro t ht
  dsimp only
  have hEq : ⇑(R t) =ᵐ[volume] fun x => (baseDensityRates c (y t) (B.lift (y t)) x).entry i :=
    fieldRate_ae c (hy t (hKI ht)).2 (B.w (z t)) i
  refine ⟨(Lp.memLp (R t)).ae_eq hEq, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hEq, ← Lp.norm_def]
  exact (hD t ht).trans (le_max_right _ _)

end QG.Scalar.Fields
