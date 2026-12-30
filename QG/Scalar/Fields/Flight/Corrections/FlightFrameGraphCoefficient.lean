import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameFlatCoefficient
import QG.Scalar.Geometry.Dirichlet.FourierTest

/-! Pull the decaying part of an analytic density coefficient back
to the stationary graph. The radius is chosen before the family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily

theorem flight_frame_graph_coefficient {c : Constants} (B : StationaryEnergy c)
    (F : DensityValues → ℝ)
    (hF : ContinuousAt (fun z => F (DensityValues.ofCoords z)) flatValues.coords)
    (h : Coefficient (fun z x => F (fieldValues c z x))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      FlightFrameCoefficient I (fun t x =>
        F (baseDensityValues c (y t) (B.lift (y t)) x) - F flatValues) := by
  obtain ⟨u,hu,_,he⟩ := flight_frame_flat_coefficient c F hF h
  let g (q : Phase) : FieldInput := (q,B.w q)
  have hg : AnalyticAt ℝ g 0 :=
    analyticAt_id.prod (B.graph_analytic 0 (Metric.mem_ball_self B.positive))
  have hz : g 0 = 0 := Prod.ext rfl B.graph_zero
  have hc : AnalyticAt ℝ (u ∘ g) 0 := hu.comp_of_eq hg hz
  have ht : Tendsto g (𝓝 0) (𝓝 0) := hz ▸ hg.continuousAt.tendsto
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually_analyticAt.and (ht.eventually he))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min B.positive hδ))] with r hr
  intro I y hy hcoords
  let q (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (y p.1))
  have hq : ContDiffOn ℝ ∞ q (I ×ˢ univ) :=
    translated_family_coordinates (fun t h => (hy t h).1) hcoords 2
  have hsmall (p : E × Space3) (hp : p ∈ I ×ˢ univ) : dist (q p) 0 < δ := by
    rw [dist_zero_right]
    refine (coordinates_norm_le_xNorm (X_translate ((hy p.1 hp.1).1 2) _)).trans_lt ?_
    rw [xNorm_translate]
    exact (hy p.1 hp.1).2.trans_lt (lt_min_iff.mp hr).2
  refine ⟨(u ∘ g) ∘ q,?_,?_⟩
  · exact fun p hp =>
      ((hh (hsmall p hp)).1.contDiffAt.comp_contDiffWithinAt p (hq p hp))
  intro t hti x z
  have hyB : inBall B.radius (y t) :=
    ⟨(hy t hti).1 2,(hy t hti).2.trans_lt (lt_min_iff.mp hr).1⟩
  have hv := (hh (hsmall (t,x) ⟨hti,mem_univ _⟩)).2 z
  dsimp only [Function.comp_apply,q,g] at hv ⊢
  conv_lhs at hv => rw [fieldValues_eq_baseDensityValues c (smoothEnergy_translate (hy t hti).1 (-x)),
    B.graph_translate hyB x,realizeAux_shift,baseDensityValues_shift]
  change scalarValue z (u (coordinates 2 (DS.translate (-x) (y t)),
    B.w (coordinates 2 (DS.translate (-x) (y t))))) =
    F (baseDensityValues c (y t) (realizeAux (B.w (coordinates 2 (y t)))) (z+x)) - _
  rw [hv,add_sub_cancel_left]

end QG.Scalar.Fields
