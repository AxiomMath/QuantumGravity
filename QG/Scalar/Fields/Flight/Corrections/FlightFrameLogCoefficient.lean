import QG.Scalar.Fields.Flight.Corrections.FlightFrameScalarLog
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCoefficient

/-! The physical logarithm in the translated Dirichlet algebra.
The radius and the representative are uniform in the spatial point. -/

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

private theorem coefficient_log (hf : Coefficient f) (h : 0 < f 0 0) :
    Coefficient (fun t x => Real.log (f t x)) := by
  obtain ⟨a,u,ha,hu,h0,he⟩ := hf
  have hp : 0 < a 0 := by simpa [he.self_of_nhds 0,h0] using h
  let w := fun t => (a t)⁻¹ • u t
  have hw : AnalyticAt ℝ w 0 := (ha.inv hp.ne').smul hu
  have hw0 : w 0 = 0 := by simp [w,h0]
  obtain ⟨r,hr0,hr,hlog⟩ := flight_frame_scalar_log
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.continuousAt.tendsto
  let P := scalarDerivativeBCF [] (by simp)
  have hb : ∀ᶠ t in 𝓝 0, ‖P (w t)‖ < 1 :=
    (P.continuous.continuousAt.comp hw.continuousAt).norm.tendsto.eventually_lt_const
      (by simp [hw0])
  refine ⟨fun t => Real.log (a t),fun t => r (w t),(analyticAt_id.log hp).comp ha,
    hr.comp_of_eq hw hw0,by simp only [hw0,hr0],?_⟩
  filter_upwards [he,ht.eventually hlog,hb,ha.continuousAt.eventually_ne hp.ne']
    with t hE hL hP hn x
  have hprod : f t x = a t * (1+scalarValue x (w t)) := by
    rw [hE]
    simp only [w,map_smul,smul_eq_mul]
    field_simp
  have hx : |scalarValue x (w t)| < 1 := ((P (w t)).norm_coe_le_norm x).trans_lt hP
  have hpos : 0 < 1+scalarValue x (w t) := by linarith [(abs_lt.mp hx).1]
  rw [hprod,Real.log_mul hn hpos.ne',hL]

theorem flight_frame_log_coefficient {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      FlightFrameCoefficient I (fun t x =>
        Real.log ((baseDensityValues c (y t) (B.lift (y t)) x).metric 0 0)) := by
  let F := fun H : DensityValues => Real.log (H.metric 0 0)
  have hM : Continuous (fun z : ValueCoordinates => (DensityValues.ofCoords z).metric 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst)
  have hF : ContinuousAt (fun z => F (DensityValues.ofCoords z)) flatValues.coords :=
    hM.continuousAt.log (show (1 : ℝ) ≠ 0 from one_ne_zero)
  have h : Coefficient (fun z x => F (fieldValues c z x)) :=
    coefficient_log ((fieldValueFamily c).metric 0 0) (by rw [fieldValues_zero]; exact zero_lt_one)
  have h0 : F flatValues = 0 := Real.log_one
  filter_upwards [flight_frame_graph_coefficient (E := E) B F hF h] with r hr
  intro I y hy hcoords
  simpa only [h0,sub_zero] using hr hy hcoords

end QG.Scalar.Fields
