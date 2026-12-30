import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalarShift
import QG.Scalar.Fields.Peierls.WaitChartFamily

/-! The free and stationary scalar variations on a translated chart. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private stationaryGraph_tangent_translate from QG.Scalar.Fields.Slices.SliceSourcedSpacetime

def flightFrameTimeGraph (B : StationaryEnergy c) (i : Slot) (z : Amp) :
    Phase →L[ℝ] ScalarCompletion 2 :=
  flightFrameTimeScalar i (fderiv ℝ B.w (coordinates 2 z))

def flightFrameTimeValue (B : StationaryEnergy c) (i : Slot) (z v : Amp) : Function3 :=
  scalarDerivativeBCF [] (by simp) (flightFrameTimeGraph B i z (coordinates 2 v))

theorem flight_frame_time_graph (B : StationaryEnergy c)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      flightFrameTimeGraph B i (DS.translate (-p.2) (y p.1))) (I ×ˢ univ) := by
  let z (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (y p.1))
  have hz : ContDiffOn ℝ ∞ z (I ×ˢ univ) :=
    translated_family_coordinates (fun t ht => (hy t ht).2) hc 2
  have hb : MapsTo z (I ×ˢ univ) (Metric.ball 0 B.radius) := by
    intro p hp
    exact reading_coordinates_ball B ⟨X_translate (hy _ hp.1).1.1 _,by
      rw [xNorm_translate]; exact (hy _ hp.1).1.2⟩
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ B.w) (Metric.ball 0 B.radius) :=
    fun q hq => ((B.graph_analytic q hq).contDiffAt (n := ∞) |>.fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  cases i with
  | inl i => exact contDiffOn_const
  | inr i => exact contDiffOn_const.clm_comp (hd.comp hz hb)

theorem flight_frame_time_value_shift (B : StationaryEnergy c)
    {z v : Amp} (hz : inBall B.radius z) (hv : SmoothEnergy v) (i : Slot) (x r : Space3) :
    flightFrameTimeValue B i (DS.translate (-x) z) (DS.translate (-x) v) r =
      flightFrameTimeValue B i z v (r+x) := by
  cases i with
  | inl i =>
    exact (positionInput_apply (smoothEnergy_translate hv (-x)) i r).trans
      ((position_translate_neg v i x r).trans (positionInput_apply hv i (r+x)).symm)
  | inr i =>
    simp only [flightFrameTimeValue,flightFrameTimeGraph,flightFrameTimeScalar,
      ContinuousLinearMap.comp_apply,stationaryGraph_tangent_translate B hz (hv 2) x,slot_shift]
    exact scalarValue_shift x r _

theorem flight_frame_time_value_smooth (B : StationaryEnergy c)
    {z v : Amp} (hz : inBall B.radius z) (hs : SmoothEnergy z)
    (hv : SmoothEnergy v) (i : Slot) :
    ContDiff ℝ ∞ (flightFrameTimeValue B i z v) := by
  let y := fun _ : ℝ => z
  have hy : ∀ t ∈ (univ : Set ℝ), inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    fun _ _ => ⟨hz,hs⟩
  have hg := flight_frame_time_graph B hy (fun m => contDiffOn_const (c := coordinates m z)) i
  rw [univ_prod_univ,contDiffOn_univ] at hg
  have hC : ContDiff ℝ ∞ (fun x => coordinates 2 (DS.translate (-x) v)) :=
    contDiff_infty.mpr (fun n => contDiff_coordinates_translate_neg hv 2 n)
  have ht := (scalarValue 0).contDiff.comp
    ((hg.comp (contDiff_const (c := (0:ℝ)) |>.prodMk contDiff_id)).clm_apply hC)
  refine contDiffOn_univ.mp (ht.contDiffOn.congr ?_)
  intro x _
  change flightFrameTimeValue B i z v x =
    flightFrameTimeValue B i (DS.translate (-x) z) (DS.translate (-x) v) 0
  rw [flight_frame_time_value_shift B hz hv,zero_add]

end QG.Scalar.Fields
