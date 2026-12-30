import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGraph
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeComponents

/-! The spatial metric and shift of the stationary lift, and their chart variations. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {y : E → Amp}

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily

theorem flight_frame_ward_profile_data (B : StationaryEnergy c)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) :
    (∀ i j : Axis, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      spatialMetric c (y p.1) (B.lift (y p.1)) p.2 i j) (I ×ˢ univ)) ∧
    ∀ i : AuxiliarySlot, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      auxiliarySlot (B.lift (y p.1)) i p.2) (I ×ˢ univ) := by
  refine ⟨fun i j => (stationarySlice_family_contDiffOn B hy hc).1 i.succ j.succ, ?_⟩
  intro i
  let P (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (y p.1))
  have hP : ContDiffOn ℝ ∞ P (I ×ˢ univ) :=
    translated_family_coordinates (fun t ht => (hy t ht).2) hc 2
  have hBall : MapsTo P (I ×ˢ univ) (Metric.ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hy p.1 hp.1).1.1 _, by
      rw [xNorm_translate]
      exact (hy p.1 hp.1).1.2⟩
  have hGraph : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
  let read : Auxiliary 2 →L[ℝ] ℝ := (scalarValue 0).comp (slot i)
  refine (read.contDiff.comp_contDiffOn (hGraph.comp hP hBall)).congr ?_
  intro p hp
  change auxiliarySlot (B.lift (y p.1)) i p.2 =
    scalarDerivativeBCF [] (by simp) (slot i (B.w (P p))) 0
  rw [← congrFun (auxiliarySlot_realizeAux (B.w (P p)) i) 0]
  have hTranslate : B.w (P p) = auxShift p.2 (B.w (coordinates 2 (y p.1))) :=
    B.graph_translate (hy p.1 hp.1).1 p.2
  rw [hTranslate, auxiliarySlot_realizeAux_shift, zero_add]
  rfl

theorem flight_frame_time_metric_data (B : StationaryEnergy c)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (r : Space3) :
    let M := sliceChartMetricTangent c (coordinates 2 y,B.w (coordinates 2 y))
      (stationarySliceChartDirection B y v) r
    let Z := fun i => flightFrameTimeValue B i y v r
    let h := fun i j => Z (.inr (false,none)) * kr i j + c.kappa * Z (.inl (tt i j))
    (∀ i j : Axis, M i.succ j.succ = h i j) ∧
    ∀ j : Axis, M 0 j.succ = ∑ i : Axis, (h j i * (B.lift y).2.2 i r +
      spatialMetric c y (B.lift y) r j i * Z (.inr (true,some i))) := by
  intro M Z h
  let d := fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)
  have hAux (i : AuxiliarySlot) : Z (.inr i) = auxiliarySlot (realizeAux d) i r :=
    (congrFun (auxiliarySlot_realizeAux d i) r).symm
  have hPos (i : Component) : Z (.inl i) = position v i r := positionInput_apply hv i r
  let h' (i j : Axis) :=
    auxiliarySlot (realizeAux d) (false,none) r * kr i j + c.kappa * position v (tt i j) r
  have hh (i j : Axis) : h' i j = h i j := by
    simp only [h', h, ← hAux, ← hPos]
  have hComp := flight_frame_time_components c hy hv (B.w (coordinates 2 y)) d r
  change (∀ i j : Axis, M i.succ j.succ = h' i j) ∧
    ∀ j : Axis, M 0 j.succ = ∑ i : Axis, (h' j i * (B.lift y).2.2 i r +
      spatialMetric c y (B.lift y) r j i * auxiliarySlot (realizeAux d) (true,some i) r) at hComp
  simpa only [hh, ← hAux] using hComp

theorem flight_frame_time_profile_data (B : StationaryEnergy c)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) :
    (∀ i j : Axis, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      spatialMetric c (y p.1) (B.lift (y p.1)) p.2 i j) (I ×ˢ univ)) ∧
    ∀ i : Axis, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      (B.lift (y p.1)).2.2 i p.2) (I ×ˢ univ) := by
  obtain ⟨hMetric,hAux⟩ := flight_frame_ward_profile_data B hy hc
  exact ⟨hMetric,fun i => hAux (true,some i)⟩

end QG.Scalar.Fields
