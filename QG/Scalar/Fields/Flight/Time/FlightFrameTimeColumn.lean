import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLog
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchState
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdered
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedShift
import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentInverse

/-! Exact time derivative of the ordered inverse on the incident column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)


open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

theorem flight_frame_time_column {c : Constants} (F : EinsteinFlow c) (χ : Test)
    {n N : ℕ} {I : Set (Time)} (hI : IsOpen I) {p : Time → Function3}
    (hp : FlightFrameCoefficient I p) {P : Fin n → Time → Space3 → Space3 → Mat}
    {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    (V : In) (G : Component → Component → Fin (N+1) → Time → Symbol)
    {θ : Param} {t : ℝ} (ht : (θ,t) ∈ I) :
    let a := pilotGrazingCorrections g θ
    let Y := fun s => pilotGrazingLogOp (p (θ,s))
    let W := fun s => flightFrameInverse (Y s) (a.map fun f => f s)
    DifferentiableAt ℝ W t ∧
    (∀ v, W t v = stationWaveUndo (Y t) (a.map fun f => f t) v) ∧
    ∀ (l : ℝ) (u : Slots),
      let w := V (flightFrameGeneratorOp l (flightFrameFrequency F χ (θ,t))
        (fun i j r => G i j r (θ,t)) u)
      pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p (θ,t) l u =
        (W t (V u), deriv W t (V u) + W t (-Complex.I • w)) := by
  intro a Y W
  have hd : DifferentiableAt ℝ Y t ∧ deriv Y t =
      pilotGrazingLogOp (fun x => fderiv ℝ (fun q => p q x) (θ,t) (0,1)) :=
    flight_frame_time_log hI hp ht
  have ha (f) (hf : f ∈ a) : DifferentiableAt ℝ (fun s => (f s).1) t ∧
      DifferentiableAt ℝ (fun s => (f s).2) t := by
    change f ∈ (List.finRange n).reverse.map (fun i => g i θ) at hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,estimate⟩ := pilotGrazingQuantizedShift hI isCompact_singleton
      (singleton_subset_iff.mpr ht) zero_le_one (Nat.succ_pos _) (hg i)
    obtain ⟨_,h₁,h₂,_⟩ := estimate θ t (mem_singleton _)
    exact ⟨h₁,h₂⟩
  refine ⟨(flight_frame_tangent_inverse hd.1 a ha 0 0).1,
    fun v => frame_inverse_apply _ _ v,?_⟩
  intro l u w
  have he := (flight_frame_tangent_inverse hd.1 a ha (V u) (-Complex.I • w)).2
  rw [hd.2] at he
  exact he.symm

end QG.Scalar.Fields
