import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRelog
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMatrixFit

/-! Reapply the leading normalization on the two-direction
expansion, using its actual exponential on the signed chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

local notation "Op" => FourierLp →L[ℂ] FourierLp

theorem flight_frame_time_positive_fit {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    {Y : Time → ℝ → Space3 → Space3 → Slots}
    (hY : ∀ i, FlightFrameTimeFit K (fun t l y k => Y t l y k i)) :
    ∃ X : Time → ℝ → Space3 → Space3 → Slots,
      (∀ i, FlightFrameTimeFit K (fun t l y k => X t l y k i)) ∧
      ∀ t ∈ K, ∀ l y k, V (X t l y k) =
        NormedSpace.exp (pilotGrazingLogOp (p t)) (V (Y t l y k)) := by
  obtain ⟨A,hA,h⟩ := flight_frame_time_relog hU hV hVU hI hp
  let X := fun t l y k i => (∑ j, A false i j t (Y t l y k j)) +
    ∑ j, A true i j t (flightFrameJ (Y t l y k j))
  refine ⟨X,?_,fun t ht l y k => (h t (hKI ht) (Y t l y k)).symm⟩
  intro i
  unfold X
  apply FlightFrameTimeFit.add
  · apply FlightFrameTimeFit.sum
    intro j _
    obtain ⟨_,_,ha⟩ := hA false i j
    exact (hY j).expand hI hK hKI ha
  apply FlightFrameTimeFit.sum
  intro j _
  obtain ⟨_,_,ha⟩ := hA true i j
  exact ((hY j).mirror hK).expand hI hK hKI ha

end QG.Scalar.Fields
