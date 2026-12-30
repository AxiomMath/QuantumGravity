import QG.Scalar.Fields.Flight.Corrections.FlightFrameDiagonalMap
import QG.Scalar.Fields.Flight.Screen.FlightFrameSlab
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSumSlope

/-! The value and norm derivative of any admissible leading exponent
are screened convolutions by the corresponding coefficient and its
date derivative. One may use spectra with arbitrarily many moments. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped InnerProductSpace ContDiff

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Point" => (Param × ℝ) × Space3
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

open scoped BoundedContinuousFunction
open private hasDerivAt_timeSlice from QG.Scalar.Fields.Flight.Corrections.FlightFrameSumSlope

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

private theorem frame_log_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} {u : ℝ → E} {v : E} {Y : ℝ → F}
    (P : E →L[ℝ] F) (hu : HasDerivAt u v t) (h : Y =ᶠ[𝓝 t] P ∘ u) :
    DifferentiableAt ℝ Y t ∧ deriv Y t = P v := by
  have hd : HasDerivAt Y (P v) t :=
    (P.hasFDerivAt.comp_hasDerivAt t hu).congr_of_eventuallyEq h
  exact ⟨hd.differentiableAt,hd.deriv⟩

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

local instance logSlopeOpSpace : NormedSpace ℝ (FrameOp) := inferInstance
local instance logSlopeOpModule : Module ℝ (FrameOp) := inferInstance

def FlightFrameLogKernel (p : Function3) (A : FrameOp) : Prop :=
  ∀ d : Component → Space3 → ℂ, (∀ a, Measurable (d a) ∧ Integrable (d a)) →
    (∀ a z, radialAngularInverse (d a) z = ((flightFrameScale a * p z : ℝ) : ℂ)) →
    FlightFrameKernel d A

theorem flight_frame_log_slope {I : Set (Param × ℝ)} (hI : IsOpen I)
    {p : Param × ℝ → Function3} (hp : FlightFrameCoefficient I p)
    {B : SeedBox e hχ b τ center} {θ : Param} {D δ : ℝ} {Y : ℝ → FrameOp}
    (hY : ∀ s, |s| < δ → FlightFrameLogAt B θ s D (Y s))
    (he : ∀ s, |s| < δ → (θ,s) ∈ I ∧ ∀ z : Space3, z ≠ 0 →
      p (θ,s) z = Real.log ((B.A θ).ψ (s,‖z‖)^4))
    {t : ℝ} (ht : |t| < δ) :
    DifferentiableAt ℝ Y t ∧ FlightFrameLogKernel (p (θ,t)) (Y t) ∧
      FlightFrameLogKernel (fun z => fderiv ℝ (fun q => p q z) (θ,t) (0,1)) (deriv Y t) := by
  obtain ⟨P,hP⟩ := flight_frame_diagonal_map
  obtain ⟨u,hu,hRep⟩ := hp.uniform hI
  have hEq (s) (hs : |s| < δ) : Y s = P (u (θ,s)) := by
    obtain ⟨_,d,hd,hSpec,_,hK,_⟩ := hY s hs
    obtain ⟨hz,hp'⟩ := he s hs
    have hA : FlightFrameKernel d (P (u (θ,s))) := by
      apply hP _ _ hd
      intro a z hne
      rw [(hRep _ hz).1,hp' z hne]
      exact hSpec a z hne
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hK v,hA v] with k hk ha
    exact hk.trans ha.symm
  have hz := (he t ht).1
  have hNear : Y =ᶠ[𝓝 t] fun s => P (u (θ,s)) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono hEq
  obtain ⟨hD,hd⟩ := frame_log_deriv (F := FrameOp) P (hasDerivAt_timeSlice hI hz hu) hNear
  refine ⟨hD,?_,?_⟩
  · rw [hEq _ ht]
    intro d hd h
    apply hP _ _ hd
    intro a z _
    rw [(hRep _ hz).1]
    exact h a z
  rw [hd]
  intro d hd h
  apply hP _ _ hd
  intro a z _
  rw [(hRep _ hz).2]
  exact h a z

end QG.Scalar.Fields
