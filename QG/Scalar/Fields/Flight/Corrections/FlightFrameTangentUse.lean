import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakCorrections
import QG.Scalar.Fields.Flight.Corrections.FlightFrameStageIterate

/-! Restrict a single uniform weak velocity test to either launch
set and to the actual time interval of the pilot. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Time" => Param × ℝ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

open Metric QG.Scalar.Binding.PressureFillingGateCovariance
open scoped Matrix
attribute [local instance] flightFrameTopology frameTangentTopology
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Factor" => (FrameOp) × (FrameOp)

variable {B : SeedBox e hχ b τ center}

theorem flight_frame_tangent_use {F : EinsteinFlow c} (J : SeedPilotAnnulus B)
    {I K : Set (Time)} (hKI : K ⊆ I) {Z : Set Param}
    (hZ : Z ×ˢ Icc (-(τ/2)) (τ/2) ⊆ K)
    {n N r : ℕ} {g : Fin n → Param → ℝ → Factor} {V : In}
    {G : Component → Component → Fin (N+1) → Time → Symbol}
    {p : Time → Function3} {T : Time → PairOp}
    (hT : ∀ t ∈ I, ∀ A A' : FrameOp, FlightFrameLogKernel (p t) A →
      FlightFrameLogKernel (fun z => fderiv ℝ (fun q => p q z) t (0,1)) A' →
      T t = NormedSpace.exp (flightFrameTangentOp (-A) (-A')))
    (hPrice : ∃ m : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l k m (u i) L) →
      let w := T t (flightFrameWalk g t
        (V u,-Complex.I • V (flightFrameGeneratorOp l (flightFrameFrequency F χ t)
          (fun i j a => G i j a t) u)))
      let y := F.flow (energyData c (seedLabel c χ t.1)) t.2
      FlightFrameWeak c y (F.base.lift y)
        (flightFrameRestore c l w.1) (flightFrameRestore c l w.2) (C*L*(l⁻¹)^(2*r+20))) :
    PilotGrazingTangentLoad F J Z (pilotGrazingCorrections g) V G r p FlightFrameWeak := by
  obtain ⟨m,C,hC,h⟩ := hPrice
  refine ⟨m,?_⟩
  intro L hL
  refine ⟨C*L,one_le_mul_of_one_le_of_one_le hC hL,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with l hl
  intro θ hθ t ht k hk hk' A A' hA hA' u hu
  have hTime : |t| ≤ τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (J.cap.le.trans (min_le_right ..))
  have he : (θ,t) ∈ K := hZ ⟨hθ,abs_le.mp hTime⟩
  have hTest := h (θ,t) he hl k hk hk' (zero_le_one.trans hL) hu
  rw [hT (θ,t) (hKI he) A A' hA hA'] at hTest
  exact hTest

end QG.Scalar.Fields
