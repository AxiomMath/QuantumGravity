import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTangentLoad
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp

/-! The coupled tangent column determined by the common logarithmic kernels. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology Fields.frameTangentTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

/-- Apply the ordered tangent updates to the unit-phase position and velocity column. -/
def pilotGrazingMarchState {N : ℕ} (F : EinsteinFlow c) (χ : Test)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (p : Time → Function3) (t : Time) (l : ℝ) (u : Slots) :
    amplitudeSpace × amplitudeSpace :=
  let A := pilotGrazingLogOp (p t)
  let A' := pilotGrazingLogOp (fun z => fderiv ℝ (fun q => p q z) t (0,1))
  let W := V (flightFrameGeneratorOp l (flightFrameFrequency F χ t) (fun i j s => G i j s t) u)
  let d := fun q : ℝ → Factor => (deriv (fun s => (q s).1) t.2,deriv (fun s => (q s).2) t.2)
  let T := fun q : ℝ → Factor => flightFrameTangentOp (-flightFramePart (q t.2)) (-flightFramePart (d q))
  NormedSpace.exp (flightFrameTangentOp (-A) (-A'))
    ((a t.1).foldl (fun z q => NormedSpace.exp (T q) z) (V u,-Complex.I • W))

theorem pilotGrazingMarchState_load {N r : ℕ} {F : EinsteinFlow c} {J : SeedPilotAnnulus B}
    {Z : Set Param} {a : Param → List (ℝ → Factor)} {V : In}
    {G : Component → Component → Fin (N+1) → Time → Symbol}
    {p : Time → Function3} {I K : Set (Time)}
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hKI : K ⊆ I) (hZ : Z ×ˢ Icc (0:ℝ) J.T ⊆ K)
    (h : let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
         let v := pilotGrazingMarchState F χ a V G p
         ∃ m : ℕ, ∀ L ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
         ∀ t ∈ K, ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
         ∀ u : Slots, (∀ i, FlightFrameMoment l k m (u i) L) →
           FlightFrameWeak c (y t) (F.base.lift (y t))
             (flightFrameRestore c l (v t l u).1) (flightFrameRestore c l (v t l u).2)
             (M*(l⁻¹)^(2*r+20))) :
    PilotGrazingTangentLoad F J Z a V G r p FlightFrameWeak := by
  obtain ⟨m, hMoment⟩ := h
  refine ⟨m, fun L hL => ?_⟩
  obtain ⟨M, hM, hWeak⟩ := hMoment L hL
  refine ⟨M, hM, ?_⟩
  filter_upwards [hWeak] with l hWeak
  intro β hβ t ht k hk hk' A A' hA hA' u hu
  have hTime : (β,t) ∈ K := hZ ⟨hβ, ht⟩
  have hAt := hKI hTime
  rw [(pilotGrazingLogOp_kernel hI hp hAt).2 A hA,
    (pilotGrazingLogOp_kernel hI (hp.parameter hI (0,1)) hAt).2 A' hA']
  exact hWeak (β,t) hTime k hk hk' u hu

end QG.Scalar.Measurements.Stations
