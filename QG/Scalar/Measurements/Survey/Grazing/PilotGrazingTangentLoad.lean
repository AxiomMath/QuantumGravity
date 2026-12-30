import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRestored
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope

/-! The unit phase enters the Cartesian column before the real-linear tangent product. -/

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
local notation "Phase" => Space3 × Space3
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

def PilotGrazingTangentLoad {N : ℕ} (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (Z : Set Param)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (r : ℕ) (p : Time → Function3)
    (test : Constants → Amp → Aux → Amp → Amp → ℝ → Prop := FlightFrameResidual) : Prop :=
  ∃ m : ℕ, ∀ L ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
  ∀ β ∈ Z, ∀ t ∈ Icc 0 J.T, ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
  ∀ A A' : FrameOp, FlightFrameLogKernel (p (β,t)) A →
    FlightFrameLogKernel (fun z => fderiv ℝ (fun q => p q z) (β,t) (0,1)) A' →
    ∀ u : Slots, (∀ i, FlightFrameMoment l k m (u i) L) →
    let W := V (flightFrameGeneratorOp l (flightFrameFrequency F χ (β,t))
      (fun i j s => G i j s (β,t)) u)
    let d := fun q : ℝ → Factor => (deriv (fun s => (q s).1) t,deriv (fun s => (q s).2) t)
    let T := fun q : ℝ → Factor => flightFrameTangentOp (-flightFramePart (q t)) (-flightFramePart (d q))
    let w := NormedSpace.exp (flightFrameTangentOp (-A) (-A'))
        ((a β).foldl (fun z q => NormedSpace.exp (T q) z) (V u,-Complex.I • W))
    let f := F.flow (energyData c (seedLabel c χ β)) t
    test c f (F.base.lift f)
      (flightFrameRestore c l w.1) (flightFrameRestore c l w.2) (M*(l⁻¹)^(2*r+20))

theorem pilotGrazingTangentLoad {N r : ℕ} {F : EinsteinFlow c} {J : SeedPilotAnnulus B} {Z : Set Param}
    {a : Param → List (ℝ → Factor)} {V : In}
    {G : Component → Component → Fin (N+1) → Time → Symbol}
    {test : Constants → Amp → Aux → Amp → Amp → ℝ → Prop}
    {p : Time → Function3} {I : Set (Time)} (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (he : ∀ β ∈ Z, ∀ s, |s| < τ/2 → (β,s) ∈ I ∧ ∀ z : Space3, z ≠ 0 →
      p (β,s) z = Real.log ((B.A β).ψ (s,‖z‖)^4))
    (ha : ∀ β ∈ Z, ∀ t, |t| < τ/2 → ∀ g ∈ a β,
      DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t)
    (h : PilotGrazingTangentLoad F J Z a V G r p test)
    {Λ : Set ℂ} (hΛ : ∀ η ∈ Λ, ‖η‖ = 1) :
    PilotGrazingRestored F J Z a V G r Λ test := by
  obtain ⟨m, hMoment⟩ := h
  intro D _ E _
  refine ⟨m, ?_⟩
  intro L hL
  obtain ⟨M, hM, hLoad⟩ := hMoment L hL
  refine ⟨M, hM, ?_⟩
  filter_upwards [hLoad] with l load
  intro β hβ t ht k hk hk' Y hY P _ _ _ u hu W f η hη
  have hTime : |t| < τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt (J.cap.trans_le (min_le_right ..))
  obtain ⟨hDiff, hKernel, hSlope⟩ := flight_frame_log_slope hI hp hY (he β hβ) hTime
  have hColumn (i : Component) : FlightFrameMoment l k m ((η • u) i) L := by
    change FlightFrameMoment l k m (η • u i) L
    simpa only [hΛ η hη, one_mul] using (hu i).smul η
  let Q := flightFrameGeneratorOp l (flightFrameFrequency F χ (β,t)) (fun i j s => G i j s (β,t))
  have hGenerator : Q (η • u) = η • Q u := by
    funext i
    simp only [Q, flightFrameGeneratorOp, Pi.smul_apply, map_smul, smul_add, Finset.smul_sum]
    rw [smul_comm ((l : ℂ)^2) η]
  have hPosition : V (η • u) = η • V u := map_smul V η u
  have hVelocity : -Complex.I • V (Q (η • u)) = η • (-Complex.I • W) := by
    rw [hGenerator, map_smul]
    exact smul_comm (-Complex.I) η (V (Q u))
  let d := fun q : ℝ → Factor => (deriv (fun s => (q s).1) t,deriv (fun s => (q s).2) t)
  let T := fun q : ℝ → Factor => flightFrameTangentOp (-flightFramePart (q t)) (-flightFramePart (d q))
  let w := NormedSpace.exp (flightFrameTangentOp (-Y t) (-deriv Y t))
    ((a β).foldl (fun z q => NormedSpace.exp (T q) z) (V (η • u),-Complex.I • V (Q (η • u))))
  have hPair : (P t (η • V u), deriv P t (η • V u) + P t (η • (-Complex.I • W))) = w := by
    rw [← hPosition, ← hVelocity]
    exact (flight_frame_tangent_inverse hDiff (a β) (ha β hβ t hTime)
      (V (η • u)) (-Complex.I • V (Q (η • u)))).2
  have hFirst : P t (η • V u) = w.1 := congrArg Prod.fst hPair
  have hSecond : deriv P t (η • V u) + P t (η • (-Complex.I • W)) = w.2 :=
    congrArg Prod.snd hPair
  rw [hFirst, hSecond]
  exact load β hβ t ht k hk hk' (Y t) (deriv Y t) hKernel hSlope (η • u) hColumn


end QG.Scalar.Measurements.Stations
