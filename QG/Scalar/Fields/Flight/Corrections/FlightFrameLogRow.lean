import QG.Scalar.Fields.Flight.Corrections.FlightFrameRow
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogColumn
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarLog

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

attribute [local instance] flightFrameTopology frameTangentTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Set E} {p q ψ : E → Function3}

theorem flight_frame_projector_square {k : Space3} (hk : k ≠ 0) :
    flightFrameProjector k * flightFrameProjector k = flightFrameProjector k := by
  apply Matrix.ext
  intro i j
  change (∑ b, screenCoordinate b k i * screenCoordinate j k b) = screenCoordinate j k i
  simpa only [radialMeshFibreProjection, mul_comm] using
    congrFun (radialMeshFibreProjection_eq_of_screen hk (screenCoordinate_screen j k)) i

theorem flight_frame_log_row (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hq : FlightFrameCoefficient I q)
    (hψ : ∀ t ∈ I, ∀ x, 0 < ψ t x ∧ p t x = Real.log (ψ t x ^ 4)) (s : Bool) :
    let L := fun t => flightFrameLogColumn (p t) (q t)
    FlightFrameMatrix I 0 (fun t _ => flightFrameRow (L t) false s)
      (fun t x k => flightFramePolar (ψ t x) k false s) (fun k => flightFramePolar 1 k false s) ∧
    ∃ W, FlightFrameMatrix I 0 (fun t _ => flightFrameRow (L t) true s) W 0 := by
  intro L
  let B (a : Bool) (t : E) : Block :=
    Matrix.of (fun i j => flightFrameBlock (L t s) (a,i) (false,j))
  let D (r : ℝ) : Mat := Matrix.diagonal (flightFramePolarWeight r false s)
  have hWeightOne (i : Component) :
      flightFramePolarWeight 1 false s i = if s then 0 else 1 := by
    rw [flight_frame_polar_weight one_pos]
    cases s <;> norm_num
  have hDirect : FlightFrameMatrix I 0 (fun t _ => B false t)
      (fun t x _ => D (ψ t x)) (fun _ => D 1) := by
    intro i j
    obtain ⟨H, hH, h₀⟩ := flight_frame_log_column hI hp hq s (false,i) (false,j)
    refine ⟨H, hH.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
    · intro k hk
      change D 1 i j = if s then 0 else if (false,i) = (false,j) then 1 else 0
      by_cases hij : i = j
      · subst j
        simpa [D] using hWeightOne i
      · cases s <;> simp [D, hij]
    · intro t ht x k hk
      rw [h₀ t ht x k hk]
      by_cases hij : i = j
      · subst j
        have hWeight := flight_frame_polar_weight (hψ t ht x).1 false s i
        cases s <;>
          simpa [flightFrameTangentEnd, D, Matrix.diagonal_apply, (hψ t ht x).2]
            using hWeight.symm
      · simp [flightFrameTangentEnd, D, hij]
  have hReflectedEntry (i j : Component) :
      ∃ H : ℕ → E → Space3 → Space3 → ℂ,
        FlightFrameExpansion I 0 (fun t _ => B true t i j) H 0 := by
    obtain ⟨H, hH, _⟩ := flight_frame_log_column hI hp hq s (true,i) (false,j)
    refine ⟨H, hH.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ?_⟩
    intro k hk
    change (0 : ℂ) = if s then 0 else if (true,i) = (false,j) then 1 else 0
    cases s <;> simp
  choose H hH using hReflectedEntry
  let W (t : E) (x k : Space3) : Mat := Matrix.of (fun i j => H i j 0 t x k)
  have hReflected : FlightFrameMatrix I 0 (fun t _ => B true t) W (fun _ => 0) :=
    fun i j => ⟨H i j, hH i j, fun _ _ _ _ _ => rfl⟩
  have hScreen : FlightFrameMatrix I 0 (fun _ _ => S) (fun _ _ => flightFrameProjector)
      flightFrameProjector := flight_frame_screen_matrix hI
  have hPolar (r : ℝ) (k : Space3) (hk : k ≠ 0) :
      flightFrameProjector k * D r * flightFrameProjector k = flightFramePolar r k false s := by
    have h := flight_frame_polar_projector r k false s
    calc
      _ = flightFramePolar r k false s * flightFrameProjector k := by rw [h.2.1]
      _ = _ := by rw [h.1, Matrix.mul_assoc, flight_frame_projector_square hk]
  have hProjected : FlightFrameMatrix I 0 (fun t _ => flightFrameRow (L t) false s)
      (fun t x k => flightFrameProjector k * D (ψ t x) * flightFrameProjector k)
      (fun k => flightFrameProjector k * D 1 * flightFrameProjector k) := by
    simpa only [add_zero, flightFrameRow, B] using (hScreen.mul hDirect hI).mul hScreen hI
  refine ⟨hProjected.congr (fun _ _ _ _ => rfl)
    (fun t _ x k hk => (hPolar (ψ t x) k hk).symm) (fun k hk => (hPolar 1 k hk).symm), ?_⟩
  refine ⟨fun t x k => flightFrameProjector k * W t x k * flightFrameProjector k, ?_⟩
  change FlightFrameMatrix I 0 (fun t _ => flightFrameRow (L t) true s) _ (fun _ => 0)
  simpa only [add_zero, flightFrameRow, B, Matrix.mul_zero, Matrix.zero_mul] using
    (hScreen.mul hReflected hI).mul hScreen hI

end QG.Scalar.Fields
