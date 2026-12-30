import QG.Scalar.Fields.Flight.Corrections.FlightFrameRow
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem flight_frame_adjust_row (hI : IsOpen I) {n : ℕ}
    {B : E → Space3 → Space3 → Mat} {L : E → Bool → JointOp}
    (hB : ∀ t ∈ I, ∀ x k, k ≠ 0 → flightFrameProjector k * B t x k * flightFrameProjector k = B t x k)
    (hL : ∀ (s : Bool) (i j : Ix),
        let D := if (false,i) = (s,j) then ContinuousLinearMap.id ℂ FourierLp else 0
        ∃ H : ℕ → E → Space3 → Space3 → ℂ,
          FlightFrameExpansion I (-(n:ℝ))
            (fun t l => (l:ℂ)^(2*n) • (flightFrameBlock (L t s) i j - D)) H 0 ∧
          ∀ t ∈ I, ∀ x k, k ≠ 0 →
            (s = false → H 0 t x k = 0) ∧
            (i.1 = false → j.1 = true → H 0 t x k = 0) ∧
            (s = true → i.1 = j.1 → H 0 t x k = B t x k i.2 j.2)) (s : Bool) :
    FlightFrameMatrix I (-(n:ℝ)) (fun t l => (l:ℂ)^(2*n) •
      (flightFrameRow (L t) false s - (if s then 0 else S)))
      (fun t x k => if s then B t x k else 0) 0 ∧
    ∃ W, FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*n) • flightFrameRow (L t) true s) W 0 := by
  choose H hH hLead using fun (a : Bool) (i j : Component) => hL s (a,i) (false,j)
  let R (a : Bool) (t : E) : Block :=
    Matrix.of fun i j => flightFrameBlock (L t s) (a,i) (false,j)
  let D (a : Bool) : Block :=
    Matrix.of fun i j => if (false,(a,i)) = (s,(false,j))
      then ContinuousLinearMap.id ℂ FourierLp else 0
  let C (a : Bool) (t : E) (l : ℝ) : Block := (l:ℂ)^(2*n) • (R a t - D a)
  let W (a : Bool) (t : E) (x k : Space3) : Mat := Matrix.of (fun i j => H a i j 0 t x k)
  have hCorr (a : Bool) : FlightFrameMatrix I (-(n:ℝ)) (C a) (W a) 0 := by
    intro i j
    refine ⟨H a i j, ?_, fun _ _ _ _ _ => rfl⟩
    simpa only [C, R, D, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      Pi.zero_def, Matrix.zero_apply] using hH a i j
  have hD (a : Bool) : D a = if s then 0 else if a then 0 else 1 := by
    apply Matrix.ext
    intro i j
    cases s <;> cases a <;> simp [D, Matrix.one_apply, ContinuousLinearMap.one_def]
  have hCompress (a : Bool) (t : E) (l : ℝ) :
      S * C a t l * S = (l:ℂ)^(2*n) •
        (flightFrameRow (L t) a s - (if s then 0 else if a then 0 else S)) := by
    dsimp only [C]
    rw [flight_frame_mul_scale, flight_frame_scale_mul, Matrix.mul_sub, Matrix.sub_mul, hD]
    cases s <;> cases a <;> simp [flightFrameRow, R, flight_frame_screen_op_exact.2.2]
  have hS : FlightFrameMatrix I 0 (fun _ _ => S)
      (fun _ _ => flightFrameProjector) flightFrameProjector :=
    flight_frame_screen_matrix hI
  have hProduct (a : Bool) :
      FlightFrameMatrix I (-(n:ℝ)) (fun t l => S * C a t l * S)
        (fun t x k => flightFrameProjector k * W a t x k * flightFrameProjector k) 0 := by
    simpa only [zero_add, add_zero, Pi.zero_def, Matrix.mul_zero, Matrix.zero_mul] using
      ((hS.mul (hCorr a) hI).mul hS hI)
  have hValue (t : E) (ht : t ∈ I) (x k : Space3) (hk : k ≠ 0) :
      W false t x k = if s then B t x k else 0 := by
    apply Matrix.ext
    intro i j
    cases s with
    | false => exact (hLead false i j t ht x k hk).1 rfl
    | true => exact (hLead false i j t ht x k hk).2.2 rfl rfl
  constructor
  · refine (hProduct false).congr (fun t _ l _ => (hCompress false t l).symm) ?_ (fun _ _ => rfl)
    intro t ht x k hk
    rw [hValue t ht x k hk]
    cases s with
    | false => simp
    | true => exact (hB t ht x k hk).symm
  · refine ⟨_, (hProduct true).congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)⟩
    intro t _ l _
    simpa only [ite_true, ite_self, sub_zero] using (hCompress true t l).symm

end QG.Scalar.Fields
