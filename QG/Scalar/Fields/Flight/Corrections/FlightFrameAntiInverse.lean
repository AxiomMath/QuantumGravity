import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiColumnExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedStrip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedAnti

/-! The exact physical correction of order −n−1 at every date.
The leading entry in the reflected column carries the minus
sign of the inverse. The other channel has zero principal part
after subtracting the identity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Entries" => Component → Component → Op
local notation "Mat" => Matrix Component Component ℂ

open Metric
open scoped Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Time" => E × ℝ

theorem FlightFrameQuantizedMatrix.inverse_columns {I : Set (Time)}
    {n : ℕ} {r : Time → Function3} {C : Time → Space3 → Space3 → Mat}
    {g : E → ℝ → Factor}
    (hg : FlightFrameQuantizedMatrix I I (n+1)
      (fun t x k => flightFrameAntiSymbol (r t x) (C t x k)) g)
    (hI : IsOpen I)
    (hD : ∀ i j, FlightFrameDegree I (-(n:ℝ)) (fun t x k => C t x k i j) 0)
    (hT : ∀ t ∈ I, ∀ x, ∀ k ∈ sphere (0:Space3) 1, (C t x (-k))ᵀ = C t x k)
    (hP : ∀ t ∈ I, ∀ x k, k ≠ 0 →
      let P : Mat := Matrix.of fun u v => screenCoordinate v k u
      P * C t x k * P = C t x k) :
    ∃ L : Time → Bool → JointOp,
      (∀ {U : Out} {V : In},
        (∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a) →
        (∀ v : Slots, ∀ᵐ k ∂volume,
          frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) →
        (∀ u, V (U u) = u) →
        ∀ θ t, (θ,t) ∈ I →
        let d := (deriv (fun s => (g θ s).1) t,deriv (fun s => (g θ s).2) t)
        let Y := flightFrameTangentOp (-flightFramePart (g θ t)) (-flightFramePart d)
        ∀ u : Doubled, NormedSpace.exp Y (flightFrameProjectPair V u) =
          flightFrameProjectPair V (L (θ,t) false u + L (θ,t) true (fun i => flightFrameJ (u i)))) ∧
      ∀ (s : Bool) (i j : Ix),
        let D := if (false,i) = (s,j) then ContinuousLinearMap.id ℂ FourierLp else 0
        ∃ H : ℕ → Time → Symbol,
          FlightFrameExpansion I (-((n+1:ℕ):ℝ))
            (fun t l => (l:ℂ)^(2*(n+1)) • (flightFrameBlock (L t s) i j - D)) H 0 ∧
          ∀ t ∈ I, ∀ x k, k ≠ 0 →
            (s = false → H 0 t x k = 0) ∧
            (i.1 = false → j.1 = true → H 0 t x k = 0) ∧
            (s = true → i.1 = j.1 →
              H 0 t x k = -((Complex.I * (r t x:ℂ) / (2 * (‖k‖:ℂ))) * C t x k i.2 j.2)) := by
  obtain ⟨ι,hι,a,b,p,f,q,hp,hf,_,h⟩ := hg
  let dp := fun i t x => fderiv ℝ (fun z => p i z x) t (0,1)
  have hdp : ∀ i, FlightFrameCoefficient I (dp i) := fun i => (hp i).parameter hI _
  let A := fun t => flightFrameScreenedPair (n+1) a b (fun i => p i t) f
  let B := fun t => flightFrameScreenedPair (n+1) a b (fun i => dp i t) f
  refine ⟨fun t => flightFrameAntiColumn (A t) (B t),?_,?_⟩
  · intro U V hU hV hVU θ t ht d Y u
    obtain ⟨he,hd,_,hPair,_⟩ := h θ t ht
    refine flight_frame_anti_columns (V := V) (A := A (θ,t)) (B := B (θ,t))
      (Y := flightFramePart (g θ t)) (Z := flightFramePart d) ?_ ?_ u
    · rw [he]
      exact flight_frame_screened_action hI ht hU hV hVU (Nat.succ_pos n)
        hp hf (fun i => (hPair i).1)
    change d = _ at hd
    rw [hd]
    exact flight_frame_screened_action hI ht hU hV hVU (Nat.succ_pos n)
      hdp hf (fun i => (hPair i).2)
  intro s i j D
  choose X hX h₀ using flight_frame_screened_expansion hI a b (Nat.succ_pos n) hp hf
  choose Z hZ _ using flight_frame_screened_expansion hI a b (Nat.succ_pos n) hdp hf
  obtain ⟨H,hH,hEntry⟩ := flight_frame_anti_column (A := A) (B := B)
    hI (Nat.succ_pos n) hX hZ s i j
  refine ⟨H,hH,?_⟩
  rintro ⟨θ,t⟩ ht x k hk
  rw [hEntry _ ht x k hk]
  refine ⟨by rintro rfl; rfl,?_,?_⟩
  · intro hi hj
    simp [hi,hj]
  intro hs he
  rw [ite_eq_left hs,ite_eq_left he,h₀ i.2 j.2 _ ht x k hk]
  obtain ⟨_,_,_,_,hHigh⟩ := h θ t ht
  exact congrArg Neg.neg (flight_frame_screened_anti (C := C (θ,t) x) (r := r (θ,t) x)
    (fun z w => (hHigh x z w).1) (fun a b => (hD a b).hom _ ht x)
    (hT _ ht x) hk (hP _ ht x k hk) i.2 j.2)

end QG.Scalar.Fields
