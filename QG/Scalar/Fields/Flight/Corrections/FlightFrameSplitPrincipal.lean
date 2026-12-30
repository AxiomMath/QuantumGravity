import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar

/-! The two principal matrices of a real operator use conjugation
at the opposite momentum in every reflected product. -/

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

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul

local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
variable {d e : ℝ} {A B R : E → ℝ → Split} {F G : E → Space3 → Model}
  {a b : Model}

def FlightFrameSplit (I : Set E) (d : ℝ) (A : E → ℝ → Split) (F : E → Space3 → Model)
    (a : Model) : Prop :=
  ∀ s, FlightFrameMatrix I d (fun t l => A t l s) (fun t x k => F t x k s) (fun k => a k s)

def flightFramePlaneMul (F G : Model) (k : Space3) (s : Bool) : Mat :=
  F k false * G k s + F k true * (G (-k) (!s)).map conj

def flightFramePlaneTurn (F : Model) (k : Space3) (s : Bool) : Mat :=
  if s then -F k s else F k s

namespace FlightFrameSplit

theorem congr (h : FlightFrameSplit I d A F a)
    (he : ∀ t ∈ I, ∀ l, 2 ≤ l → B t l = A t l)
    (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → G t x k = F t x k)
    (ha : ∀ k, k ≠ 0 → b k = a k) : FlightFrameSplit I d B G b :=
  fun s => (h s).congr (fun t ht l hl => congrFun (he t ht l hl) s)
    (fun t ht x k hk => congrFun (hF t ht x k hk) s) (fun k hk => congrFun (ha k hk) s)

theorem mul (h : FlightFrameSplit I d A F a) (g : FlightFrameSplit I e B G b) (hI : IsOpen I) :
    FlightFrameSplit I (d+e) (fun t l => mix (A t l) (B t l))
      (fun t x => flightFramePlaneMul (F t x) (G t x)) (flightFramePlaneMul a b) := by
  intro s
  exact ((h false).mul (g s) hI).add ((h true).mul ((g (!s)).flip hI) hI) hI

theorem turn (h : FlightFrameSplit I d A F a) (hI : IsOpen I) :
    FlightFrameSplit I d (fun t l => flightFrameTurn (A t l))
      (fun t x => flightFramePlaneTurn (F t x)) (flightFramePlaneTurn a) := by
  intro s
  cases s
  · exact h false
  have he (M : Block) : (-1:ℂ) • M = -M := by
    apply Matrix.ext
    intro i j
    apply ContinuousLinearMap.ext
    intro u
    change (-1:ℂ) • M i j u = -(M i j u)
    rw [neg_one_smul]
  simpa only [flightFrameTurn,flightFramePlaneTurn,ite_true,he,neg_one_smul] using
    (h true).scale hI (-1)

theorem add (h : FlightFrameSplit I d A F a) (g : FlightFrameSplit I d B G b) (hI : IsOpen I) :
    FlightFrameSplit I d (fun t l => A t l + B t l)
      (fun t x => F t x + G t x) (a + b) := fun s => (h s).add (g s) hI

theorem sub (h : FlightFrameSplit I d A F a) (g : FlightFrameSplit I d B G b) (hI : IsOpen I) :
    FlightFrameSplit I d (fun t l => A t l - B t l)
      (fun t x => F t x - G t x) (a - b) := fun s => (h s).sub (g s) hI

theorem delay (h : FlightFrameSplit I d A F 0) {m : ℕ} (hm : 0 < m) :
    FlightFrameSplit I (d+m) (fun t l => ((l:ℂ)⁻¹)^(2*m) • A t l) 0 0 :=
  fun s i j => (h s i j).delay hm

theorem velocity (h : FlightFrameSplit I d A F a)
    (g : FlightFrameSplit I (d-1) B G 0) (hI : IsOpen I) :
    FlightFrameSplit I d (fun t l => A t l - ((l:ℂ)⁻¹)^2 • B t l) F a := by
  have hz := g.delay (m := 1) (by decide)
  rw [Nat.cast_one,sub_add_cancel] at hz
  exact (h.sub hz hI).congr (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => (sub_zero _).symm) (fun _ _ => (sub_zero _).symm)

end FlightFrameSplit

end QG.Scalar.Fields
