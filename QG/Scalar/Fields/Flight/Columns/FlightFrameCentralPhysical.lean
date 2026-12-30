import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxSmall
import QG.Scalar.Fields.Flight.Columns.FlightFrameCentralRaw
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalized

/-! In the constrained Hessian the mixed entry of the free
block vanishes to first order and the constraint term loses
one order on each side of the inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {A B : E → ℝ → Block} {F : E → Space3 → Space3 → Mat} {a : Space3 → Mat}

open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Mask" => flightFrameProjector
variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

private theorem central_join {P Q : E → ℝ → Block} (hI : IsOpen I)
    (hP : FlightFrameCentral I P) (hQ : FlightFrameMatrix I 0 Q 0 0) :
    FlightFrameCentral I (fun t l => (-Complex.I / 2) • (P t l - Q t l)) :=
  (hP.sub (fun j _ => hQ sc j) hI).scale hI (-Complex.I / 2)

private theorem central_distribute (X Y : Block) (d : ℂ) :
    d • ((-Complex.I / 2) • (S * (X - Y) * S)) =
      (-Complex.I / 2) • (d • (S * X * S) - d • (S * Y * S)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_apply,Matrix.sub_apply,smul_sub]
  rw [smul_comm d,smul_comm d]

local notation "Index" => Component ⊕ ((Component ⊕ AuxiliarySlot) × Option Axis)

private theorem schur_eq
    (A : Matrix (Index) (Index) (Op)) (D : Matrix (Index) AuxiliarySlot (Op))
    (N : Matrix AuxiliarySlot AuxiliarySlot (Op)) (F G : Matrix (Index) Component (Op)) :
    flightFrameSchur A D N F G =
      Fᴴ * (A * G) - (Fᴴ * (A * D)) * (N * (Dᴴ * (A * G))) := rfl

private theorem dynamic_eq (R : Bool → Bool → Block) (s : Bool) :
    flightFrameDynamic R s = (-Complex.I / 2) • (S * R false s * S) := rfl

private theorem reduced_eq (c : Constants) (z : Space3 → Jet)
    (H : Space3 → DensityValues) (m : ℕ) (a b : Bool) (l : ℝ) :
    flightFrameReduced c z H m a b l =
      flightFrameSchur (flightFrameJetMatrix c z l) (flightFrameAuxColumn l)
        (flightFrameConstraint c z H m l) (flightFrameFreeColumn a l) (flightFrameFreeColumn b l) :=
  rfl

private theorem normalized_eq (c : Constants) (z : Space3 → Jet)
    (H : Space3 → DensityValues) (m : ℕ) (l : ℝ) (s : Bool) :
    flightFrameNormalized c z H m l s =
      flightFrameDynamic (fun a b => flightFrameReduced c z H m a b l) s := rfl

theorem flight_frame_central_physical (hI : IsOpen I) (hValue : ∀ t ∈ I, ∀ x, 0 < flightFrameRoot (H t x) ∧
      (H t x).metric = flightFrameRoot (H t x)^4 • (1:Mat3) ∧
      0 < 1+(H t x).lapseCorrection)
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) (s : Bool) :
    FlightFrameCentral I (fun t l => (l:ℂ)^2 • flightFrameNormalized c (z t) (H t) m l s) := by
  have h := central_join hI (flight_frame_central_raw hI hValue hz hA false s)
    (flight_frame_aux_small hI hValue hz hA hN m false s)
  refine h.congr ?_
  intro t _ l _ j _
  have hr := (reduced_eq c (z t) (H t) m false s l).trans
    (schur_eq (flightFrameJetMatrix c (z t) l) (flightFrameAuxColumn l)
      (flightFrameConstraint c (z t) (H t) m l) (flightFrameFreeColumn false l)
      (flightFrameFreeColumn s l))
  have hd := (normalized_eq c (z t) (H t) m l s).trans
    (dynamic_eq (fun a b => flightFrameReduced c (z t) (H t) m a b l) s)
  have he := hd.trans (congrArg (fun X : Block => (-Complex.I / 2) • (S * X * S)) hr)
  refine congrArg (fun X : Block => X sc j) ?_
  refine (congrArg (fun X : Block => (l:ℂ)^2 • X) he).trans ?_
  exact central_distribute _ _ _

end QG.Scalar.Fields
