import QG.Scalar.Fields.Flight.Corrections.FlightFrameCentral
import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossScale
import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossPrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSector
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenDual

/-! The scalar against a screened tensor has a single surviving
cross term. Its principal vanishes by the transverse Hessian
identity, including for nonzero background rates. -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {A B : E → ℝ → Block} {F : E → Space3 → Space3 → Mat} {a : Space3 → Mat}

open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Mask" => flightFrameProjector
variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

set_option maxRecDepth 8192

private theorem screen_eq {X Y : Block} (h : ∀ j, j ≠ sc → X sc j = Y sc j)
    {j : Component} (hj : j ≠ sc) :
    (S * X * S) sc j = (S * Y * S) sc j := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = sc
  · subst a
    congr 1
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = sc
    · subst i
      rw [(flight_frame_screen_sector hj).1,mul_zero,mul_zero]
    rw [h i hi]
  rw [(flight_frame_screen_sector ha).1,zero_mul,zero_mul]

private theorem mask_scalar (k : Space3) (M : Mat) (j : Component) :
    (Mask k * M) sc j = M sc j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem sc (Finset.mem_univ _)]
  · exact one_mul _
  intro i _ hi
  rcases i with i | ⟨⟩
  · exact zero_mul _
  exact (hi rfl).elim

theorem flight_frame_central_raw (hI : IsOpen I) (hValue : ∀ t ∈ I, ∀ x, 0 < flightFrameRoot (H t x) ∧
      (H t x).metric = flightFrameRoot (H t x)^4 • (1:Mat3) ∧
      0 < 1+(H t x).lapseCorrection)
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (s b : Bool) :
    let D := flightFrameFreeColumn
    FlightFrameCentral I (fun t l => (l:ℂ)^2 •
      (S * ((D s l)ᴴ * (flightFrameJetMatrix c (z t) l * D b l)) * S)) := by
  intro D
  let X := fun t l => (D s l)ᴴ * (flightFrameCrossJet c (z t) * D b l)
  have hScreen : FlightFrameMatrix I 0 (fun _ _ => S) (fun _ _ => Mask) Mask :=
    flight_frame_screen_matrix hI
  have hM := (hScreen.mul (flight_frame_cross_principal hI hA s b) hI).mul hScreen hI
  rw [zero_add,add_zero] at hM
  have hCross : FlightFrameCentral I (fun t l => S * X t l * S) := by
    intro j hj
    refine (hM sc j).congr (fun _ _ _ _ => rfl) ?_ ?_
    · intro t ht x k hk
      obtain ⟨A,hz'⟩ := hz t ht x
      dsimp only
      rw [Matrix.mul_assoc,mask_scalar,Matrix.mul_assoc,Matrix.mul_assoc]
      exact (flight_frame_cross_plane c (z t) x (H t x) (hValue t ht x).1
        (hValue t ht x).2.1 A hz' hk s b hj).symm
    intro k _
    simp
  refine hCross.congr ?_
  intro t ht l hl j hj
  rw [← flight_frame_scale_mul,← flight_frame_mul_scale]
  refine screen_eq ?_ hj
  intro i hi
  rw [Matrix.smul_apply]
  dsimp only [X,D]
  have he := flight_frame_cross_scale c (z t) (H t) (hValue t ht) (hz t ht) s b hl hi
  dsimp only at he
  exact he

end QG.Scalar.Fields
