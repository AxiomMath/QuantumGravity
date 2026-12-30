import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix

/-! After scaling the generator by the carrier frequency, the
leading scalar row on tensor inputs is zero. This property passes
through multiplication by a sector preserving tangent. -/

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

def FlightFrameCentral (I : Set E) (A : E → ℝ → Block) : Prop :=
  ∀ j, j ≠ sc → FlightFramePrincipal I 0 (fun t l => A t l sc j) 0 0

namespace FlightFrameCentral

theorem congr (h : FlightFrameCentral I A)
    (he : ∀ t ∈ I, ∀ l, 2 ≤ l → ∀ j, j ≠ sc → B t l sc j = A t l sc j) :
    FlightFrameCentral I B :=
  fun j hj => (h j hj).congr (fun t ht l hl => he t ht l hl j hj)
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)

theorem zero (hI : IsOpen I) (h : ∀ t ∈ I, ∀ l, 2 ≤ l → ∀ j, j ≠ sc → A t l sc j = 0) :
    FlightFrameCentral I A :=
  fun j hj => (FlightFramePrincipal.zero hI).congr (fun t ht l hl => h t ht l hl j hj)
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)

theorem add (h : FlightFrameCentral I A) (g : FlightFrameCentral I B) (hI : IsOpen I) :
    FlightFrameCentral I (fun t l => A t l + B t l) := by
  intro j hj
  simpa only [Pi.zero_apply,zero_add] using! (h j hj).add (g j hj) hI

theorem sub (h : FlightFrameCentral I A) (g : FlightFrameCentral I B) (hI : IsOpen I) :
    FlightFrameCentral I (fun t l => A t l - B t l) := by
  intro j hj
  simpa only [Pi.zero_apply,sub_zero] using! (h j hj).sub (g j hj) hI

theorem scale (h : FlightFrameCentral I A) (hI : IsOpen I) (z : ℂ) :
    FlightFrameCentral I (fun t l => z • A t l) := by
  intro j hj
  simpa only [Pi.zero_apply,mul_zero] using! (h j hj).scale hI z

theorem flip (h : FlightFrameCentral I A) (hI : IsOpen I) :
    FlightFrameCentral I (fun t l => (A t l).map flightFrameFlip) := by
  intro j hj
  simpa only [Pi.zero_apply,map_zero] using! (h j hj).flip hI

theorem right (h : FlightFrameCentral I A) (hI : IsOpen I)
    (g : FlightFrameMatrix I 0 B F a) (hg : ∀ t ∈ I, ∀ l, ∀ j, j ≠ sc → B t l sc j = 0) :
    FlightFrameCentral I (fun t l => A t l * B t l) := by
  intro j hj
  have hTerm (i : Component) : FlightFramePrincipal I 0
      (fun t l => A t l sc i * B t l i j) 0 0 := by
    by_cases hi : i = sc
    · subst i
      exact (FlightFramePrincipal.zero hI).congr
        (fun t ht l _ => by rw [hg t ht l j hj,mul_zero]; rfl)
        (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    simpa only [zero_add,Pi.zero_apply,zero_mul] using! (h i hi).mul (g i j) hI
  simpa only [Matrix.mul_apply,Pi.zero_apply,Finset.sum_const_zero] using!
    FlightFramePrincipal.sum hI hTerm

theorem left (h : FlightFrameCentral I A) (hI : IsOpen I)
    (g : FlightFrameMatrix I 0 B F a) (hg : ∀ t ∈ I, ∀ l, ∀ j, j ≠ sc → B t l sc j = 0) :
    FlightFrameCentral I (fun t l => B t l * A t l) := by
  intro j hj
  have hTerm : FlightFramePrincipal I 0 (fun t l => B t l sc sc * A t l sc j) 0 0 := by
    simpa only [zero_add,Pi.zero_apply,mul_zero] using! (g sc sc).mul (h j hj) hI
  refine hTerm.congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
  intro t ht l _
  change (B t l * A t l) sc j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem sc (Finset.mem_univ _)]
  exact fun i _ hi => by rw [hg t ht l i hi,zero_mul]

end FlightFrameCentral

end QG.Scalar.Fields
