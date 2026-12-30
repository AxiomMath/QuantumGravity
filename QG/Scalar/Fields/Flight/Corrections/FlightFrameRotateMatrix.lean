import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotatePrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

noncomputable section

open Set
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Block" => Matrix Component Component Op
local notation "Mat" => Matrix Component Component ℂ
local notation "Slots" => Component → FourierLp

theorem FlightFrameMatrix.rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {A : E → ℝ → Block} {d : ℝ} {F : E → Space3 → Space3 → Mat}
    {a : Space3 → Mat} (h : FlightFrameMatrix I d A F a) (hI : IsOpen I)
    {t : E} (ht : t ∈ I) (R : Rot)
    (hA : ∀ i, FlightFrameTestBound {t} 1 (fun q l u =>
       flightFrameAct (A q l) (flightFrameRotateSlots R u) i -
         flightFrameRotateSlots R (flightFrameAct (A q l) u) i))
    (x : Space3) (k : Space3) (hk : ‖k‖ = 1) (w : Fibre) :
    (F t (R x) (R k)).mulVec ((componentRotation R).mulVec w) =
      (componentRotation R).mulVec ((F t x k).mulVec w) := by
  classical
  let C := componentRotation R
  let leftOp (i j : Component) (q : E) (l : ℝ) : Op :=
    ∑ m, C m j • A q l i m
  let rightOp (i j : Component) (q : E) (l : ℝ) : Op :=
    ∑ m, C i m • A q l m j
  have hRotateSingle (i j : Component) (z : FourierLp) :
      flightFrameRotateSlots R (Pi.single j z) i = C i j • flightFrameRotateLp R z := by
    rw [flightFrameRotateSlots, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Pi.single_eq_same]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, map_zero, smul_zero]
  have hActSingle (M : Block) (i j : Component) (z : FourierLp) :
      flightFrameAct M (Pi.single j z) i = M i j z := by
    rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Pi.single_eq_same]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, map_zero]
  have hLeft (i j : Component) (q : E) (l : ℝ) (z : FourierLp) :
      flightFrameAct (A q l) (flightFrameRotateSlots R (Pi.single j z)) i =
        leftOp i j q l (flightFrameRotateLp R z) := by
    simp only [flightFrameAct, hRotateSingle, leftOp, sum_apply,
      smul_apply, map_smul]
  have hRight (i j : Component) (q : E) (l : ℝ) (z : FourierLp) :
      flightFrameRotateSlots R (flightFrameAct (A q l) (Pi.single j z)) i =
        flightFrameRotateLp R (rightOp i j q l z) := by
    simp only [flightFrameRotateSlots, hActSingle, rightOp, C, sum_apply,
      smul_apply, map_sum, map_smul]
  have hTest (i j : Component) : FlightFrameTestBound {t} 1 (fun q l u =>
      leftOp i j q l (flightFrameRotateLp R (u sc)) -
        flightFrameRotateLp R (rightOp i j q l (u sc))) := by
    obtain ⟨N, D, hD, hTest⟩ := hA i
    refine ⟨N, D, hD, ?_⟩
    intro q hq l hl p hp hP u L hL hu
    have hMoment (m : Component) : FlightFrameMoment l p N ((Pi.single j (u sc) : Slots) m) L := by
      by_cases hm : m = j
      · subst m
        rw [Pi.single_eq_same]
        exact hu sc
      · rw [Pi.single_eq_of_ne hm]
        exact FlightFrameMoment.zero.mono hL
    simpa only [hLeft, hRight] using
      hTest q hq hl p hp hP (u := Pi.single j (u sc)) hL hMoment
  have hEntry (i j : Component) :
      (F t (R x) (R k) * C) i j = (C * F t x k) i j := by
    have hL : FlightFramePrincipal I d (leftOp i j)
        (fun q y p => ∑ m, C m j * F q y p i m) (fun p => ∑ m, C m j * a p i m) :=
      FlightFramePrincipal.sum hI fun m => (h i m).scale hI (C m j)
    have hR : FlightFramePrincipal I d (rightOp i j)
        (fun q y p => ∑ m, C i m * F q y p m j) (fun p => ∑ m, C i m * a p m j) :=
      FlightFramePrincipal.sum hI fun m => (h m j).scale hI (C i m)
    have hEq := hL.rotate hR hI ht R (hTest i j) k hk x
    rw [Matrix.mul_apply, Matrix.mul_apply, ← hEq]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun M : Mat => M.mulVec w) (Matrix.ext hEntry)

end QG.Scalar.Fields
