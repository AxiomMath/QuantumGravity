import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandAdjoint
import QG.Scalar.Fields.Flight.Columns.FlightFrameForcePair

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

theorem flight_frame_aux_force {l : ℝ} (hl : 2 ≤ l) (H : (Index) → FourierLp)
    (i : AuxiliarySlot) :
    let T := fun j => flightFrameJetScale l j • H j
    flightFrameAct (flightFrameAuxColumn l)ᴴ T i =
      ((l:ℂ)⁻¹)^2 • flightFrameForce l (H (.inr (.inr i,none)))
        (fun r => H (.inr (.inr i,some r))) := by
  intro T
  have hBand (r : Axis) : star (flightFrameBandD l r) = -flightFrameBandD l r := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, _root_.neg_apply]
    exact (flight_frame_band_skew hl r).1 u v
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hMomentum (a : Component) : (flightFrameAuxColumn l)ᴴ i (.inl a) = 0 := by
    simp [flightFrameAuxColumn, hStarZero]
  have hFree (a : Component) (r : Option Axis) :
      (flightFrameAuxColumn l)ᴴ i (.inr (.inl a,r)) = 0 := by
    cases r <;> simp [flightFrameAuxColumn, hStarZero]
  have hAux (a : AuxiliarySlot) (r : Option Axis) :
      (flightFrameAuxColumn l)ᴴ i (.inr (.inr a,r)) (T (.inr (.inr a,r))) =
        if a = i then match r with
          | none => T (.inr (.inr a,none))
          | some b => -flightFrameBandD l b (T (.inr (.inr a,some b)))
        else 0 := by
    cases r <;> by_cases hai : a = i <;> simp [flightFrameAuxColumn, hai, hBand, hStarZero]
  rw [flightFrameAct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, hMomentum, hFree, hAux, _root_.zero_apply,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have hScale : ((l : ℂ)⁻¹)^2 * (l : ℂ)^2 = 1 := by
      have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [← mul_pow, inv_mul_cancel₀ hl0, one_pow]
    rw [Fintype.sum_option]
    simp only [ite_true, T, flightFrameJetScale, flightFrameJetWeight, mul_one, mul_zero,
      pow_zero, one_smul, flightFrameForce, smul_sub, Finset.smul_sum, smul_smul, hScale]
    rw [sub_eq_add_neg, Finset.sum_neg_distrib]
  · intro a _ hai
    simp [hai]

end QG.Scalar.Fields
