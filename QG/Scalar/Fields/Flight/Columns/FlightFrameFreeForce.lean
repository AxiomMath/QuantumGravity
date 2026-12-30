import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra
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

theorem flight_frame_free_force {l : ℝ} (hl : 2 ≤ l) (H : (Index) → FourierLp)
    (s : Bool) (i : Component) :
    let T := fun j => flightFrameJetScale l j • H j
    flightFrameAct (flightFrameFreeColumn s l)ᴴ T i =
      (if s then -Complex.I else Complex.I) • flightFrameP l (H (.inl i)) +
      ((l:ℂ)⁻¹)^2 • flightFrameQ l (flightFrameForce l (H (.inr (.inl i,none)))
        (fun r => H (.inr (.inl i,some r)))) := by
  intro T
  let ε : ℂ := ((l : ℂ)⁻¹)^2
  obtain ⟨_, hP, hQ, _, _, _, _, _, _, hD⟩ := flight_frame_power_algebra hl
  have hL : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) hl))
  have hScale : ((l : ℂ)⁻¹)^2 * (l : ℂ)^2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hL, one_pow]
  have hComp (A B : Op) (v : FourierLp) : (A * B) v = A (B v) := rfl
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hPhase : star (if s then Complex.I else -Complex.I) =
      (if s then -Complex.I else Complex.I) := by
    cases s <;> simp [Complex.conj_I]
  have diagonal (A : Op) (v : Component → FourierLp) :
      (∑ j, star (if j = i then A else 0) (v j)) = (star A) (v i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left rfl]
    · intro j _ hji
      rw [ite_eq_right hji, hStarZero, _root_.zero_apply]
  let A := (flightFrameFreeColumn s l)ᴴ
  let phase : ℂ := if s then Complex.I else -Complex.I
  let valueOp (o : Option Axis) : Op :=
    match o with
    | none => flightFrameQ l
    | some r => flightFrameBandD l r * flightFrameQ l
  have hMomentum :
      (∑ j : Component, A i (.inl j) (T (.inl j))) = (star (phase • flightFrameP l)) (T (.inl i)) := by
    exact diagonal (phase • flightFrameP l) (fun j => T (.inl j))
  have hConfiguration (o : Option Axis) :
      (∑ j : Config, A i (.inr (j,o)) (T (.inr (j,o)))) =
        (star (valueOp o)) (T (.inr (.inl i,o))) := by
    rw [Fintype.sum_sum_type]
    cases o <;>
      simp only [A, valueOp, Matrix.conjTranspose_apply, flightFrameFreeColumn, Matrix.of_apply,
        hStarZero, _root_.zero_apply, Finset.sum_const_zero, add_zero] <;>
      exact diagonal _ _
  have hValues :
      (∑ j : Config × Option Axis, A i (.inr j) (T (.inr j))) =
        (star (flightFrameQ l)) (T (.inr (.inl i,none))) +
          ∑ r, (star (flightFrameBandD l r * flightFrameQ l)) (T (.inr (.inl i,some r))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_option]
    simp only [hConfiguration, valueOp]
  change flightFrameAct A T i = _
  rw [flightFrameAct, Fintype.sum_sum_type, hMomentum, hValues]
  change
    (star ((if s then Complex.I else -Complex.I) • flightFrameP l)) (T (.inl i)) +
      ((star (flightFrameQ l)) (T (.inr (.inl i, none))) +
        ∑ r, (star (flightFrameBandD l r * flightFrameQ l)) (T (.inr (.inl i, some r)))) =
    (if s then -Complex.I else Complex.I) • flightFrameP l (H (.inl i)) +
      ε • flightFrameQ l (flightFrameForce l (H (.inr (.inl i, none)))
        (fun r => H (.inr (.inl i, some r))))
  simp only [star_smul, hPhase, hP, hQ, star_mul, hD, T, flightFrameJetScale, flightFrameJetWeight,
    Nat.mul_zero, Nat.mul_one, pow_zero, one_smul, _root_.smul_apply,
    hComp, _root_.neg_apply, map_neg, Finset.sum_neg_distrib,
    ε, flightFrameForce, map_sub, map_sum, map_smul, smul_sub, Finset.smul_sum, smul_smul,
    hScale]
  rw [sub_eq_add_neg]

end QG.Scalar.Fields
