import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnPrice
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpTail
import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

/-! The omitted power is estimated on the entire preceding polynomial
in the corrections. The operator bound is only used to propagate
the earlier error and to majorize the tail after the omitted power. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

variable {U : Out} {V : In} {J : Mate} {W : ℝ}

attribute [local instance] flightFrameTopology

local notation "Input" => (Slots) → amplitudeSpace

theorem flight_frame_column_exponential (hV : ∀ u, V (U u) = u)
    (hJ : FlightFrameReflection J) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {T : E → FrameOp} (hT : ∀ t ∈ K, ‖T t‖ ≤ W)
    (hStep : ∀ {n : ℕ} {A : E → Input},
      (∀ i, FlightFrameColumn I K J n (fun t v => U (A t v) i)) →
      ∀ i, FlightFrameColumn I K J (n+1) (fun t v => U (T t (A t v)) i))
    {A : E → Input}
    (hA : ∀ i, FlightFrameColumn I K J 0 (fun t v => U (A t v) i)) (r : ℕ) :
    ∃ P : E → Input, (∀ i, FlightFrameColumn I K J 0 (fun t v => U (P t v) i)) ∧
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {B : ℝ}, 0 ≤ B →
      (∀ j, FlightFrameMoment l p N (u j) B) →
      ‖NormedSpace.exp (T t) (A t u) - P t u‖ ≤ C*B*(l⁻¹)^(2*r) := by
  let X (j : ℕ) (t : E) (v : Slots) := (T t ^ j) (A t v)
  have hX (j : ℕ) : ∀ i, FlightFrameColumn I K J j (fun t v => U (X j t v) i) := by
    induction j with
    | zero =>
      simpa only [X,pow_zero,one_apply_eq_self] using hA
    | succ j ih =>
      have hh := hStep (A := X j) ih
      simpa only [X,pow_succ',mul_apply_eq_comp] using hh
  let P (t : E) (v : Slots) := ∑ j ∈ Finset.range r, (j.factorial:ℝ)⁻¹ • X j t v
  obtain ⟨N,C,hC,hPrice⟩ := flight_frame_column_price hV hJ hI hK hKI (A := X r) (hX r)
  refine ⟨P,?_,N,Real.exp W*C,mul_nonneg (Real.exp_nonneg _) hC,?_⟩
  · intro i
    have hCoeff (j : ℕ) : |(j.factorial:ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ j.factorial from Nat.factorial_pos j))
    have hSum := FlightFrameColumn.sum (Finset.range r) (fun j _ =>
      ((hX j i).lower (Nat.zero_le j)).scale (hCoeff j))
    refine hSum.congr fun t _ v => ?_
    change (U.restrictScalars ℝ) (P t v) i = _
    simp only [P,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply]
    rfl
  intro t ht l hl p hp hp' u B hB hu
  refine (flight_frame_exp_tail (T t) (A t u) r).trans ?_
  rw [mul_assoc (Real.exp W),mul_assoc (Real.exp W)]
  exact mul_le_mul (Real.exp_le_exp.mpr (hT t ht)) (hPrice t ht hl p hp hp' hB hu)
    (norm_nonneg _) (Real.exp_nonneg _)

end QG.Scalar.Fields
