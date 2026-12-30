import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpIntertwine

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}


variable {ι : Type*} [Fintype ι]

theorem flight_frame_uniform_blocks {L : E → ι → ι → Op}
    {H : ι → ι → Coefficients} {c : ι → ι → Space3 → ℂ}
    (h : ∀ i j, FlightFrameExpansion I d (fun t _ => L t i j) (H i j) (c i j))
    (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ‖flightFrameBlocks (L t)‖ ≤ C := by
  choose n C hC hBound using fun i j => (h i j).moderate K hK hKI
  refine ⟨∑ i, ∑ j, C i j * (2 : ℝ) ^ (2 * n i j), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (by positivity)
  intro t ht
  exact (flight_frame_blocks_norm (L t)).trans
    (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hBound i j t ht 2 le_rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem flight_frame_exp_moderate [DecidableEq ι] {L : E → ι → ι → Op} {C : ℝ}
    (h : ∀ t ∈ K, ‖flightFrameBlocks (L t)‖ ≤ C) (i j : ι) :
    FlightFrameModerate K (fun t _ =>
      flightFrameBlock (NormedSpace.exp (flightFrameBlocks (L t))) i j) := by
  refine FlightFrameModerate.of_bound (Real.exp_pos C).le fun t ht _ _ => ?_
  let T := flightFrameBlocks (L t)
  refine (flight_frame_block_norm (NormedSpace.exp T) i j).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos C).le fun u => ?_
  have hExp : NormedSpace.exp (T.restrictScalars ℝ) u = NormedSpace.exp T u :=
    flight_frame_exp_real T u
  rw [← hExp]
  have hNorm : ‖NormedSpace.exp (T.restrictScalars ℝ) u‖ ≤ Real.exp ‖T‖ * ‖u‖ := by
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_apply_eq_self,
      ContinuousLinearMap.norm_restrictScalars] using flight_frame_exp_tail (T.restrictScalars ℝ) u 0
  exact hNorm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h t ht)) (norm_nonneg _))

end QG.Scalar.Fields
