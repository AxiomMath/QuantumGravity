import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpIntertwine
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation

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


variable {ι : Type*} [Fintype ι]
local notation "Vec" => ι → FourierLp
local notation "Blocks" => ι → ι → Op


variable [DecidableEq ι] {E : Type*} {K : Set E} {m : ℕ}

theorem flight_frame_block_exp_defect {A : E → Blocks} {C : ℝ}
    (hA : ∀ t ∈ K, ‖flightFrameBlocks (A t)‖ ≤ C)
    (hSquare : ∀ i j, FlightFrameApproximation K m
      (fun t _ => ∑ k, A t i k ∘L A t k j) 0)
    (i j : ι) :
    FlightFrameApproximation K m
      (fun t _ => flightFrameBlock (NormedSpace.exp (flightFrameBlocks (A t))) i j)
      (fun t _ => (if i = j then ContinuousLinearMap.id ℂ FourierLp else 0) + A t i j) := by
  choose N D hD hPrice using fun k => hSquare k j
  let Ntotal := ∑ k, N k
  let B := ∑ k, D k
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => hD k
  refine ⟨Ntotal, Real.exp C * B, mul_nonneg (Real.exp_pos C).le hB, ?_⟩
  intro t ht l hl p hp hp' u R hu
  let T := flightFrameBlocks (A t)
  let S := T.restrictScalars ℝ
  let z := flightFrameInject j u
  have hColumn (k : ι) : T z k = A t k j u := by
    change flightFrameBlocks (A t) (flightFrameInject j u) k = A t k j u
    rw [← flight_frame_block_apply, flight_frame_block_beta]
  have hPower (k : ι) : ((S ^ 2) z) k = (∑ r, A t k r ∘L A t r j) u := by
    rw [pow_two, mul_apply_eq_comp]
    change flightFrameBlocks (A t) (T z) k = (∑ r, A t k r ∘L A t r j) u
    simp only [flight_frame_blocks_apply, sum_apply, ContinuousLinearMap.comp_apply, hColumn]
  have hScale : 0 ≤ (l⁻¹)^m :=
    pow_nonneg (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 2).trans hl)) _
  have hBound : 0 ≤ B*R*(l⁻¹)^m := mul_nonneg (mul_nonneg hB hu.nonneg) hScale
  have hSquareNorm : ‖(S ^ 2) z‖ ≤ B*R*(l⁻¹)^m := by
    refine (pi_norm_le_iff_of_nonneg hBound).mpr fun k => ?_
    rw [hPower]
    have hN : N k ≤ Ntotal :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have hCoeff : D k ≤ B := Finset.single_le_sum (fun r _ => hD r) (Finset.mem_univ k)
    have hEntry := hPrice k t ht hl p hp hp' (hu.lower hN)
    simp only [Pi.zero_apply, zero_apply, sub_zero] at hEntry
    exact hEntry.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff hu.nonneg) hScale)
  have hTail : ‖NormedSpace.exp S z - (z + T z)‖ ≤ Real.exp ‖T‖ * ‖(S ^ 2) z‖ := by
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one,
      one_apply_eq_self, S, ContinuousLinearMap.norm_restrictScalars,
      ContinuousLinearMap.coe_restrictScalars'] using flight_frame_exp_tail S z 2
  have hExp : NormedSpace.exp S z = NormedSpace.exp T z := flight_frame_exp_real T z
  have hEntry : ((if i = j then ContinuousLinearMap.id ℂ FourierLp else 0) + A t i j) u =
      (z + T z) i := by
    rw [add_apply, Pi.add_apply, hColumn]
    change (if i = j then ContinuousLinearMap.id ℂ FourierLp else 0) u + A t i j u =
      flightFrameInject j u i + A t i j u
    rw [flight_frame_inject_apply]
    split_ifs <;> rfl
  change ‖flightFrameBlock (NormedSpace.exp T) i j u - _‖ ≤ _
  rw [flight_frame_block_apply, hEntry]
  change ‖NormedSpace.exp T z i - (z + T z) i‖ ≤ _
  rw [← hExp]
  calc
    _ ≤ ‖NormedSpace.exp S z - (z + T z)‖ := norm_le_pi_norm _ i
    _ ≤ Real.exp ‖T‖ * ‖(S ^ 2) z‖ := hTail
    _ ≤ Real.exp C * (B*R*(l⁻¹)^m) :=
      mul_le_mul (Real.exp_le_exp.mpr (hA t ht)) hSquareNorm (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

end QG.Scalar.Fields
