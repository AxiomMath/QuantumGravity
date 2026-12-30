import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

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

def flightFrameBlocks (A : Blocks) : (Vec) →L[ℂ] (Vec) := by
  exact ContinuousLinearMap.pi fun i =>
    ∑ j, A i j ∘L ContinuousLinearMap.proj j

theorem flight_frame_blocks_apply (A : Blocks) (u : Vec) (i : ι) :
    flightFrameBlocks A u i = ∑ j, A i j (u j) := by
  simp only [flightFrameBlocks, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem flight_frame_blocks_norm (A : Blocks) :
    ‖flightFrameBlocks A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  have hSum : 0 ≤ ∑ i, ∑ j, ‖A i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hSum fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hSum (norm_nonneg u))).mpr fun i => ?_
  rw [flight_frame_blocks_apply]
  calc
    _ ≤ ∑ j, ‖A i j (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖u‖ :=
      Finset.sum_le_sum fun j _ => ((A i j).le_opNorm (u j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg _))
    _ = (∑ j, ‖A i j‖) * ‖u‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => ∑ j, ‖A k j‖)
        (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

variable [DecidableEq ι]

def flightFrameInject (j : ι) : FourierLp →L[ℂ] (Vec) := by
  exact ContinuousLinearMap.pi fun i =>
    if i = j then ContinuousLinearMap.id ℂ FourierLp else 0

omit [Fintype ι] in
theorem flight_frame_inject_apply (i j : ι) (u : FourierLp) :
    flightFrameInject j u i = if i = j then u else 0 := by
  by_cases h : i = j <;> simp [flightFrameInject, ContinuousLinearMap.pi_apply, h]

def flightFrameBlock (A : (Vec) →L[ℂ] (Vec)) (i j : ι) : Op :=
  ContinuousLinearMap.proj i ∘L A ∘L flightFrameInject j

omit [Fintype ι] in
theorem flight_frame_block_apply (A : (Vec) →L[ℂ] (Vec)) (i j : ι) (u : FourierLp) :
    flightFrameBlock A i j u = A (flightFrameInject j u) i := by
  rfl

theorem flight_frame_block_norm (A : (Vec) →L[ℂ] (Vec)) (i j : ι) :
    ‖flightFrameBlock A i j‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
  have hInject : ‖flightFrameInject j u‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun k => ?_
    rw [flight_frame_inject_apply]
    split_ifs <;> simp
  rw [flight_frame_block_apply]
  exact (norm_le_pi_norm _ i).trans
    ((A.le_opNorm (flightFrameInject j u)).trans (mul_le_mul_of_nonneg_left hInject (norm_nonneg A)))

theorem flight_frame_blocks_eta (A : (Vec) →L[ℂ] (Vec)) :
    flightFrameBlocks (flightFrameBlock A) = A := by
  apply ContinuousLinearMap.ext
  intro u
  have hSum : ∑ j, flightFrameInject j (u j) = u := by
    funext i
    simp only [Finset.sum_apply, flight_frame_inject_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      exact ite_eq_right hji.symm
  funext i
  calc
    _ = ∑ j, A (flightFrameInject j (u j)) i := by
      simp only [flight_frame_blocks_apply, flight_frame_block_apply]
    _ = A (∑ j, flightFrameInject j (u j)) i := by rw [map_sum, Finset.sum_apply]
    _ = A u i := by rw [hSum]

theorem flight_frame_block_beta (A : Blocks) (i j : ι) :
    flightFrameBlock (flightFrameBlocks A) i j = A i j := by
  apply ContinuousLinearMap.ext
  intro u
  rw [flight_frame_block_apply, flight_frame_blocks_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [flight_frame_inject_apply, ite_eq_left rfl]
  · intro k _ hkj
    rw [flight_frame_inject_apply, ite_eq_right hkj, map_zero]

end QG.Scalar.Fields
