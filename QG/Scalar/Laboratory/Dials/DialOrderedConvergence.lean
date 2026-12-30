import QG.Scalar.Laboratory.Dials.DialOrderedBlocks
import QG.Scalar.Laboratory.Dials.DialTensorSmoothing

/-! Uniform bounds and strong convergence in the original ordered L² sector. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

/-- The transport through the unitary chart preserves the one-leg power bound. -/
theorem dialOrderedMap_norm_apply_le (A : dialScreen →L[ℂ] dialScreen) (n : ℕ)
    (v : dialOrderedSpace n) : ‖dialOrderedMap A n v‖ ≤ ‖A‖ ^ n * ‖v‖ := by
  let U := dialOrderedChart n
  let T := dialTensorMap A n
  change ‖U (T (U.symm v))‖ ≤ _
  calc
    _ = ‖T (U.symm v)‖ := U.norm_map _
    _ ≤ ‖T‖ * ‖U.symm v‖ := T.le_opNorm _
    _ ≤ ‖A‖ ^ n * ‖U.symm v‖ :=
      mul_le_mul_of_nonneg_right (dialTensorMap_norm_le A n) (norm_nonneg _)
    _ = _ := congrArg (fun z : ℝ => ‖A‖ ^ n * z) (U.symm.norm_map v)

/-- Uniformly bounded strong approximation on the physical one-body space
converges strongly on every original ordered sector, in its Lebesgue L² norm. -/
theorem dialOrderedMap_tendsto {α : Type*} {l : Filter α} {M : α → dialScreen →L[ℂ] dialScreen}
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ j, ‖M j‖ ≤ C)
    (hM : ∀ v, Tendsto (fun j => M j v) l (𝓝 v)) (n : ℕ) (v : dialOrderedSpace n) :
    Tendsto (fun j => dialOrderedMap (M j) n v) l (𝓝 v) := by
  let U := dialOrderedChart n
  have hT := dialTensorMap_tendsto hC hNorm hM n (U.symm v)
  have hU := (U.continuous.continuousAt (x := U.symm v)).tendsto.comp hT
  change Tendsto (fun j => dialOrderedMap (M j) n v) l (𝓝 (U (U.symm v))) at hU
  simpa only [U.apply_symm_apply] using hU

end QG.Scalar.Laboratory
