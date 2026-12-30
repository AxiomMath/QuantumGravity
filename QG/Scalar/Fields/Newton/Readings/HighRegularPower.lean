import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous
import QG.Spectral.Core

/-! Continuity in the powers of the joint energy and regularity of products. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Dynamics.Radiation QG.Spectral
open private broad_regular_mul from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {J : Spectrum H} {I : Set ℝ}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- Strong continuity and the uniform `2*m` bound imply continuity on
order `m` for each fixed incident vector. -/
theorem high_regular_power (hJ : J.nonnegative) {k : ℕ} {T : ℝ → EndJ}
    (hT : BroadRegular J I k T) (v : Core) (m : ℕ) :
    ContinuousOn (fun s => movingCorePower J m (T s v)) I := by
  obtain ⟨C, _, hBound⟩ := hT.2 (2*m)
  let B := 2 * C * ‖movingCorePower J (2*m+k) v‖
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hProduct : Tendsto (fun s => dist (T s v).val (T t v).val * B) (𝓝[I] t) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_iff_dist_tendsto_zero.mp (hT.1 v t ht).tendsto).mul_const B
  have hRoot : Tendsto (fun s => Real.sqrt (dist (T s v).val (T t v).val * B)) (𝓝[I] t) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hProduct
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hRoot
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dist_eq_norm, dist_eq_norm]
  have hHigh : ‖movingCorePower J (2*m) (T s v) - movingCorePower J (2*m) (T t v)‖ ≤ B := by
    exact (norm_sub_le _ _).trans
      ((add_le_add (hBound s hs v) (hBound t ht v)).trans_eq (by dsimp only [B]; ring))
  have hZero : ScalarModel.Graph (J.power 0) ((T s v).val - (T t v).val) ((T s v).val - (T t v).val) :=
    (powerZero J _ _).mpr rfl
  obtain ⟨z, hz, hzN⟩ := powerMidpoint hJ (Nat.cast_nonneg (2*m)) hZero
    (graphSub (movingCorePower_graph J (2*m) (T s v)) (movingCorePower_graph J (2*m) (T t v)))
  rw [show (0 + ((2*m : ℕ) : ℝ))/2 = (m : ℝ) by push_cast; ring] at hz
  rw [graphUnique hz (graphSub (movingCorePower_graph J m (T s v)) (movingCorePower_graph J m (T t v)))] at hzN
  exact Real.le_sqrt_of_sq_le (hzN.trans (mul_le_mul_of_nonneg_left hHigh (norm_nonneg _)))

/-- Products of regular families have the sum of the losses in graph order. -/
theorem high_regular_mul (hJ : J.nonnegative) {k l : ℕ} {T U : ℝ → EndJ}
    (hT : BroadRegular J I k T) (hU : BroadRegular J I l U) :
    BroadRegular J I (k+l) (fun s => T s * U s) :=
  broad_regular_mul hT hU (high_regular_power hJ hU)

end QG.Scalar.Fields
