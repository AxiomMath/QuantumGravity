import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! Graph bounds for the doubly projected generator and its cut error. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The two discarded tails each cost one shifted joint power. -/
theorem broad_cut_price {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    {T : ℝ → Module.End ℂ (movingEnergyCore J)} {k : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h0 : ∀ s, movingCoreBound (T s) 0 k K)
    (h1 : ∀ s, movingCoreBound (T s) 1 k K)
    {A : ℕ → ℝ → Op H}
    (hA : ∀ (n : ℕ) (s : ℝ) (v w : movingEnergyCore J), J.P (Iic (n : ℝ)) v.1 = w.1 →
      A n s v.1 = J.P (Iic (n : ℝ)) (T s w).1)
    (n : ℕ) (s : ℝ) (v : movingEnergyCore J) :
    ‖A n s v.1‖ ≤ K * ‖movingCorePower J k v‖ ∧
      ‖A n s v.1 - (T s v).1‖ ≤ (2 * K / (1 + n : ℝ)) * ‖movingCorePower J (k + 1) v‖ := by
  let P := J.P (Iic (n : ℝ))
  let Q := J.P (Ioi (n : ℝ))
  let B : ℝ := 1 + n
  have hB : 0 ≤ B⁻¹ := by positivity
  have hSplit (u : H.E) : P u + Q u = u := idealColourCut_energy_split J n u
  have hContract (u : H.E) : ‖P u‖ ≤ ‖u‖ :=
    (fromSpectral J).contract measurableSet_Iic u
  have hProject (m : ℕ) : Graph (J.power m) (P v.1) (P (movingCorePower J m v)) :=
    projectionGraph measurableSet_Iic (powerMeas m) (movingCorePower_graph J m v)
  let w : movingEnergyCore J :=
    ⟨P v.1, (Submodule.mem_iInf _).mpr fun m => (hProject m).1⟩
  have hwPower (m : ℕ) : movingCorePower J m w = P (movingCorePower J m v) :=
    graphUnique (movingCorePower_graph J m w) (hProject m)
  have hValue : A n s v.1 = P (T s w).1 := hA n s v w rfl
  have hBound (u : movingEnergyCore J) : ‖(T s u).1‖ ≤ K * ‖movingCorePower J k u‖ := by
    have hz := movingCorePower_graph J 0 (T s u)
    rw [Nat.cast_zero, powerZero] at hz
    simpa only [← hz] using h0 s u
  constructor
  · rw [hValue]
    exact (hContract _).trans ((hBound w).trans
      (mul_le_mul_of_nonneg_left (by rw [hwPower]; exact hContract _) hK))
  · have hTail {u z : H.E} (hz : Graph (J.power 1) u z) : ‖Q u‖ ≤ B⁻¹ * ‖z‖ := by
      simpa only [Real.rpow_neg_one] using
        softFlight_high_tail J (d := (n : ℝ)) zero_le_one (Nat.cast_nonneg n) hz
    have hNext : Graph (J.power 1) (movingCorePower J k v) (movingCorePower J (k + 1) v) := by
      apply (powerProduct hJ (movingCorePower_graph J k v) 1 _).mpr
      simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph J (k + 1) v
    have hMono : ‖movingCorePower J k v‖ ≤ ‖movingCorePower J (k + 1) v‖ :=
      powerExpansive hJ zero_le_one hNext
    have hInput : ‖movingCorePower J k (w - v)‖ ≤ B⁻¹ * ‖movingCorePower J (k + 1) v‖ := by
      rw [map_sub, hwPower]
      have hDifference (u : H.E) : P u - u = -Q u := by
        rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq]
        exact hSplit u
      rw [hDifference, norm_neg]
      exact hTail hNext
    have hOutput : ‖Q (T s v).1‖ ≤ B⁻¹ * (K * ‖movingCorePower J (k + 1) v‖) :=
      (hTail (by simpa only [Nat.cast_one] using movingCorePower_graph J 1 (T s v))).trans
        (mul_le_mul_of_nonneg_left ((h1 s v).trans (mul_le_mul_of_nonneg_left hMono hK)) hB)
    have hDifference : P (T s w).1 - (T s v).1 =
        P (T s (w - v)).1 - Q (T s v).1 := by
      rw [map_sub, Submodule.coe_sub, map_sub, sub_sub, hSplit]
    rw [hValue, hDifference]
    calc
      _ ≤ ‖P (T s (w - v)).1‖ + ‖Q (T s v).1‖ := norm_sub_le _ _
      _ ≤ K * (B⁻¹ * ‖movingCorePower J (k + 1) v‖) +
          B⁻¹ * (K * ‖movingCorePower J (k + 1) v‖) :=
        add_le_add ((hContract _).trans ((hBound _).trans (mul_le_mul_of_nonneg_left hInput hK)))
          hOutput
      _ = _ := by
        dsimp only [B]
        rw [div_eq_mul_inv]
        ring

end QG.Scalar.Dynamics.Radiation
