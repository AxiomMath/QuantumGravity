import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Rapid spectral tails and joint graph bounds after one cutoff. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A cutoff at L retains a single joint column and discards a rapid tail. -/
theorem broad_tail_expand {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {u : ℕ → H.E}
    (hu : ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ‖u n‖ ≤ L n^ξ)
    (ht : ∀ ξ > (0:ℝ), ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖E.P (Ioi (L n^ξ)) (u n)‖ ≤ L n^(-p)) :
    ∃ v, Einstein.JointColumn E L v ∧ ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖u n - v n‖ ≤ L n^(-p) := by
  let v (n : ℕ) := E.P (Iic (L n)) (u n)
  refine ⟨v, ?_, ?_⟩
  · intro m p hp
    let ξ := min 1 (p/((m:ℝ)+1))
    have hξ : 0 < ξ := lt_min zero_lt_one (div_pos hp (by positivity))
    have hξ₁ : ξ ≤ 1 := min_le_left _ _
    have hξp : ξ*((m:ℝ)+1) ≤ p := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    refine ⟨(2:ℝ)^m+2^m, by positivity, ?_⟩
    filter_upwards [hL.eventually_ge_atTop (1:ℝ), hu ξ hξ, ht ξ hξ ((m:ℝ)+1) (by positivity)]
      with n hn hNorm hTail
    have hLn : 0 < L n := zero_lt_one.trans_le hn
    let R := L n^ξ
    have hR : 1 ≤ R := Real.one_le_rpow hn hξ.le
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hRL : R ≤ L n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn hξ₁
    let low := E.P (Iic R) (u n)
    let high := E.P (Iic (L n)) (E.P (Ioi R) (u n))
    have hLowCap : E.P (Iic R) low = low :=
      DFunLike.congr_fun (Fields.wickVertexDyadic_windowAbsorb E (le_refl R)).1 (u n)
    have hHighCap : E.P (Iic (L n)) high = high :=
      DFunLike.congr_fun (Fields.wickVertexDyadic_windowAbsorb E (le_refl (L n))).1
        (E.P (Ioi R) (u n))
    have hLowFixed : E.P (Iic (L n)) low = low :=
      DFunLike.congr_fun (Fields.wickVertexDyadic_windowAbsorb E hRL).1 (u n)
    have hSplit : low + E.P (Ioi R) (u n) = u n := by
      rw [← compl_Iic, ← shell_impulse_projection_error E measurableSet_Iic]
      dsimp only [low]
      abel
    have hvSplit : v n = low + high := by
      change E.P (Iic (L n)) (u n) = _
      rw [← hSplit, map_add, hLowFixed]
    have hLowNorm : ‖low‖ ≤ R := ((fromSpectral E).contract measurableSet_Iic _).trans hNorm
    have hHighNorm : ‖high‖ ≤ (L n)^(-((m:ℝ)+1)) :=
      ((fromSpectral E).contract measurableSet_Iic _).trans hTail
    obtain ⟨a, ha, haNorm⟩ :=
      reached_wait_capped_power E hE hRpos.le (Nat.cast_nonneg m) hLowCap
    obtain ⟨b, hb, hbNorm⟩ :=
      reached_wait_capped_power E hE hLn.le (Nat.cast_nonneg m) hHighCap
    have hCap (r : ℝ) (hr : 1 ≤ r) : (1+r)^(m:ℝ) ≤ (2:ℝ)^m * r^(m:ℝ) := by
      calc
        _ ≤ (2*r)^(m:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only [hr]) (Nat.cast_nonneg m)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hr), Real.rpow_natCast (2:ℝ)]
    have haBound : ‖a‖ ≤ (2:ℝ)^m*(L n)^p := calc
      _ ≤ ((2:ℝ)^m*R^(m:ℝ))*R :=
        haNorm.trans (mul_le_mul (hCap R hR) hLowNorm (norm_nonneg _) (by positivity))
      _ = (2:ℝ)^m*(L n)^(ξ*((m:ℝ)+1)) := by
        rw [mul_assoc, ← Real.rpow_add_one hRpos.ne', Real.rpow_mul hLn.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hξp) (by positivity)
    have hbBound : ‖b‖ ≤ (2:ℝ)^m*(L n)^p := calc
      _ ≤ ((2:ℝ)^m*(L n)^(m:ℝ))*(L n)^(-((m:ℝ)+1)) :=
        hbNorm.trans (mul_le_mul (hCap (L n) hn) hHighNorm (norm_nonneg _) (by positivity))
      _ = (2:ℝ)^m*(L n)^(-1:ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hLn, show (m:ℝ)+(-((m:ℝ)+1)) = -1 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hp])) (by positivity)
    have hGraph : Graph (E.power m) (low+high) (a+b) :=
      graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp ha) (graphMem.mp hb))
    refine ⟨a+b, hvSplit.symm ▸ hGraph, ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add haBound hbBound)
  · intro p hp
    filter_upwards [ht 1 zero_lt_one p hp] with n hTail
    simpa only [Real.rpow_one, ← compl_Iic, ← shell_impulse_projection_error E measurableSet_Iic, v]
      using hTail

/-- A high enough fixed graph order bounds the tail at every positive power of L. -/
theorem broad_tail_column {H : Hilbert} {E : Spectrum H} (_hE : E.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {u : ℕ → H.E}
    (hu : Einstein.JointColumn E L u) (ξ p : ℝ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ‖E.P (Ioi (L n^ξ)) (u n)‖ ≤ L n^(-p) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((p+(1+p))/ξ)
  have hOrder : p+(1+p) ≤ ξ*(m:ℝ) := by
    simpa only [mul_comm (m:ℝ) ξ] using ((div_lt_iff₀ hξ).1 hm).le
  obtain ⟨C, hC, hGraph⟩ := hu m p hp
  filter_upwards [hGraph, hL.eventually_ge_atTop (max 1 C)] with n hz hn
  have hLn₁ : 1 ≤ L n := (le_max_left _ _).trans hn
  have hLn : 0 < L n := zero_lt_one.trans_le hLn₁
  have hCL : C ≤ L n := (le_max_right _ _).trans hn
  obtain ⟨z, hz, hzNorm⟩ := hz
  have hNorm : ‖z‖ ≤ (L n)*(L n)^p :=
    hzNorm.trans (mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hLn.le p))
  have hCut : 0 < L n^ξ := Real.rpow_pos_of_pos hLn ξ
  have hWeight : (1+L n^ξ)^(-(m:ℝ)) ≤ (L n)^(-(p+(1+p))) := calc
    _ ≤ ((L n)^ξ)^(-(m:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hCut (le_add_of_nonneg_left zero_le_one)
        (neg_nonpos.mpr (Nat.cast_nonneg m))
    _ = (L n)^(-(ξ*(m:ℝ))) := by rw [← Real.rpow_mul hLn.le, mul_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLn₁ (by linarith only [hOrder])
  calc
    _ ≤ (1+L n^ξ)^(-(m:ℝ)) * ‖z‖ :=
      softFlight_high_tail E (Nat.cast_nonneg m) hCut.le hz
    _ ≤ (L n)^(-(p+(1+p)))*((L n)*(L n)^p) := mul_le_mul hWeight hNorm (norm_nonneg _) (by positivity)
    _ = (L n)^(-(p+(1+p)))*(L n)^(1+p) := by rw [Real.rpow_add hLn, Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hLn, show -(p+(1+p))+(1+p) = -p by ring]

end QG.Scalar.Dynamics.Radiation
