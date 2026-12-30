import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadDates

/-! The same incident joint projection for the local and global tests of `sp:II:dy:hits`.
Only the spatial estimates require this cut. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Radiation QG.Spectral
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {v : ℕ → H.E}

/-- Truncate fluctuations at L^(1/8), with the powers needed by both
position tests on the very same column. -/
theorem JointColumn.opening_band (hv : JointColumn E L v) (hE : E.nonnegative)
    (hL : Tendsto L atTop atTop) :
    let w := fun n => E.P (Iic (L n^(1/8:ℝ))) (v n)
    JointColumn E L w ∧ ∀ᶠ n in atTop,
      E.P (Iic (L n^(1/8:ℝ))) (w n) = w n ∧
      ‖w n‖ ≤ ‖v n‖ ∧ ‖v n‖ ≤ L n^(1/4:ℝ) ∧
      E.graphBound 16 (v n) (L n^(1/4:ℝ)) ∧
      E.graphBound 16 (w n) (L n^(1/4:ℝ)) ∧
      E.graphBound 46 (w n) (L n^(1/4:ℝ)) ∧
      ‖v n - w n‖ ≤ (L n^8)⁻¹ := by
  intro w
  have cut (n : ℕ) {p M : ℝ} (h : E.graphBound p (v n) M) : E.graphBound p (w n) M := by
    obtain ⟨y,hy,hM⟩ := h
    exact ⟨_,projectionGraph measurableSet_Iic (powerMeas p) hy,
      ((fromSpectral E).contract measurableSet_Iic y).trans hM⟩
  refine ⟨fun m p hp => ?_,?_⟩
  · obtain ⟨C,hC,h⟩ := hv m p hp
    exact ⟨C,hC,h.mono fun n hn => cut n hn⟩
  obtain ⟨A,hA,h⟩ := hv.price hL 80
  filter_upwards [h,hA (1/4) (by norm_num),hL.eventually_ge_atTop 1] with n ha hPrice hl
  obtain ⟨y,hy,hM⟩ := ha.2
  norm_num only [Nat.cast_ofNat] at hy
  have hp := zero_lt_one.trans_le hl
  rw [abs_of_nonneg ha.1,zero_add] at hPrice
  have price {p : ℝ} (h : p ≤ 80) : E.graphBound p (v n) (L n^(1/4:ℝ)) := by
    obtain ⟨z,hz,hzN⟩ := powerMono hE h hy
    exact ⟨z,hz,hzN.trans (hM.trans hPrice)⟩
  obtain ⟨x,hx,hxN⟩ := price (by norm_num : (0:ℝ) ≤ 80)
  rw [powerZero] at hx
  have h16 := price (by norm_num : (16:ℝ) ≤ 80)
  refine ⟨?_,(fromSpectral E).contract measurableSet_Iic _,(congrArg norm hx).le.trans hxN,h16,
    cut n h16,cut n (price (by norm_num)),?_⟩
  · let I := Iic (L n^(1/8:ℝ))
    change (E.P I * E.P I) (v n) = E.P I (v n)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let d := L n^(1/8:ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hp _
  have diff : v n - w n = E.P (Ioi d) (v n) := by
    rw [sub_eq_iff_eq_add]
    exact (idealColourCut_energy_split E d (v n)).symm.trans (add_comm _ _)
  rw [diff]
  calc
    _ ≤ (1+d)^(-(80:ℝ)) * ‖y‖ := softFlight_high_tail E (by norm_num) hd.le hy
    _ ≤ d^(-(80:ℝ)) * L n^(1/4:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos hd (by linarith) (by norm_num))
        (hM.trans hPrice) (norm_nonneg _) (by positivity)
    _ ≤ L n^(-(8:ℝ)) := by
      dsimp only [d]
      rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = _ := by rw [Real.rpow_neg hp.le, ← Real.rpow_natCast (L n) 8]; norm_num

end QG.Scalar.Dynamics.Einstein
