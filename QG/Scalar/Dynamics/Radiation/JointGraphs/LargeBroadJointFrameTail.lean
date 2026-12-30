import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadNumberDamp

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private number_graph_split from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The laboratory-frame count cutoff at the ceiling of `l^4` leaves a
rapid tail on joint incident columns when `l` is at least `L^10`. -/
theorem broad_joint_frame_tail (c : Constants) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {v : ℕ → completedHilbert.E} (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : BroadLabels c L y) {l : ℕ → ℝ} (hl : ∀ᶠ n in atTop, L n ^ 10 ≤ l n) :
    ∀ᶠ n in atTop,
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let m : ℕ := ⌈(l n) ^ 4⌉₊
      ‖(base c).F.number.P (Iic (m : ℝ)) u - u‖ ≤ ((l n) ^ 120)⁻¹ := by
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hl,
    broad_joint_frame_count_order c hL hv hy 50] with n hLn hln hGraph
  let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
  let m : ℕ := ⌈(l n) ^ 4⌉₊
  change ‖(base c).F.number.P (Iic (m : ℝ)) u - u‖ ≤ _
  have hl₁ : 1 ≤ l n := (one_le_pow₀ hLn).trans hln
  have hl₀ : 0 < l n := zero_lt_one.trans_le hl₁
  have hTail := (number_graph_split (base c).F (p := 50) (Nat.cast_nonneg m) hGraph).2
  have hPrice : L n ^ 204 ≤ l n ^ 21 := calc
    _ ≤ L n ^ (10 * 21 : ℕ) := pow_le_pow_right₀ hLn (by decide)
    _ = (L n ^ 10) ^ 21 := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hln _
  have hCut : l n ^ 4 ≤ 1 + (m : ℝ) :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)
  have hDecay : (1 + (m : ℝ)) ^ (-(50 : ℝ)) ≤ (l n ^ 200)⁻¹ := calc
    _ = ((1 + (m : ℝ)) ^ (50 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      norm_num
    _ ≤ ((l n ^ 4) ^ (50 : ℕ))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ (by positivity) hCut _)
    _ = _ := by rw [← pow_mul]
  rw [norm_sub_rev]
  calc
    _ ≤ (1 + (m : ℝ)) ^ (-(50 : ℝ)) * L n ^ 204 := hTail
    _ ≤ (l n ^ 200)⁻¹ * l n ^ 21 :=
      mul_le_mul hDecay hPrice (by positivity) (by positivity)
    _ ≤ (l n ^ 120)⁻¹ := by
      rw [← div_eq_inv_mul, inv_eq_one_div]
      apply (div_le_div_iff₀ (pow_pos hl₀ _) (pow_pos hl₀ _)).2
      simpa only [one_mul, ← pow_add] using
        pow_le_pow_right₀ hl₁ (show (21 + 120 : ℕ) ≤ 200 by decide)

end QG.Scalar.Dynamics.Radiation
