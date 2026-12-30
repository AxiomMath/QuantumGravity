import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFrameTail

/-! Number-graph bounds and rapid number tails in the bounded orbit frame. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open private broadWait_column_marginals broadWait_displacement_number
  broadWait_number_scaling broadWait_weyl_cost broadWait_weyl_cost_pos
  from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_real from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private number_graph_split from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {v : ℕ → completedHilbert.E} {L : ℕ → ℝ}

/-- The displaced and dilated joint column has a polynomial number-graph
bound at every fixed order. -/
private theorem orbit_joint_frame_count_order (c : Constants) (hL : Tendsto L atTop atTop)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : OrbitLabels c L y) (m : ℕ) :
    ∀ᶠ n in atTop, (base c).F.number.graphBound m
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n))
      (L n ^ (4 * m + 4)) := by
  let C := broadWait_weyl_cost m
  have hC : 0 ≤ C := (broadWait_weyl_cost_pos m).le
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop (C * 2 ^ (2 * m)),
    hy.smooth, hy.size,
    broadWait_column_marginals (x := base c) completedSectors rfl hL hv (m + 1) (ξ := 1) one_pos]
    with n hLn hCost hSmooth hSize hGraph
  let a := L n • toAmp c (y n)
  have hLn₀ : 0 < L n := zero_lt_one.trans_le hLn
  have ha : Amplitude a := by
    change Amplitude (L n • toAmp c (y n))
    rw [amp_real_smul]
    exact amplitude_smul _ hSmooth.2
  have hNorm : normAmp a ≤ L n ^ 2 := by
    change normAmp (L n • toAmp c (y n)) ≤ L n ^ 2
    rw [normAmp_smul_real hSmooth.2 hLn₀.le, pow_two]
    have hSize' : L n ^ (1 / 20000 : ℝ) ≤ L n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hLn (by norm_num : (1 / 20000 : ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_left (hSize.trans hSize') hLn₀.le
  have hRadius : 1 + normAmp a ≤ 2 * L n ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hLn) hNorm
  have hDisp := broadWait_displacement_number (x := base c) m ha hGraph.1
  apply (transportBound (broadWait_number_scaling (x := base c) hLn₀)
    m _ (L n ^ (4 * m + 4))).mp
  change (base c).F.number.graphBound m ((base c).F.D a (v n)) _
  apply graphBound_mono_carry _ hDisp
  rw [Real.rpow_one]
  change C * (1 + normAmp a) ^ (2 * m) * L n ≤ _
  calc
    _ ≤ C * (2 * L n ^ 2) ^ (2 * m) * L n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hRadius _) hC) hLn₀.le
    _ = (C * 2 ^ (2 * m)) * L n ^ (4 * m + 1) := by
      rw [mul_pow, ← pow_mul, show 2 * (2 * m) = 4 * m by omega, pow_succ]
      ring
    _ ≤ L n ^ 2 * L n ^ (4 * m + 1) := mul_le_mul_of_nonneg_right
      (hCost.trans (by
        rw [pow_two]
        exact le_mul_of_one_le_right hLn₀.le hLn)) (by positivity)
    _ = L n ^ (4 * m + 3) := by rw [← pow_add, show 2 + (4 * m + 1) = 4 * m + 3 by omega]
    _ ≤ L n ^ (4 * m + 4) := pow_le_pow_right₀ hLn (by omega)

/-- The third number graph in the laboratory frame has cost at most `L^16`. -/
theorem OrbitLabels.frame_count (c : Constants) (hL : Tendsto L atTop atTop)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : OrbitLabels c L y) :
    ∀ᶠ n in atTop, (base c).F.number.graphBound 3
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)) (L n ^ 16) :=
  orbit_joint_frame_count_order c hL hv hy 3

/-- The laboratory-frame count cutoff at the ceiling of `l^4` leaves a
rapid tail on joint incident columns when `l` is at least `L^10`. -/
theorem OrbitLabels.frame_tail (c : Constants) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {v : ℕ → completedHilbert.E} (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : OrbitLabels c L y) {l : ℕ → ℝ} (hl : ∀ᶠ n in atTop, L n ^ 10 ≤ l n) :
    ∀ᶠ n in atTop,
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let m : ℕ := ⌈(l n) ^ 4⌉₊
      ‖(base c).F.number.P (Iic (m : ℝ)) u - u‖ ≤ ((l n) ^ 120)⁻¹ := by
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hl,
    orbit_joint_frame_count_order c hL hv hy 50] with n hLn hln hGraph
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

end QG.Scalar.Dynamics.Einstein
