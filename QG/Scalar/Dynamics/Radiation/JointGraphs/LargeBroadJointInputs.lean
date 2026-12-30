import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private broadWait_column_marginals broadWait_displacement_number
  broadWait_number_scaling broadWait_weyl_cost broadWait_weyl_cost_pos
  from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_real from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {v : ℕ → completedHilbert.E} {L : ℕ → ℝ}

/-- Joint columns meet the broad input bounds at unit reference radius. -/
theorem broad_joint_inputs (c : Constants) (hL : Tendsto L atTop atTop)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v) :
    BroadInputs (base c) L (fun _ => 1) L v := by
  have hMarginal (m : ℕ) :=
    broadWait_column_marginals (x := base c) completedSectors rfl hL hv m (ξ := 1) one_pos
  constructor
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hMarginal 0] with n hLn hGraph
    exact ⟨le_rfl, Real.one_le_rpow hLn (by norm_num), graphBound_to_norm_rare (by
      simpa only [Nat.cast_zero, Real.rpow_one] using hGraph.2)⟩
  · intro m
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hMarginal m] with n hLn hGraph
    have hEnergy : (base c).F.energy.graphBound m (v n) (L n) := by
      simpa only [Real.rpow_one] using hGraph.2
    apply graphBound_mono_carry _ hEnergy
    simp only [one_pow, mul_one]
    linarith

/-- The displaced and dilated joint column has a polynomial number-graph
bound at every fixed order. -/
theorem broad_joint_frame_count_order (c : Constants) (hL : Tendsto L atTop atTop)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : BroadLabels c L y) (m : ℕ) :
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
theorem broad_joint_frame_count (c : Constants) (hL : Tendsto L atTop atTop)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {y : ℕ → Amp} (hy : BroadLabels c L y) :
    ∀ᶠ n in atTop, (base c).F.number.graphBound 3
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)) (L n ^ 16) :=
  broad_joint_frame_count_order c hL hv hy 3

end QG.Scalar.Dynamics.Radiation
