import QG.Scalar.BlackHoles.Barriers.Apertures.MeshEntropyIntegral
import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerSource

/-! Checked entropy upper bound and its consequence before the source is exhausted. -/

noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
open Set MeasureTheory
open QG.ScalarModel.BH (sigmaRate Barrier)
open QG.Canonical.BH

namespace QG.Scalar.Barriers

private theorem retained_meshEntropy_check :
    MeshEntropy.totalUpper = (25 * 20787836570596 : ℚ)/(157 * 256 * 10^12) := by
  decide +kernel

theorem sigma_mesh_lt (F : Barrier) : sigmaRate F < 13/1000 := by
  have h := MeshEntropy.retainedSigma_le F
  have hu := (sigma_retained_bounds F).2
  rw [retained_meshEntropy_check] at h
  push_cast at h
  have hnum : (25 * 20787836570596 : ℝ)/(157 * 256 * 10^12) + 106/10^13 < 13/1000 := by norm_num
  linarith only [h, hu, hnum]

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

private theorem oldEntropy_exhaustion_lt_three :
    oldEntropy a F i (sourceEnd a i) < 3 := by
  have hs := sourceEnd_bounds a i
  have h₀ : 0 ≤ sourceEnd a i := by linarith [hs.1]
  have ht := sourceEnd_before_extinction a F i (by linarith [alpha_mesh_lt F])
  have hi := oldEntropy_integral a F i h₀ le_rfl ht
  rw [oldEntropy_initial, sub_zero] at hi
  rw [← hi]
  have sub : uIcc 0 (sourceEnd a i) ⊆ Iio (extinction a F i) := by
    rw [uIcc_of_le h₀]
    exact fun _ hy => hy.2.trans_lt ht
  have hc : ContinuousOn (fun y => sigmaRate F / muLaw a F i y) (uIcc 0 (sourceEnd a i)) :=
    continuousOn_const.div ((mass_smooth a F i 1).continuousOn.mono sub)
      fun _ hy => (mass_pos a F i (sub hy)).ne'
  calc
    _ ≤ ∫ _ : ℝ in 0..sourceEnd a i, (13/900 : ℝ) := by
      refine intervalIntegral.integral_mono_on h₀ hc.intervalIntegrable intervalIntegrable_const fun y hy => ?_
      have hb := (mass_before_source_mesh a F i hy).1
      change sigmaRate F / muLaw a F i y ≤ 13/900
      rw [div_le_iff₀ (by linarith : 0 < muLaw a F i y)]
      linarith only [hb, sigma_mesh_lt F]
    _ < _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith [hs.2]

/-- Before and at exhaustion, the old entropy lies below the area at exhaustion. -/
theorem oldEntropy_before_exhaustion_lt_area {y : ℝ} (hy : y ≤ sourceEnd a i) :
    oldEntropy a F i y < 4 * Real.pi * atExhaustion a F i ^ 2 := by
  have hs := sourceEnd_bounds a i
  have h₀ : 0 ≤ sourceEnd a i := by linarith [hs.1]
  have ht := sourceEnd_before_extinction a F i (by linarith [alpha_mesh_lt F])
  have hi := oldEntropy_integral a F i hy le_rfl ht
  have hnonneg : 0 ≤ ∫ t in y..sourceEnd a i, sigmaRate F / muLaw a F i t :=
    intervalIntegral.integral_nonneg hy fun t ht' =>
      div_nonneg (sigmaRate_pos F).le (mass_pos a F i (ht'.2.trans_lt ht)).le
  have hmono : oldEntropy a F i y ≤ oldEntropy a F i (sourceEnd a i) := by linarith only [hi, hnonneg]
  have hb : 9/10 < atExhaustion a F i := (mass_before_source_mesh a F i ⟨h₀, le_rfl⟩).1
  have hsq : (9/10 : ℝ)^2 < atExhaustion a F i ^ 2 :=
    pow_lt_pow_left₀ hb (by norm_num) (by decide : 2 ≠ 0)
  calc
    _ ≤ oldEntropy a F i (sourceEnd a i) := hmono
    _ < 3 := oldEntropy_exhaustion_lt_three a F i
    _ ≤ (4 * 3) * (9/10 : ℝ)^2 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_three]) hsq.le (by positivity) (by positivity)

end QG.Scalar.Barriers
