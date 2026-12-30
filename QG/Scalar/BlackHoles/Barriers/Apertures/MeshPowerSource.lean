import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerCertificate
import QG.Scalar.BlackHoles.Barriers.Apertures.Windows

/-! Source-interval mass and exhaustion entropy from the certified power upper bound. -/

noncomputable section

open Set MeasureTheory
open QG.ScalarModel.BH (alpha sigmaRate Barrier)
open QG.Canonical.BH

namespace QG.Scalar.Barriers

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

theorem mass_before_source_mesh {y : ℝ} (hy : y ∈ Icc 0 (sourceEnd a i)) :
    muLaw a F i y ∈ Ioo (9/10) 1 := by
  have hα := alpha_mesh_lt F
  have ht := hy.2.trans_lt (sourceEnd_before_extinction a F i (by linarith))
  have hp := mass_pos a F i ht
  have hc := mass_cube a F i ht
  have hm := mf_pos a i
  have hy' : y ≤ 200 * mf a i ^ 3 := hy.2
  have hmass := pow_lt_pow_left₀ (mf_bounds a i).1 (by norm_num : (0:ℝ) ≤ 31/32) (by decide : 3 ≠ 0)
  have hprod := mul_le_mul_of_nonneg_left hy' (alpha_pos F).le
  have hαm := mul_lt_mul_of_pos_right hα (pow_pos hm 3)
  have hlow : (9/10 : ℝ)^3 < (1 - 600/3100) * mf a i ^ 3 := by
    norm_num at hmass ⊢
    linarith only [hmass]
  constructor
  · by_contra! hn
    have hpow := pow_le_pow_left₀ hp.le hn 3
    nlinarith only [hpow, hc, hprod, hαm, hlow]
  · have h0 : (0 : ℝ) < extinction a F i := hy.1.trans_lt ht
    have hle := (mass_decreasing a F i).antitoneOn h0 ht hy.1
    rw [mass_initial] at hle
    exact hle.trans_lt (mf_bounds a i).2

theorem oldEntropy_at_exhaustion_mesh (hσ : sigmaRate F ≤ 0.0036) :
    oldEntropy a F i (sourceEnd a i) < 0.8 ∧ 0.8 < 4 * Real.pi * atExhaustion a F i ^ 2 := by
  have ht := sourceEnd_before_extinction a F i (by linarith [alpha_mesh_lt F])
  have hs := sourceEnd_bounds a i
  have h₀ : 0 ≤ sourceEnd a i := by linarith [hs.1]
  constructor
  · have hi := oldEntropy_integral a F i h₀ le_rfl ht
    rw [oldEntropy_initial, sub_zero] at hi
    rw [← hi]
    have sub : uIcc 0 (sourceEnd a i) ⊆ Iio (extinction a F i) := by
      rw [uIcc_of_le h₀]
      exact fun _ hy => hy.2.trans_lt ht
    have hc : ContinuousOn (fun y => sigmaRate F / muLaw a F i y) (uIcc 0 (sourceEnd a i)) :=
      continuousOn_const.div ((mass_smooth a F i 1).continuousOn.mono sub)
        fun _ hy => (mass_pos a F i (sub hy)).ne'
    calc
      _ ≤ ∫ _ : ℝ in 0..sourceEnd a i, (0.004 : ℝ) := by
        refine intervalIntegral.integral_mono_on h₀ hc.intervalIntegrable intervalIntegrable_const
          fun y hy => ?_
        have hb := (mass_before_source_mesh a F i hy).1
        change sigmaRate F / muLaw a F i y ≤ 0.004
        rw [div_le_iff₀ (by linarith : 0 < muLaw a F i y)]
        linarith
      _ < _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith [hs.2]
  · have hb : 9/10 < atExhaustion a F i := (mass_before_source_mesh a F i ⟨h₀, le_rfl⟩).1
    have hsq : 0.81 < atExhaustion a F i ^ 2 := by nlinarith
    nlinarith [Real.pi_gt_three]

end QG.Scalar.Barriers
