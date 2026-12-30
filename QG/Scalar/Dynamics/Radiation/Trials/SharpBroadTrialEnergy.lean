import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialEnergy

/-! Exact finite support of the full signed trial scalar on fixed mass collars. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The same finite list gives the exact signed scalar throughout its live collar. -/
theorem broad_trial_energy_live {l d : ℝ} {B : Finset ℕ} (hl : 0 ≤ l) (hd : 0 < d)
    (hB : HighLive (c.mass*S.blocks.a) d B) {y : Amp}
    (hy : l*xNorm 0 y^2 ∈ Icc (31/32*d) (33/32*d)) :
    broadTrialEnergy S trial l y =
      normAmp y^2 + ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c y) l i := by
  rw [broadTrialEnergy, tsum_eq_sum (s := B) fun i hi =>
    high_mass_miss_value S.design trial.stages l hl y i ((hB.move hd hy).2 i hi)]

/-- Below the first mass collar every signed row vanishes. -/
theorem broad_trial_energy_free {l : ℝ} (hl : 0 ≤ l) {y : Amp}
    (hy : l*xNorm 0 y^2 ≤ 9/16*(c.mass*S.blocks.a)) :
    broadTrialEnergy S trial l y = normAmp y^2 := by
  have hMass : 0 ≤ (9/16:ℝ)*(c.mass*S.blocks.a) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) S.blocks.a_pos.le)
  have hZero (i : ℕ) : newtonSignedValue S.design trial.stages (toAmp c y) l i = 0 := by
    have hi : 1 ≤ scale i := by
      unfold scale
      exact one_le_pow₀ (by norm_num)
    exact high_mass_miss_value S.design trial.stages l hl y i
      (.inl (hy.trans (le_mul_of_one_le_right hMass hi)))
  simp only [broadTrialEnergy, hZero, tsum_zero, add_zero]

theorem broad_trial_energy_zero {l : ℝ} (hl : 0 ≤ l) : broadTrialEnergy S trial l 0 = 0 := by
  have hFree : l*xNorm 0 (0 : Amp)^2 ≤ 9/16*(c.mass*S.blocks.a) := by
    rw [QG.Scalar.Geometry.Dirichlet.xNorm_zero_eq_normAmp, normAmp_zero, zero_pow (by decide),
      mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) S.blocks.a_pos.le)
  rw [broad_trial_energy_free S trial hl hFree, normAmp_zero, zero_pow (by decide)]

end QG.Scalar.Dynamics.Radiation
