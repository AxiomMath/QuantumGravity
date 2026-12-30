import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAnnularApprox
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDuhamelLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Annular approximants for the oriented Duhamel source. -/

noncomputable section

open Filter
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub)
open QG.Scalar.Laboratory (newton_energy_label newton_lower_label)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes

set_option autoImplicit false

/-- The same annular approximants converge in the fourth label norm and
under the quadratic Duhamel integral. -/
theorem response_duhamel_approx (c : Constants) (G : Phase → Phase) (T : ℝ)
    {u : Amp} (hu : Amplitude u) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) u)) :
    let I := fun y : Amp => ∫ s in 0..T, flightSpeed (T-s)
      (vacuumGradientSecond G (coordinates 2 (freeFlight s (toEnergy c y))))
    let N := fun y => normAmp (weightAmp (labelWeight 4) y)
    ∃ a : ℕ → Amp, (∀ n, Annular (a n)) ∧
      Tendsto (fun n => N (a n - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => N (a n)) atTop (𝓝 (N u)) ∧
      Tendsto (fun n => I (a n)) atTop (𝓝 (I u)) := by
  intro I N
  obtain ⟨a, ha, hNear⟩ := response_annular_approx 4 hu (hw 4)
  choose z hza using fun n => annularAmplitude_exists_label c.quantum (ha n) (score_screen (ha n))
  have hz (n : ℕ) : Annular (amplitude c.hbar (z n)) := (hza n).symm ▸ ha n
  have hW (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (a n)) := by
    rw [← hza n]
    exact weighted_amplitude_valid m c.quantum (z n)
  have hDiffW (n : ℕ) : Amplitude (weightAmp (labelWeight 4) (a n - u)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hW n 4) (hw 4)
  refine ⟨a, ha, hNear, ?_, ?_⟩
  · have hLp : Tendsto (fun n => ampLp (weightAmp (labelWeight 4) (a n))) atTop
        (𝓝 (ampLp (weightAmp (labelWeight 4) u))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine hNear.congr fun n => ?_
      rw [← ampLp_sub (hW n 4) (hw 4), ← weightAmp_sub, ampLp_norm (hDiffW n)]
    have hNorm (n : ℕ) := ampLp_norm (hW n 4)
    simpa only [hNorm, ampLp_norm (hw 4)] using hLp.norm
  · have hXu := (newton_energy_label c 2 hu (hw 3)).1
    have hXa (n : ℕ) := (newton_energy_label c 2 (ha n).1 (hW n 3)).1
    have hPhase : Tendsto (fun n => coordinates 2 (toEnergy c (a n))) atTop
        (𝓝 (coordinates 2 (toEnergy c u))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (g := fun n => Real.sqrt c.hbar * N (a n - u))
        (fun _ => norm_nonneg _) ?_ ?_
      · intro n
        have hDiff := amplitude_sub (ha n).1 hu
        have hLower := newton_lower_label (by decide : 3 ≤ 4) hDiff (hDiffW n)
        have hE := newton_energy_label c 2 hDiff hLower.1
        have hSub : toEnergy c (a n - u) = toEnergy c (a n) - toEnergy c u := by
          funext k
          exact smul_sub _ _ _
        rw [← coordinates_sub (hXa n) hXu, ← hSub]
        exact (coordinates_norm_le_xNorm hE.1).trans
          (hE.2.trans (mul_le_mul_of_nonneg_left hLower.2 (Real.sqrt_nonneg _)))
      · simpa only [mul_zero] using hNear.const_mul (Real.sqrt c.hbar)
    have hInitial : Tendsto (fun n => coordinates 2 (energyData c (z n))) atTop
        (𝓝 (coordinates 2 (toEnergy c u))) := by
      simpa only [energyData, hza] using hPhase
    simpa only [I, energyData, hza] using response_duhamel_limit G T hz hXu hInitial

end QG.Scalar.Fields
