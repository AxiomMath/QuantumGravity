import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadDriftWeight
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadCoefficientUpgrade

/-! Upgrade the coefficient error after adding the bounded drift. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein Fields
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_add x_smul xNorm_add_le xNorm_smul)
open QG.Scalar.Laboratory (newton_energy_label)
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- A uniformly weighted drift can be added to the moving label before
upgrading its coefficient error. -/
theorem broad_coefficient_drift {c : Constants} {y d : ℕ → Amp} {p : Amp} {α : ℕ → ℝ}
    (hp : Amplitude p) (hpE : SmoothEnergy (toEnergy c p)) (hα : ∀ᶠ n in atTop, |α n| ≤ 1)
    (hd : MiddleInput (fun _ => 1) d)
    (hy : ∀ᶠ n in atTop, Amplitude (y n) ∧ SmoothEnergy (toEnergy c (y n)))
    (hB : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ C)
    (hW : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (y n)) ≤ C)
    (h : Tendsto (fun n => coordinates 0 (toEnergy c (y n)) -
      α n • (coordinates 0 (toEnergy c p) - coordinates 0 (toEnergy c (d n)))) atTop (𝓝 0)) :
    BroadCoefficientError c (fun n => toEnergy c (y n - α n • (p - d n))) := by
  let z (n : ℕ) := y n + α n • d n
  have hEnergy (n m : ℕ) := newton_energy_label c m (hd.valid n) (hd.weighted n (m + 1))
  have hInverse (n : ℕ) := broad_inverse_weight c (hd.valid n) (hd.weighted n 0)
  have hEnergyEq (n : ℕ) : toEnergy c (z n) = toEnergy c (y n) + α n • toEnergy c (d n) := by
    funext k
    simp only [z, toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) (α n) (d n k)]
  have hz : ∀ᶠ n in atTop, Amplitude (z n) ∧ SmoothEnergy (toEnergy c (z n)) := by
    filter_upwards [hy] with n hn
    refine ⟨amplitude_add hn.1 (line_valid (hd.valid n) (α n)), ?_⟩
    rw [hEnergyEq n]
    exact fun m => x_add (hn.2 m) (x_smul (α n) (hEnergy n m).1)
  have hzB : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Amplitude (toAmp c (z n)) ∧ normAmp (toAmp c (z n)) ≤ C := by
    obtain ⟨C, hC, hCy⟩ := hB
    obtain ⟨D, hD, hDd⟩ := hd.size 0
    have hRoot : 0 ≤ (Real.sqrt c.hbar)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine ⟨C + (Real.sqrt c.hbar)⁻¹ * D, add_nonneg hC (mul_nonneg hRoot hD), ?_⟩
    filter_upwards [hα, hCy, hDd] with n hαn hyn hdn
    have hEq : toAmp c (z n) = toAmp c (y n) + α n • toAmp c (d n) := by
      funext k
      simp only [z, toAmp, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add]
      rw [smul_comm (Real.sqrt (c.hbar * ‖k‖))⁻¹ (α n) (d n k)]
    have hScaled := line_valid (hInverse n).1 (α n)
    rw [hEq]
    refine ⟨amplitude_add hyn.1 hScaled, (normAmp_add_bound hyn.1 hScaled).trans ?_⟩
    rw [normAmp_real_smul (α n) (hInverse n).1]
    exact add_le_add hyn.2 ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hαn).trans
      ((hInverse n).2.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hdn) hRoot)))
  have hzW (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (z n)) ≤ C := by
    obtain ⟨C, hC, hCy⟩ := hW m
    obtain ⟨D, hD, hDd⟩ := hd.size (m + 1)
    have hRoot : 0 ≤ Real.sqrt c.hbar := Real.sqrt_nonneg _
    refine ⟨C + Real.sqrt c.hbar * D, add_nonneg hC (mul_nonneg hRoot hD), ?_⟩
    filter_upwards [hy, hα, hCy, hDd] with n hSmooth hαn hyn hdn
    rw [hEnergyEq n]
    refine (xNorm_add_le (hSmooth.2 m) (x_smul (α n) (hEnergy n m).1)).trans ?_
    rw [xNorm_smul (α n) (hEnergy n m).1]
    exact add_le_add hyn ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hαn).trans
      ((hEnergy n m).2.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hdn) hRoot)))
  have hzCoord : Tendsto (fun n => coordinates 0 (toEnergy c (z n)) - α n • coordinates 0 (toEnergy c p))
      atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [hy] with n hn
    rw [hEnergyEq n, coordinates_add (hn.2 0) (x_smul (α n) (hEnergy n 0).1),
      coordinates_smul (α n) (hEnergy n 0).1, smul_sub]
    abel
  have hError : (fun n => toEnergy c (z n - α n • p)) =
      fun n => toEnergy c (y n - α n • (p - d n)) := by
    funext n
    congr 1
    dsimp only [z]
    rw [smul_sub]
    abel
  rw [← hError]
  exact broad_coefficient_upgrade hp hpE hα hz hzB hzW hzCoord

end QG.Scalar.Dynamics.Radiation
