import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadEnergyUpgrade
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadInfraredUpgrade
import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Upgrade coordinate convergence of a coefficient error to the weighted
energy norms and the ordinary amplitude norm at the same time. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_smul x_smul xNorm_smul xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem broad_coefficient_upgrade {c : Constants} {y : ℕ → Amp} {p : Amp} {α : ℕ → ℝ}
    (hp : Amplitude p) (hpE : SmoothEnergy (toEnergy c p)) (hα : ∀ᶠ n in atTop, |α n| ≤ 1)
    (hy : ∀ᶠ n in atTop, Amplitude (y n) ∧ SmoothEnergy (toEnergy c (y n)))
    (hB : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ C)
    (hW : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (y n)) ≤ C)
    (h : Tendsto (fun n => coordinates 0 (toEnergy c (y n)) - α n • coordinates 0 (toEnergy c p))
      atTop (𝓝 0)) :
    BroadCoefficientError c (fun n => toEnergy c (y n - α n • p)) := by
  let w (n : ℕ) := y n - α n • p
  let u (n : ℕ) := toEnergy c (w n)
  have hEq (n : ℕ) : u n = toEnergy c (y n) - α n • toEnergy c p := by
    funext k
    simp only [u, w, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) (α n) (p k)]
  have hSmooth : ∀ᶠ n in atTop, SmoothEnergy (u n) := by
    filter_upwards [hy] with n hn
    rw [hEq n]
    exact fun m => x_sub (hn.2 m) (x_smul (α n) (hpE m))
  have hBound (m : ℕ) : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (u n) ≤ C := by
    obtain ⟨C, hC, hb⟩ := hW m
    refine ⟨C + xNorm m (toEnergy c p), add_nonneg hC (xNorm_nonneg _ _), ?_⟩
    filter_upwards [hy, hα, hb] with n hn hαn hbn
    rw [hEq n]
    refine (xNorm_sub_le_add (hn.2 m) (x_smul (α n) (hpE m))).trans ?_
    rw [xNorm_smul (α n) (hpE m)]
    exact add_le_add hbn (mul_le_of_le_one_left (xNorm_nonneg _ _) hαn)
  have hCoord : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [hy] with n hn
    rw [hEq n, coordinates_sub (hn.2 0) (x_smul (α n) (hpE 0)), coordinates_smul (α n) (hpE 0)]
  have hWeighted := broad_energy_upgrade hSmooth hBound hCoord
  have hEnergy : ∀ᶠ n in atTop, Amplitude (u n) := by
    filter_upwards [hSmooth] with n hn
    have hZero : xWeight 0 (u n) = u n := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hZero] using hn 0
  have hEnergyLimit : Tendsto (fun n => normAmp (u n)) atTop (𝓝 0) := by
    simpa only [xNorm_zero_eq_normAmp] using hWeighted 0
  have hOrdinary := broad_infrared_upgrade hp hα (hy.mono fun _ hn => hn.1) hB hEnergy hEnergyLimit
  have hAmp : ∀ᶠ n in atTop, Amplitude (toAmp c (u n)) := by
    filter_upwards [hy] with n hn
    exact amplitude_of_ae_eq (amplitude_sub hn.1 (amplitude_smul (α n : ℂ) hp))
      (toAmp_toEnergy c (w n)).symm
  have hAmpLimit : Tendsto (fun n => normAmp (toAmp c (u n))) atTop (𝓝 0) :=
    hOrdinary.congr fun n => (normAmp_ae_eq (toAmp_toEnergy c (w n))).symm
  intro m
  exact ⟨hAmp.and (hSmooth.mono fun _ hn => hn m),
    by simpa only [add_zero] using hAmpLimit.add (hWeighted m)⟩

end QG.Scalar.Dynamics.Radiation
