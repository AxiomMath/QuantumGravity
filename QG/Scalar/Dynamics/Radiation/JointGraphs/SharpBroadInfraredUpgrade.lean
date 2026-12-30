import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Geometry.Flow.ReadingFirst

/-! Ordinary amplitude convergence from a vanishing weighted error and a
uniform inverse-weighted norm bound on the incident amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry (annular_toAmp)
open QG.Scalar.Geometry.Dirichlet (pair_sub_left)
open private amp_toEnergy_ae pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem broad_infrared_upgrade {c : Constants} {y : ℕ → Amp} {p : Amp} {α : ℕ → ℝ}
    (hp : Amplitude p) (hα : ∀ᶠ n in atTop, |α n| ≤ 1)
    (hy : ∀ᶠ n in atTop, Amplitude (y n))
    (hB : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ C)
    (hE : ∀ᶠ n in atTop, Amplitude (toEnergy c (y n - α n • p)))
    (h : Tendsto (fun n => normAmp (toEnergy c (y n - α n • p))) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (y n - α n • p)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq, hClose⟩ := annular_approx_amp hp (half_pos hε)
  obtain ⟨C, _, hC⟩ := hB
  have hqAmp : Amplitude (toAmp c q) := annular_toAmp hq
  let M := C + normAmp (toAmp c q)
  have hSmall : ∀ᶠ n in atTop,
      M * normAmp (toEnergy c (y n - α n • p)) < ε^2 / 2 := by
    have hLimit := h.const_mul M
    rw [mul_zero] at hLimit
    exact hLimit.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hα, hy, hC, hE, hSmall] with n hαn hyn hCn hEn hSmalln
  let w := y n - α n • p
  let u := y n - α n • q
  let r := α n • (p - q)
  have hSmul (f : Amp) (hf : Amplitude f) : Amplitude (α n • f) :=
    amplitude_smul (α n : ℂ) hf
  have hScale (f : Amp) (hf : Amplitude f) : normAmp (α n • f) ≤ normAmp f := by
    change normAmp ((α n : ℂ) • f) ≤ _
    rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hαn
  have hw : Amplitude w := amplitude_sub hyn (hSmul p hp)
  have hu : Amplitude u := amplitude_sub hyn (hSmul q hq.1)
  have hr : Amplitude r := hSmul (p-q) (amplitude_sub hp hq.1)
  have hConvert : toAmp c u = toAmp c (y n) - α n • toAmp c q := by
    funext k
    simp only [u, toAmp, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm ((Real.sqrt (c.hbar * ‖k‖))⁻¹) (α n) (q k)]
  have huAmp : Amplitude (toAmp c u) := by
    rw [hConvert]
    exact amplitude_sub hCn.1 (hSmul _ hqAmp)
  have hBound : normAmp (toAmp c u) ≤ M := by
    rw [hConvert, ← ampLp_norm (amplitude_sub hCn.1 (hSmul _ hqAmp)),
      ampLp_sub hCn.1 (hSmul _ hqAmp)]
    refine (norm_sub_le _ _).trans ?_
    rw [ampLp_norm hCn.1, ampLp_norm (hSmul _ hqAmp)]
    exact add_le_add hCn.2 (hScale _ hqAmp)
  have hrBound : normAmp r ≤ ε / 2 :=
    (hScale (p-q) (amplitude_sub hp hq.1)).trans hClose.le
  have hSplit : w = u - r := by
    dsimp only [w, u, r]
    rw [smul_sub]
    abel
  have hPair : pairAmp w w = pairAmp (toAmp c u) (toEnergy c w) - pairAmp r w := calc
    _ = pairAmp (u-r) w := congrArg (fun f => pairAmp f w) hSplit
    _ = _ := by
      rw [pair_sub_left hu hr hw, pair_toAmp_left,
        realFrame_pair_congr EventuallyEq.rfl (amp_toEnergy_ae c w)]
  have hNorm : normAmp w ^ 2 ≤ M * normAmp (toEnergy c w) + (ε / 2) * normAmp w := calc
    _ = (pairAmp w w).re := by
      rw [pair_norm_sq hw, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ ≤ ‖pairAmp (toAmp c u) (toEnergy c w)‖ + ‖pairAmp r w‖ := by
      rw [hPair]
      exact (Complex.re_le_norm _).trans (norm_sub_le _ _)
    _ ≤ _ := add_le_add
      ((pair_bound huAmp hEn).trans (mul_le_mul_of_nonneg_right hBound (Real.sqrt_nonneg _)))
      ((pair_bound hr hw).trans (mul_le_mul_of_nonneg_right hrBound (Real.sqrt_nonneg _)))
  have hW : 0 ≤ normAmp w := Real.sqrt_nonneg _
  change dist (normAmp w) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hW]
  by_contra! hLarge
  change M * normAmp (toEnergy c w) < ε^2 / 2 at hSmalln
  have hFloor := mul_nonneg (sub_nonneg.mpr hLarge) (add_nonneg hW (half_pos hε).le)
  nlinarith only [hNorm, hSmalln, hFloor]

end QG.Scalar.Dynamics.Radiation
