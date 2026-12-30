import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherStrong

/-! Uniform first-order residuals from moving-date physical amplitude convergence. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Laboratory
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (x_zero xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add)
open private trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Physical amplitude convergence on every convergent moving-date
subsequence and a uniform order-two bound imply a uniform order-one residual. -/
theorem orbit_screen_upgrade {T : ℝ} {W : ℕ → ℝ → Amp} {D : ℝ → Amp}
    (hc : ContinuousOn (coordinates 2 ∘ D) (Icc (-T) T)) (hD : ∀ s ∈ Icc (-T) T, X 2 (D s))
    {K : ℝ} (hW : ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T, X 2 (W n s) ∧ xNorm 2 (W n s) ≤ K)
    (h : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {t : ℕ → ℝ} {s : ℝ},
      (∀ n, t n ∈ Icc (-T) T) → s ∈ Icc (-T) T → Tendsto t atTop (𝓝 s) →
      Tendsto (fun n => weakHilbert (newtonPoint (W (φ n) (t n)))) atTop
        (𝓝 (weakHilbert (newtonPoint (D s))))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T, xNorm 1 (D s - W n s) ≤ ε := by
  intro ε hε
  by_contra hFail
  have hOften : ∃ᶠ n in atTop, (∃ s ∈ Icc (-T) T, ε < xNorm 1 (D s - W n s)) ∧
      (∀ s ∈ Icc (-T) T, X 2 (W n s) ∧ xNorm 2 (W n s) ≤ K) := by
    refine ((not_eventually.mp hFail).and_eventually hW).mono fun n hn => ⟨?_, hn.2⟩
    simpa only [not_forall, not_imp, not_le, exists_prop] using hn.1
  obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop hOften
  choose t ht hFar using fun n => (hBad n).1
  obtain ⟨s, hs, ψ, hψ, hTime⟩ := isCompact_Icc.tendsto_subseq ht
  let r := t ∘ ψ
  let U (n : ℕ) := D (r n) - W (φ (ψ n)) (r n)
  have hr (n : ℕ) : r n ∈ Icc (-T) T := ht (ψ n)
  have hApprox (n : ℕ) := (hBad (ψ n)).2 (r n) (hr n)
  have hTarget := (hc.continuousWithinAt hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hTime, .of_forall hr⟩)
  have hTargetWeak : Tendsto (fun n => weakHilbert (newtonPoint (D (r n)))) atTop
      (𝓝 (weakHilbert (newtonPoint (D s)))) :=
    ((weakHilbert.comp trialScreen).continuous.tendsto _).comp hTarget
  have hApproxWeak := h (hφ.comp hψ) hr hs hTime
  have hNorm := (hTargetWeak.sub hApproxWeak).norm
  rw [sub_self, norm_zero] at hNorm
  have hAmplitude : Tendsto (fun n => normAmp (U n)) atTop (𝓝 0) := by
    refine hNorm.congr fun n => ?_
    rw [← map_sub]
    exact newton_point_distance (hD (r n) (hr n)) (hApprox n).1
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hBound : ∀ᶠ n in atTop, X 2 (U n) ∧
      xNorm 2 (U n) ≤ Real.sqrt (Fintype.card Component) * M + K := by
    refine .of_forall fun n => ⟨x_sub (hD (r n) (hr n)) (hApprox n).1, ?_⟩
    exact (xNorm_sub_le_add (hD (r n) (hr n)) (hApprox n).1).trans
      (add_le_add ((xNorm_le_coordinates (hD (r n) (hr n))).trans
        (mul_le_mul_of_nonneg_left (hM ⟨r n, hr n, rfl⟩) (Real.sqrt_nonneg _))) (hApprox n).2)
  have hStrong := orbit_higher_xNorm (by decide : 1 < 2) (x_zero 2) hBound
    (by simpa only [sub_zero] using hAmplitude)
  obtain ⟨n, hn⟩ := (hStrong.eventually_lt_const hε).exists
  exact (hFar (ψ n)).not_gt (by simpa only [sub_zero, U, r, Function.comp_apply] using hn)

end QG.Scalar.Dynamics.Einstein
