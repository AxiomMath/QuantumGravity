import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.Oscillator
import QG.Scalar.Dynamics.Einstein.Transport.VanishingReadings
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Vanishing first energy graphs in laboratory frames and through radial waits. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition Radiation QG.Spectral
open private graphBound_free_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ} {v : ℕ → x.H.E}

/-- First-order graph control in both radial directions preserves a vanishing
graph across any sequence of signed waits. -/
theorem orbit_radial_zero {f : Factors x} {t : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hRadial : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial Set.univ 1 1)
    (hInverse : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm Set.univ 1 1)
    (hv : VanishingGraph x.F.energy L v) :
    VanishingGraph x.F.energy L (fun n => pulseRadialWait f (L n * t n) (v n)) := by
  have hForward := hv.map hL hRadial
  have hFree : VanishingGraph x.F.energy L
      (fun n => x.F.free (L n * t n) (f.radial (v n))) := by
    intro ε hε
    exact (hForward ε hε).mono fun n hn => graphBound_free_rare (L n * t n) hn
  simpa only [pulseRadialWait_apply] using hFree.map hL hInverse

theorem orbit_lab_rms {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) {q : ℕ → Amp}
    (hq : FittedCentre c L q) (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      rms x.F.energy (pulseLabFrame x S (L n) (L n • toAmp c (q n)) (v n))
        (L n * normAmp (q n) ^ 2) (L n * ε) := by
  have hBudget : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (q n) ≤ D * L n ^ (1/4 : ℝ) := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hq.size 2 (1/4) (by norm_num)] with n hn
    rw [one_mul]
    rw [zero_add] at hn
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hn)
  exact ordinary_displaced_oscillator_rms S hF hL hl hv q (fun n => hq.smooth n 2) hq.valid hBudget

/-- The laboratory displacement of a normalized joint column has first
energy graph of size o(L) when its fitted centre vanishes. -/
theorem orbit_lab_zero {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) {q : ℕ → Amp}
    (hq : FittedCentre c L q) (hZero : Tendsto (fun n => normAmp (q n)) atTop (𝓝 0))
    (hNorm : ∀ n, ‖v n‖ = 1) (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    VanishingGraph x.F.energy L
      (fun n => pulseLabFrame x S (L n) (L n • toAmp c (q n)) (v n)) := by
  let w (n : ℕ) := pulseLabFrame x S (L n) (L n • toAmp c (q n)) (v n)
  have hw (n : ℕ) : ‖w n‖ = 1 :=
    ((pulseLabFrame x S (L n) (L n • toAmp c (q n))).norm_map (v n)).trans (hNorm n)
  have hRms := orbit_lab_rms hF hL hl hq hv
  have hSquared : Tendsto (fun n => normAmp (q n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hZero.pow 2
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  filter_upwards [hRms (ε / 3) hThird, hSquared.eventually_lt_const hThird,
    hL.eventually_ge_atTop (1 / (ε / 3))] with n hn hSmall hScale
  obtain ⟨r, hr, hrN⟩ := hn
  let a := L n * normAmp (q n) ^ 2
  have hMean : ‖a • w n‖ ≤ L n * (ε / 3) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hl n).le (sq_nonneg _)), hw n, mul_one]
    exact mul_le_mul_of_nonneg_left hSmall.le (hl n).le
  have hOne : 1 ≤ L n * (ε / 3) := (div_le_iff₀ hThird).mp hScale
  refine ⟨r + w n, (powerOne x.F.energy _ _).mpr hr, ?_⟩
  calc
    ‖r + w n‖ = ‖(r - a • w n) + a • w n + w n‖ := by rw [sub_add_cancel]
    _ ≤ ‖r - a • w n‖ + ‖a • w n‖ + ‖w n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L n * (ε / 3) + L n * (ε / 3) + L n * (ε / 3) :=
      add_le_add (add_le_add hrN.le hMean) ((hw n).le.trans hOne)
    _ = L n * ε := by ring

end QG.Scalar.Dynamics.Einstein
