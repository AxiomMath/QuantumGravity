import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.Oscillator
import QG.Scalar.Dynamics.Einstein.Transport.VanishingReadings
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalSpatial
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

/-! First energy graph at a vanishing fitted particle centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition Radiation QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {L : ℕ → ℝ} {p : ℕ → Amp} {u : ℕ → x.H.E}

/-- At a vanishing fitted centre, the displaced column has a first energy
graph of size `o(L)` before the final particle map. -/
private theorem vanishing_particle_inverse_graph (hF : x.F = S.fock c.hbar) (hf : Assigned x f)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hp : FittedCentre c L p)
    (hZero : Tendsto (fun n => normAmp (p n)) atTop (𝓝 0)) (hu : ∀ n, ‖u n‖ = 1)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => (fittedFrame f S (L n) 1 (p n)).symm (u n))) :
    VanishingGraph x.F.energy L (fun n => f.particle.symm (u n)) := by
  let v (n : ℕ) := (fittedFrame f S (L n) 1 (p n)).symm (u n)
  let w (n : ℕ) := f.particle.symm (u n)
  have hw (n : ℕ) : ‖w n‖ = 1 := by
    simpa only [w, LinearIsometryEquiv.norm_map] using hu n
  have hBudget : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (p n) ≤ D * L n ^ (1/4 : ℝ) := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hp.size 2 (1/4) (by norm_num)] with n hn
    rw [one_mul]
    rw [zero_add] at hn
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hn)
  have hRms := ordinary_displaced_oscillator_rms S hF hL hl (v := v) hv
    p (fun n => hp.smooth n 2) hp.valid hBudget
  have hRecover (n : ℕ) :
      x.F.scaling (L n) (S.displacement (L n • toAmp c (p n)) (v n)) = w n := by
    have hFrame : fittedFrame f S (L n) 1 (p n) (v n) = u n :=
      (fittedFrame f S (L n) 1 (p n)).apply_symm_apply (u n)
    unfold fittedFrame at hFrame
    rw [particle_frame_eq f hf, fittedDisplacement_eq_soft S one_ne_zero] at hFrame
    simp only [LinearIsometryEquiv.trans_apply] at hFrame
    rw [hF]
    change S.scaling (L n) (S.displacement (L n • toAmp c (p n)) (v n)) = w n
    rw [show w n = f.particle.symm (u n) from rfl, ← hFrame,
      LinearIsometryEquiv.symm_apply_apply]
  have hSquared : Tendsto (fun n => normAmp (p n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hZero.pow 2
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  filter_upwards [hRms (ε / 3) hThird, hSquared.eventually_lt_const hThird,
    hL.eventually_ge_atTop (1 / (ε / 3))] with n hn hSmall hScale
  rw [hRecover n] at hn
  obtain ⟨r, hr, hrN⟩ := hn
  let a := L n * normAmp (p n) ^ 2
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

/-- A vanishing fitted centre forces the first energy graph to be `o(L)`
on the normalized particle column. -/
theorem vanishing_particle_graph (hF : x.F = S.fock c.hbar) (hf : Assigned x f)
    (hP : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle Set.univ 1 1)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hp : FittedCentre c L p)
    (hZero : Tendsto (fun n => normAmp (p n)) atTop (𝓝 0)) (hu : ∀ n, ‖u n‖ = 1)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => (fittedFrame f S (L n) 1 (p n)).symm (u n))) :
    VanishingGraph x.F.energy L u := by
  have h := (vanishing_particle_inverse_graph hF hf hL hl hp hZero hu hv).map hL hP
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

end QG.Scalar.Dynamics.Einstein
