import QG.Scalar.Dynamics.Einstein.Fluctuations.Oscillator
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingFlux
import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Spacetime.Restart

/-! The free Hamiltonian RMS at the exact canonical marked centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition

set_option autoImplicit false

/-- Every canonical mark in a good family lies within the amplitude
radius of the solved evolution. -/
theorem marked_follow_bound {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {U : Set History} (hU : Canonical.GoodFamily e U) :
    ∀ d ∈ U, ∀ h, Mark d h → Amplitude (Canonical.follow e h) ∧
      normAmp (Canonical.follow e h) ≤ e.radius := by
  intro d hd h hm
  rcases hm with rfl | ⟨i, hi, s, hs, rfl⟩
  · change Amplitude 0 ∧ normAmp 0 ≤ e.radius
    exact ⟨zero_amplitude, normAmp_zero.trans_le e.positive.1.le⟩
  · rw [Geometry.followPrefixAt e hi s]
    obtain ⟨hy, δ, hδ, hSize, hWait⟩ := regular_restart e (regular_of_goodFamily e hU hd) hi
    have hTime : |s * waitTime d i| ≤ e.time / δ := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hWait
    have hBall := ((e.evolution _ δ hy hSize hδ).1.2 _ (abs_le.mp hTime)).1
    obtain ⟨hAmp, hNorm⟩ := Geometry.Dirichlet.amplitude_norm_of_X hBall.1
    exact ⟨hAmp, hNorm.trans hBall.2.le⟩

/-- The fitted ordinary displacement gives the free-energy RMS at the
canonical centre along any sequence of marked histories. -/
theorem marked_oscillator_rms {c : Constants} {x : Realized c} (u : ℕ → x.H.E)
    (hu : ∀ n, ‖u n‖ = 1) (e : Canonical.Background x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Set History} (hU : Canonical.GoodFamily e U)
    (L : ℕ → ℝ) (d h : ℕ → History) (hL : Tendsto L atTop atTop)
    (hPos : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (y : ℕ → Amp) (hy : ∀ n, X 2 (y n)) (hg : ∀ n, Amplitude (toAmp c (y n)))
    (hBudget : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (y n) ≤ D * L n ^ (1/4 : ℝ))
    (hCentre : Tendsto (fun n => normAmp (y n - Canonical.follow e (h n))) atTop (𝓝 0)) :
    JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => (S.displacement (L n • toAmp c (y n))).symm ((x.F.scaling (L n)).symm (u n))) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      rms x.F.energy (u n) (L n * normAmp (Canonical.follow e (h n)) ^ 2) (L n * ε) := by
  intro hJoint ε hε
  let v (n : ℕ) := (S.displacement (L n • toAmp c (y n))).symm ((x.F.scaling (L n)).symm (u n))
  let z (n : ℕ) := Canonical.follow e (h n)
  have hz (n : ℕ) : Amplitude (z n) ∧ normAmp (z n) ≤ e.radius :=
    marked_follow_bound e hU (d n) (hd n) (h n) (hm n)
  have hMean := (moving_flux_difference
    (fun n => (Geometry.Dirichlet.amplitude_norm_of_X (hy n)).1) (fun n => (hz n).1) hCentre
    ⟨e.radius, Eventually.of_forall fun n => (hz n).2⟩).1
  have hError : Tendsto (fun n => |normAmp (y n)^2 - normAmp (z n)^2|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using hMean.norm
  have hOrd := ordinary_displaced_oscillator_rms S hF hL hPos (v := v) hJoint y hy hg hBudget
  have hRecover (n : ℕ) : x.F.scaling (L n) (S.displacement (L n • toAmp c (y n)) (v n)) = u n := by
    simp only [v, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [hOrd (ε/2) (half_pos hε), hError.eventually_lt_const (half_pos hε)]
    with n hn hSmall
  rw [hRecover n] at hn
  obtain ⟨r, hr, hrN⟩ := hn
  have hShift : ‖(L n * normAmp (y n)^2) • u n - (L n * normAmp (z n)^2) • u n‖ <
      L n * (ε/2) := by
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hPos n), hu n, mul_one]
    exact mul_lt_mul_of_pos_left hSmall (hPos n)
  refine ⟨r, hr, ?_⟩
  change ‖r - (L n * normAmp (z n)^2) • u n‖ < L n * ε
  calc
    _ = ‖(r - (L n * normAmp (y n)^2) • u n) +
        ((L n * normAmp (y n)^2) • u n - (L n * normAmp (z n)^2) • u n)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < L n * (ε/2) + L n * (ε/2) := add_lt_add hrN hShift
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
