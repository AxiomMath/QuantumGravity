import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftSpeed
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcIntegral

/-! A signed integral estimate for the error after freezing the middle speed. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private middle_speed_polar_sub middle_norm_of_ae
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The labelled arc differs from the frozen-speed line by the integral
of the mixed polar bound over the signed date. -/
theorem broad_soft_remainder {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) (I : Finset ℕ) {D e : ℝ}, 0 ≤ D → 0 ≤ e →
      ∀ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t))
        (_hfW : ∀ t k, Amplitude (weightAmp (labelWeight k) (f t)))
        {x : Amp} (hx : Amplitude x) (_hxW : ∀ k, Amplitude (weightAmp (labelWeight k) x)),
        (∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (f t + x)) ≤ D ∧
          normAmp (weightAmp (labelWeight 2) (f t - x)) ≤ e ∧
          HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (l • f u)))
            (ampLp (weightAmp (labelWeight m) (middleSpeed C w I hl (hf t)))) t) →
        ∀ t ∈ Icc (-1 : ℝ) 1,
          normAmp (weightAmp (labelWeight m) (f t - f 0 - (t/l) • middleSpeed C w I hl hx)) ≤
            (1 + (W.stage (l^5) : ℝ))^(1/8 : ℝ) * D * e := by
  filter_upwards [broad_soft_speed_polar C hw m] with l hPolar
  intro hl I D e hD he f hf hfW x hx hxW h
  let A := (1 + (W.stage (l^5) : ℝ))^(1/8 : ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine broad_arc_integral m hl₀ (show 0 ≤ A*D*e by positivity) f
    ((middle_support C w I hl hx).2.1 m) (fun t => hfW t m) ?_
  intro t ht
  obtain ⟨hSum, hDiff, hDeriv⟩ := h t ht
  refine ⟨middleSpeed C w I hl (hf t), (middle_support C w I hl (hf t)).2.1 m, hDeriv, ?_⟩
  have hp := amplitude_add (hf t) hx
  have hq := amplitude_sub (hf t) hx
  have hpW : Amplitude (weightAmp (labelWeight m) (f t + x)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hfW t m) (hxW m)
  have hqW : Amplitude (weightAmp (labelWeight 2) (f t - x)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hfW t 2) (hxW 2)
  rw [← middle_norm_of_ae m (middle_speed_polar_sub C w I hl (hf t) hx hp hq rfl rfl)]
  calc
    _ ≤ l*A*normAmp (weightAmp (labelWeight m) (f t + x)) *
        normAmp (weightAmp (labelWeight 2) (f t - x)) := hPolar I hl hp hq hpW hqW
    _ ≤ l*A*D*e := mul_le_mul (mul_le_mul_of_nonneg_left hSum (mul_nonneg hl₀.le hA))
      hDiff (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
