import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Weighted labels and the laboratory frame for a broad response cut. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Dynamics.Radiation (BroadEntry broadFrameLabel pulseLabFrame)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- A representative of the incident amplitude has the same weighted
prices and leads to the same laboratory frame at the fitted shear centre. -/
theorem response_broad_label {c : Constants} {X : Realized c} {L b : ℕ → ℝ}
    (A : Shear c) (S : Sectors X.H) (hs : SmallSignal L b) {x y z : ℕ → Amp}
    (hx : BroadEntry c L b x) (hxy : ∀ᶠ n in atTop, toAmp c (y n) =ᵐ[volume] x n)
    (hz : BroadEntry c L b z)
    (he : ∀ᶠ n in atTop, scaleKickCentre A (L n) (x n) =ᵐ[volume] z n) :
    ScaleLabel L (fun n => toAmp c (y n)) ∧ ∀ᶠ n in atTop,
      pulseLabFrame X S (L n) (L n • scaleKickCentre A (L n) (toAmp c (y n))) =
        pulseLabFrame X S (L n) (broadFrameLabel c L z n) := by
  have hWeight {n : ℕ} (h : toAmp c (y n) =ᵐ[volume] x n) (j : ℕ) :
      weightAmp (labelWeight j) (toAmp c (y n)) =ᵐ[volume] weightAmp (labelWeight j) (x n) :=
    h.mono fun _ hk => by simp only [weightAmp, hk]
  have hValid : ∀ᶠ n in atTop, Amplitude (toAmp c (y n)) ∧
      ∀ j, Amplitude (weightAmp (labelWeight j) (toAmp c (y n))) :=
    hxy.mono fun n hn => ⟨(amplitude_congr hn).mpr (hx.input.valid n),
      fun j => (amplitude_congr (hWeight hn j)).mpr (hx.input.weighted n j)⟩
  refine ⟨⟨hValid, ?_⟩, ?_⟩
  · intro j ε hε
    obtain ⟨D, _, hPrice⟩ := hx.input.size j
    have hb : Tendsto (fun n => D * |b n|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using (hs.2.mono_right nhdsWithin_le_nhds).abs.const_mul D
    filter_upwards [hxy, hPrice, hb.eventually_le_const zero_lt_one, hs.1.eventually_ge_atTop 1]
      with n hn hPrice hb₁ hL
    rw [normAmp_congr (hWeight hn j)]
    exact (hPrice.trans hb₁).trans (Real.one_le_rpow hL hε.le)
  · filter_upwards [hs.1.eventually_gt_atTop 0, hValid, hxy, he] with n hL hy hEq hExit
    have hCentre := (scale_kick_congr A hL hy.1 (hx.input.valid n) hEq).1.trans hExit
    have hCanonical := toAmp_toEnergy c (z n)
    have hLeft := (amplitude_congr hCentre).mpr (hz.input.valid n)
    have hRight := (amplitude_congr hCanonical).mpr (hz.input.valid n)
    have hFrame := S.displacement_congr (line_valid hLeft (L n)) (line_valid hRight (L n))
      ((hCentre.trans hCanonical.symm).const_smul (L n))
    simp only [pulseLabFrame, broadFrameLabel, hFrame]

end QG.Scalar.Fields
