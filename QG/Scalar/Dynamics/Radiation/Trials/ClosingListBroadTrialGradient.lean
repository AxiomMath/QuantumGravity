import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLow
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLine
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The trial energy gradient at low clock and at a live bank. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (x_add)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open private amplitude_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- At low clock the trial energy has the free gradient on every weighted test. -/
theorem broad_trial_gradient_low {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hx : ∀ n, SmoothEnergy (toEnergy c (x n))) (h : BroadLowClock c S.design.windows L x) :
    ∀ᶠ n in atTop, BroadTrialGradient c (broadTrialEnergy S trial (L n))
      (toEnergy c (x n)) (toEnergy c (x n)) := by
  filter_upwards [broad_trial_low_line S trial hL hx h] with n hn
  refine ⟨hx n, ?_⟩
  intro v hv hw
  have hvE : SmoothEnergy (toEnergy c v) := fun m => (newton_energy_label c m hv (hw (m + 1))).1
  exact (broad_trial_free_line (amplitude_norm_of_X (hx n 2)).1
    (amplitude_norm_of_X (hvE 2)).1).congr_of_eventuallyEq (hn _ hvE)

set_option maxHeartbeats 1200000 in
/-- Insert the gradient of the interaction on ordinary labels. Testing
the converted direction keeps the value at zero frequency immaterial. -/
theorem broad_trial_gradient_live {l d : ℝ} {y g : Amp} {B : Finset ℕ}
    (hl : 0 ≤ l) (hy : SmoothEnergy y) (hg : SmoothEnergy g) (hd : 0 < d)
    (hB : HighLive (c.mass*S.blocks.a) d B)
    (hBand : l*xNorm 0 y^2 ∈ Icc (31/32*d) (33/32*d))
    (h : ∀ u : Amp, Amplitude u → (∀ j, Amplitude (weightAmp (labelWeight j) u)) →
      HasDerivAt (fun r : ℝ => ∑ i ∈ B,
        newtonSignedValue S.design trial.stages (toAmp c y + r • u) l i)
        (2 * (pairAmp g (toEnergy c u)).re) 0) :
    BroadTrialGradient c (broadTrialEnergy S trial l) y (y + g) := by
  refine ⟨fun m => x_add (hy m) (hg m), ?_⟩
  intro v hv hw
  have hvE := (amplitude_norm_of_X (newton_energy_label c 2 hv (hw 3)).1).1
  have hyA := (amplitude_norm_of_X (hy 2)).1
  have hgA := (amplitude_norm_of_X (hg 2)).1
  have he := (toAmp_toEnergy c v).symm
  have ha := amplitude_ae hv he
  have hw' (m : ℕ) : Amplitude (weightAmp (labelWeight m) (toAmp c (toEnergy c v))) :=
    amplitude_ae (hw m) (he.mono fun k hk => by simp only [weightAmp,hk])
  have hPair : pairAmp g (toEnergy c (toAmp c (toEnergy c v))) = pairAmp g (toEnergy c v) := by
    apply integral_congr_ae
    filter_upwards [toEnergy_toAmp c (toEnergy c v)] with k hk
    rw [hk]
  have hLine (r : ℝ) : toAmp c (y + r • toEnergy c v) =
      toAmp c y + r • toAmp c (toEnergy c v) := by
    funext k
    let w := (Real.sqrt (c.hbar * ‖k‖))⁻¹
    change w • (y k + r • toEnergy c v k) = w • y k + r • (w • toEnergy c v k)
    rw [smul_add,smul_comm w r]
  have hDer := (broad_trial_free_line hyA hvE).fun_add (h _ ha hw')
  rw [hPair,← mul_add,← Complex.add_re,← pair_add_left hyA hgA hvE] at hDer
  apply hDer.congr_of_eventuallyEq
  filter_upwards [broad_trial_line S trial hl hyA hvE hd hB hBand] with r hr
  simpa only [hLine] using hr

end QG.Scalar.Dynamics.Radiation
