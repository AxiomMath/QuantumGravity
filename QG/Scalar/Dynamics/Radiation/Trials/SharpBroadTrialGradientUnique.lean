import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialLine
import QG.Scalar.Fields.Returns.Laws.EnergyLabelSeparation
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Uniqueness and the free case of the restricted trial gradient. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X pair_sub_left)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The restricted energy-label derivatives determine the gradient almost everywhere. -/
theorem BroadTrialGradient.unique {c : Constants} {H : Amp → ℝ} {y g h : Amp}
    (hg : BroadTrialGradient c H y g) (hh : BroadTrialGradient c H y h) : g =ᵐ[volume] h := by
  have hgA := (amplitude_norm_of_X (hg.1 2)).1
  have hhA := (amplitude_norm_of_X (hh.1 2)).1
  have hz := energyLabels_separate_X0 c (amplitude_sub hgA hhA) (fun z => by
    have hv := amplitude_valid c.quantum z
    have hw (m : ℕ) := weighted_amplitude_valid m c.quantum z
    have hvE := (amplitude_norm_of_X (newton_energy_label c 2 hv (hw 3)).1).1
    have he := (hg.2 _ hv hw).unique (hh.2 _ hv hw)
    change (pairAmp (g - h) (toEnergy c (amplitude c.hbar z))).re = 0
    rw [pair_sub_left hgA hhA hvE, Complex.sub_re]
    linarith only [he])
  exact hz.mono fun k hk => sub_eq_zero.mp hk

/-- Agreement with the free norm square near the base point on each test line
gives the free gradient on that point. -/
theorem broad_trial_gradient_free {c : Constants} {H : Amp → ℝ} {y : Amp} (hy : SmoothEnergy y)
    (h : ∀ v : Amp, Amplitude v → (∀ m, Amplitude (weightAmp (labelWeight m) v)) →
      (fun r : ℝ => H (y + r • toEnergy c v)) =ᶠ[𝓝 0]
      (fun r => normAmp (y + r • toEnergy c v)^2)) : BroadTrialGradient c H y y := by
  refine ⟨hy, fun v hv hw => ?_⟩
  have hyA := (amplitude_norm_of_X (hy 2)).1
  have hvE := (amplitude_norm_of_X (newton_energy_label c 2 hv (hw 3)).1).1
  exact (broad_trial_free_line hyA hvE).congr_of_eventuallyEq (h v hv hw)

end QG.Scalar.Dynamics.Radiation
