import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

/-! The screened wave for the position-localized trial. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Boson.TensorTests (screenCoordinate screenCoordinate_screen)
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

/-- Apply the two annular tapers, the position window and the transverse
trace-free and scalar projection to the energy variable. -/
def trialLocalizedWave (g θ θ' : Space3 → ℝ) (b : Space3) (x : Amp) : Amp :=
  fun p a => ∑ d, (θ' p : ℂ) * screenCoordinate d p a *
    ∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * x k d)

theorem trialLocalizedWave_screen (g θ θ' : Space3 → ℝ) (b : Space3) (x : Amp)
    (p : Space3) : Screen p (trialLocalizedWave g θ θ' b x p) := by
  let v (d : Component) (a : Component) :=
    ((θ' p : ℂ) * (∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * x k d))) *
      screenCoordinate d p a
  have h (d : Component) : Screen p (v d) := by
    exact Boson.screen_smul _ (screenCoordinate_screen d p)
  have hs := Finset.sum_induction (s := Finset.univ) v (Screen p) (fun _ _ => Boson.screen_add)
    (Boson.screen_zero _) (fun d _ => h d)
  have he : trialLocalizedWave g θ θ' b x p = ∑ d, v d := by
    funext a
    simp only [trialLocalizedWave, Finset.sum_apply, v]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [he]
  exact hs

/-- The physical Fourier transform of the windowed inverse Fourier
wave gives exactly the screened momentum convolution. -/
theorem trialLocalizedWave_position {g θ θ' : Space3 → ℝ} {x : Amp}
    (hg : Measurable g) (hgi : Integrable g)
    (hxm : ∀ d, Measurable (fun k => (θ k : ℂ) * x k d))
    (hxi : ∀ d, Integrable (fun k => (θ k : ℂ) * x k d))
    (b p : Space3) (a : Component) :
    trialLocalizedWave g θ θ' b x p a =
      ∑ d, (θ' p : ℂ) * screenCoordinate d p a * ((trialFourierScale : ℂ)^2 *
        ∫ y : Space3, (g (y-b) : ℂ) * cis (-⟪y,p⟫_ℝ) *
          ∫ k : Space3, cis ⟪y,k⟫_ℝ * ((θ k : ℂ) * x k d)) := by
  unfold trialLocalizedWave
  exact Finset.sum_congr rfl fun d _ => congrArg
    ((θ' p : ℂ) * screenCoordinate d p a * ·)
    (trialWindowKernel_integral hg (hxm d) hgi (hxi d) b p).symm

/-- Translating the localized wave to the centre moves each occurrence
of the centre into a phase on its incoming leg. -/
theorem trialLocalizedWave_center (g θ θ' : Space3 → ℝ) (b p : Space3) (x : Amp)
    (a : Component) :
    cis ⟪b,p⟫_ℝ * trialLocalizedWave g θ θ' b x p a =
      ∑ d, ∫ k, trialLocalizedColumn g θ θ' a d p k * (cis ⟪b,k⟫_ℝ * x k d) := by
  rw [trialLocalizedWave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  have hp : cis ⟪b,p⟫_ℝ * cis ⟪b,k-p⟫_ℝ = cis ⟪b,k⟫_ℝ := by
    rw [← cis_add_delay, inner_sub_right, add_sub_cancel]
  dsimp only
  rw [trialWindowKernel_translate]
  unfold trialLocalizedColumn
  calc
    _ = (cis ⟪b,p⟫_ℝ * cis ⟪b,k-p⟫_ℝ) *
        ((θ' p : ℂ) * screenCoordinate d p a * (trialWindowKernel g 0 p k * (θ k : ℂ)) * x k d) := by ring
    _ = _ := by rw [hp]; ring

end QG.Scalar.Scattering
