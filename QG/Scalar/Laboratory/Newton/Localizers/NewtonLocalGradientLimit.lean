import QG.Scalar.Laboratory.Newton.Localizers.NewtonAdjointLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonDensityGradientLimit
import QG.Scalar.Laboratory.Newton.Localizers.NewtonIntensityGradient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

/-! The adjoint-localizer contribution to the limiting center gradient. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private CenterWaveLp from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- Strong convergence of the localizers and density gradients suffices for
weak-norm convergence of the intensity-weighted adjoint term. -/
theorem newton_local_gradient_limit (c : Constants) {K : ℝ} (hK : 1 ≤ K) :
    ∃ r > (0 : ℝ), ∀ (p : ℕ → CenterWaveLp) (p₀ : CenterWaveLp)
      (N : ℕ → ℕ) (β : ℕ → ℝ) (M A : ℕ → Space3 → E →L[ℝ] E) {u : ℕ → E} {x : E},
      ‖x‖ < r → Tendsto u atTop (𝓝 x) → Tendsto p atTop (𝓝 p₀) →
      Tendsto N atTop atTop → Tendsto β atTop (𝓝 0) → (∀ᶠ n in atTop, 0 ≤ β n) →
      (∀ n b, ‖M n b‖ ≤ K) →
      (∀ n b v, weakNorm (M n b v) ≤ weakNorm v) →
      (∀ b v, Tendsto (fun n => M n b v) atTop (𝓝 v)) →
      (∀ n b g v, trialWeakPhasePair (A n b g) v = trialWeakPhasePair g (M n b v)) →
      let D (n : ℕ) (b : Space3) :=
        A n b (trialEinsteinDensityGradient c (N n) (β n) (M n b (u n)))
      (∀ᶠ n in atTop, AEStronglyMeasurable (D n) volume) →
      (∀ᶠ n in atTop, Integrable (fun b => ‖p n b‖ ^ 2 • D n b) volume) →
      Tendsto (fun n => weakNorm ((∫ b, ‖p n b‖ ^ 2 • D n b) -
        ‖p₀‖ ^ 2 • (trialEinsteinPhysicalRemainder c x • x +
          strongFree x • (trialEinsteinPhysicalGradient c).gradient x))) atTop (𝓝 0) := by
  obtain ⟨s, hs, hGradient⟩ := newton_density_gradient_limit c
  obtain ⟨r, C, hr, _, hBound⟩ := trialEinsteinDensity_bounds c
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨min s (r / K), lt_min hs (div_pos hr hK₀), ?_⟩
  intro p p₀ N β M A u x hx hu hp hN hβ hβ₀ hStrong hContract hFixed hPair D hMeas hInt
  let G (n : ℕ) (b : Space3) := trialEinsteinDensityGradient c (N n) (β n) (M n b (u n))
  let g₀ := trialEinsteinPhysicalRemainder c x • x +
    strongFree x • (trialEinsteinPhysicalGradient c).gradient x
  have hMoving (b : Space3) : Tendsto (fun n => M n b (u n)) atTop (𝓝 x) := by
    have hError : Tendsto (fun n => M n b (u n - x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ((M n b).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hStrong n b) (norm_nonneg _))) ?_
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul K
    simpa only [map_sub, sub_add_cancel, zero_add] using hError.add (hFixed b x)
  have hPoint (b : Space3) : Tendsto (fun n => weakNorm (D n b - g₀)) atTop (𝓝 0) :=
    newton_adjoint_limit (fun n => hPair n b) (fun n => hContract n b) (hFixed b)
      (hGradient _ N β (hx.trans_le (min_le_left _ _)) (hMoving b) hN hβ)
  have hDBound : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, weakNorm (D n b) ≤ ‖weakHilbert‖ * (C * r ^ 4) := by
    filter_upwards [hu.norm.eventually_lt_const (hx.trans_le (min_le_right _ _)),
      hβ.eventually_lt_const hr, hβ₀] with n hn hβn hβn₀
    refine ae_of_all _ fun b => ?_
    have hLocal : ‖M n b (u n)‖ ≤ r := by
      calc
        _ ≤ ‖M n b‖ * ‖u n‖ := (M n b).le_opNorm _
        _ ≤ K * (r / K) := mul_le_mul (hStrong n b) hn.le (norm_nonneg _) hK₀.le
        _ = r := by rw [mul_comm, div_mul_cancel₀ _ hK₀.ne']
    have hG := (hBound (N n) r (β n) _ hβn₀ hβn.le hLocal le_rfl).2.1
    exact (newton_adjoint_contraction (hPair n b) (hContract n b) (G n b)).trans
      ((weakHilbert.le_opNorm _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _)))
  exact newton_intensity_gradient p p₀ D hp hMeas hDBound (ae_of_all _ hPoint) hInt

end QG.Scalar.Laboratory
