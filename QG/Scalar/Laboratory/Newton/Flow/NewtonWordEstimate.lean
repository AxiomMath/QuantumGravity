import QG.Scalar.Laboratory.Newton.Flow.NewtonJetTest
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordDerivative

/-! A pointwise derivative bound after cancellation of the principal pairing. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakNorm weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- If the derivative of the word pairs with the instantaneous gradient
linearization as the remainder does, only that remainder enters the
moving-slot bound. -/
theorem newton_word_derivative {f : E → ℝ} {x w : ℝ → E} {t : ℝ} {v b r : E}
    {A B A' B' D : ℝ} (hx : HasDerivAt x v t) (hw : HasDerivAt w b t)
    (hp : NewtonKernelPair f) (h0 : NewtonKernelJets 0 (x t) f A B 1)
    (h1 : NewtonKernelJets 1 (x t) f A' B' D)
    (hc : trialWeakPhasePair (w t + fderiv ℝ (newtonGradient f) (x t) (w t)) b =
      trialWeakPhasePair (w t + fderiv ℝ (newtonGradient f) (x t) (w t)) r) :
    ∃ d, HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) +
        fderiv ℝ (fderiv ℝ f) (x s) (w s) (w s)) d t ∧
      |d| ≤ D * ‖v‖ * weakNorm (w t) ^ 2 + 6 * weakNorm (w t) * weakNorm r := by
  let H := fderiv ℝ (fderiv ℝ f)
  let q := fderiv ℝ (fun z => H z (w t) (w t)) (x t) v
  have hTest (u : E) : trialWeakPhasePair (fderiv ℝ (newtonGradient f) (x t) (w t)) u =
      H (x t) (w t) u := by
    have he := newton_jet_test hp h0 Fin.elim0 (w t) u
    change trialWeakPhasePair
        (iteratedFDeriv ℝ 1 (newtonGradient f) (x t) (fun _ : Fin 1 => w t)) u =
      iteratedFDeriv ℝ 0 (fun z => H z (w t) u) (x t) Fin.elim0 at he
    simpa only [iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply] using he
  have hCancel : trialWeakPhasePair (w t) b + H (x t) (w t) b =
      trialWeakPhasePair (w t) r + H (x t) (w t) r := by
    simpa only [map_add, add_apply, hTest] using hc
  have hDeriv := newton_word_energy_hasDerivAt h1.value.smooth hx hw
  change HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) + H (x s) (w s) (w s))
    (q + 2 * (trialWeakPhasePair (w t) b + H (x t) (w t) b)) t at hDeriv
  rw [hCancel] at hDeriv
  refine ⟨_, hDeriv, ?_⟩
  have hq : |q| ≤ D * ‖v‖ * weakNorm (w t) ^ 2 := by
    have hBound := (h1.second (w t) (w t)).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hBound
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (fun z => H z (w t) (w t)) (x t)‖ * ‖v‖ :=
        (fderiv ℝ (fun z => H z (w t) (w t)) (x t)).le_opNorm v
      _ ≤ (D * weakNorm (w t) * weakNorm (w t)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
      _ = _ := by ring
  have hHessian : |H (x t) (w t) r| ≤ weakNorm (w t) * weakNorm r := by
    simpa only [H, Real.norm_eq_abs, one_mul] using (h0.second (w t) r).value
  refine (abs_add_le _ _).trans (add_le_add hq ?_)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (2 * (weakNorm (w t) * weakNorm r) + weakNorm (w t) * weakNorm r) :=
      mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (weakPair_abs (w t) r) hHessian)) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Laboratory
