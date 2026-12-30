import QG.Scalar.Laboratory.Communication.Probes.CenterStep
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Smoothness and derivative convergence of the resolved centre limit. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)

set_option autoImplicit false

set_option maxSynthPendingDepth 12 in
private theorem norm_second_iteratedFDeriv {X E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {m : ℕ} {x : X} :
    ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x‖ =
      ‖iteratedFDeriv ℝ (m + 2) f x‖ := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) E
  rw [fderiv_iteratedFDeriv, LinearIsometryEquiv.comp_fderiv]
  change ‖C.toLinearIsometry.toContinuousLinearMap.comp
    (fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x)‖ = _
  rw [LinearIsometry.norm_toContinuousLinearMap_comp, norm_fderiv_iteratedFDeriv]

/-- Pointwise centre convergence and uniform bounds at every derivative
order give smoothness of the limit and pointwise convergence at every order. -/
theorem center_limits
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → Space3 → E) (g : Space3 → E)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (b : ∀ m : ℕ, ∃ K : ℝ, ∀ n x, ‖iteratedFDeriv ℝ m (f n) x‖ ≤ K) :
    ContDiff ℝ ∞ g ∧ ∀ m : ℕ, ∀ x, Tendsto (fun n => iteratedFDeriv ℝ m (f n) x)
      atTop (𝓝 (iteratedFDeriv ℝ m g x)) := by
  have advance (m : ℕ) (hm : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ m (f n) x)
      atTop (𝓝 (iteratedFDeriv ℝ m g x))) :
      Differentiable ℝ (iteratedFDeriv ℝ m g) ∧
        ∀ x, Tendsto (fun n => iteratedFDeriv ℝ (m + 1) (f n) x)
          atTop (𝓝 (iteratedFDeriv ℝ (m + 1) g x)) := by
    have smooth (n : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ m (f n)) :=
      (hf n).iteratedFDeriv_right (by simp)
    obtain ⟨K₁, h₁⟩ := b (m + 1)
    obtain ⟨K₂, h₂⟩ := b (m + 2)
    obtain ⟨hd, hl⟩ := center_step (fun n => iteratedFDeriv ℝ m (f n))
      (iteratedFDeriv ℝ m g) smooth hm
      ⟨K₁, fun n x => by
        rw [norm_fderiv_iteratedFDeriv]
        exact h₁ n x⟩
      ⟨K₂, fun n x => by
        rw [norm_second_iteratedFDeriv]
        exact h₂ n x⟩
    refine ⟨hd, fun x => ?_⟩
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Space3) E).symm
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def, C] using
      C.continuous.continuousAt.tendsto.comp (hl x)
  have convergence (m : ℕ) : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ m (f n) x)
      atTop (𝓝 (iteratedFDeriv ℝ m g x)) := by
    induction m with
    | zero =>
      intro x
      let C := (continuousMultilinearCurryFin0 ℝ Space3 E).symm
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, C] using
        C.continuous.continuousAt.tendsto.comp (h x)
    | succ m hm => exact (advance m hm).2
  exact ⟨contDiff_of_differentiable_iteratedFDeriv fun m _ => (advance m (convergence m)).1,
    convergence⟩

end QG.Scalar.Measurements.Laboratory
