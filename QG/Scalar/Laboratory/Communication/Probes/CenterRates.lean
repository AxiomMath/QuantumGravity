import QG.Scalar.Laboratory.Communication.Probes.CenterWidth
import QG.Scalar.Laboratory.Communication.Probes.CenterWide

/-! Smooth centre limits and wide-scale derivative prices for the same family. -/

open Filter
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)
open ScalarModel.Lab (Smoothing)

set_option autoImplicit false

/-- The finite-cut transitions give convergence of every centre derivative
and transfer the undifferentiated wide-scale price to all orders on the limit. -/
theorem center_rates {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Smoothing → α → ℕ → Space3 → E) (G : Smoothing → α → Space3 → E)
    (ρ w : α → ℝ) (hρ : ∀ t, 0 < ρ t) (hw : ∀ t, 0 ≤ w t)
    (hf : ∀ R t n, ContDiff ℝ ∞ (F R t n))
    (h : ∀ R t r, Tendsto (fun n => F R t n r) atTop (𝓝 (G R t r)))
    (b : ∀ R t, ∃ K : ℝ, 0 ≤ K ∧ ∀ n r, ‖F R t n r‖ ≤ K)
    (price : ∀ R, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 2 ≤ ρ t → ∀ r,
      ‖G R t r‖ ≤ C * (ρ t) ^ (-3 : ℤ) * (1 + Real.log (ρ t)) ^ C * w t)
    (hD : ∀ R (e : Space3), ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
      ∀ t (n : ℕ) r, (ρ t + (n + 1 : ℝ)⁻¹) • fderiv ℝ (F R t n) r e =
        ∑ k, a k • F (P k) t n r)
    (R : Smoothing) :
    (∀ t, ContDiff ℝ ∞ (G R t) ∧ ∀ (m : ℕ) r,
      Tendsto (fun n => iteratedFDeriv ℝ m (F R t n) r) atTop
        (𝓝 (iteratedFDeriv ℝ m (G R t) r))) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, 2 ≤ ρ t → ∀ r,
        (ρ t) ^ m * ‖iteratedFDeriv ℝ m (G R t) r‖ ≤
          C * (ρ t) ^ (-3 : ℤ) * (1 + Real.log (ρ t)) ^ C * w t := by
  have hWidth (P : Smoothing) (t : α) :
      ContDiff ℝ ∞ (G P t) ∧ ∀ (m : ℕ) r,
        Tendsto (fun n => iteratedFDeriv ℝ m (F P t n) r) atTop
          (𝓝 (iteratedFDeriv ℝ m (G P t) r)) := by
    refine center_width (fun Q => F Q t) (fun Q => G Q t) (hρ t)
      (fun Q => hf Q t) (fun Q => h Q t) (fun Q => b Q t) ?_ P
    intro Q e
    obtain ⟨a, profiles, hCut⟩ := hD Q e
    exact ⟨a, profiles, hCut t⟩
  have hTransition (Q : Smoothing) (e : Space3) :
      ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
        ∀ t r, ρ t • fderiv ℝ (G Q t) r e = ∑ k, a k • G (P k) t r := by
    obtain ⟨a, P, hCut⟩ := hD Q e
    refine ⟨a, P, fun t r => ?_⟩
    exact center_transition (F Q t) (G Q t) r e (ρ t) ((hWidth Q t).2 1 r)
      a (fun k n => F (P k) t n r) (fun k => G (P k) t r)
      (fun k => h (P k) t r) (fun n => hCut t n r)
  exact ⟨hWidth R, fun m =>
    center_wide G ρ w hw (fun Q t => (hWidth Q t).1) price hTransition m R⟩

end QG.Scalar.Measurements.Laboratory
