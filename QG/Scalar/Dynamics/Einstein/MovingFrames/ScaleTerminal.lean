import QG.Scalar.Dynamics.Einstein.MovingFrames.ActualTwice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ExpansionCalculus
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The error price of the vector quadratic coefficient bounds the
second derivative of every scalar matrix element at the signed date. -/
theorem response_scale_terminal (w : Field x) (a : TestsAtMarks) (ha : FixedList a)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hAssigned : Assigned x f) (hBounds : QG.Canonical.FactorBounds f)
    (s : ResponseScale) (b : ℕ → ℝ) (v : ℕ → x.H.E)
    (hv : ∀ᶠ n in atTop, ∀ᵐ r ∂x.F.energy.law (v n), r ≤ 2 * s.R n)
    (p : ℕ → ℝ → ℝ)
    (h : ∃ d y : ℕ → x.H.E,
      (∀ᶠ n in atTop,
        ResponseExpansion (fun t => quantumResponse w a (s.L n) (b n + t) (v n)) (d n) (y n)) ∧
      ScaleColumn x.F.energy s (fun n => (s.R n) ^ (9/2 : ℝ) / s.L n * ‖v n‖)
        (fun n => y n - iteratedDeriv 2 (fun r => cis (p n r)) (b n) • v n)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ q : x.H.E,
      let F (r : ℝ) := ⟪q, quantumResponse w a (s.L n) r (v n)⟫_ℂ
      DifferentiableAt ℝ F (b n) ∧ ∃ y : ℂ, HasDerivAt (deriv F) y (b n) ∧
        ‖y - iteratedDeriv 2 (fun r => cis (p n r)) (b n) * ⟪q, v n⟫_ℂ‖ ≤
          ((s.L n) ^ ε / s.L n * (s.R n) ^ (9/2 : ℝ)) * ‖q‖ * ‖v n‖ := by
  obtain ⟨d, y, hExpansion, hError⟩ := h
  intro ε hε
  filter_upwards [s.range, hv, hExpansion, hError.norm hε] with n hRange hv hExp hNorm q
  intro F
  have hL : 1 ≤ s.L n := hRange.1.trans hRange.2
  have hDiff (t : ℝ) : DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t :=
    response_actual_twice w a ha A S B hx hF hAssigned hBounds (b := t) hL hv q
  refine ⟨(hDiff (b n)).1, ⟪q, y n⟫_ℂ, ?_, ?_⟩
  · apply response_peano_second (d := ⟪q, d n⟫_ℂ) (fun t => (hDiff t).1) (hDiff (b n)).2
    simpa only [ResponseExpansion, F, add_zero] using hExp.inner q
  · rw [← inner_smul_right, ← inner_sub_right]
    calc
      _ ≤ ‖q‖ * ‖y n - iteratedDeriv 2 (fun r => cis (p n r)) (b n) • v n‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖q‖ * ((s.L n) ^ ε * ((s.R n) ^ (9/2 : ℝ) / s.L n * ‖v n‖)) :=
        mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
      _ = _ := by ring

end QG.Scalar.Fields
