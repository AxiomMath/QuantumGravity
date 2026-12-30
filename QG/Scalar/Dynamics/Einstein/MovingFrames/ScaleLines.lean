import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion
import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneLine
import QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

/-! In the commuting quadratic and displacement factors the linear
and quadratic parts of the label give Stone lines at different dates.
One graph insertion supplies both prices. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open private stoneOrbit_continuous from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {k : ℕ → ℝ} {U : ℕ → ℝ → Unitary H H} {G : ℕ → Spectrum H}

theorem scale_stone_lines (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hU : ∀ᶠ n in atTop, Stone (G n) (U n))
    (hInsert : ∀ {p u}, ScaleColumn E s p u →
      ∃ v, ScaleColumn E s (k*p) v ∧
        ∀ᶠ n in atTop, Graph (G n).operator (u n) (v n)) (τ : ℝ) :
    let line := fun n (t : ℝ) => unitaryOp (U n (τ*t))
    let parabola := fun n (t : ℝ) => unitaryOp (U n (τ*(t^2/2)))
    ScaleJet E s k 1 1 line line ∧ ScaleJet E s k 1 1 parabola parabola := by
  intro line parabola
  let a := (τ : ℂ) * Complex.I
  have hk₀ := hk.mono fun _ h => zero_le_one.trans h
  have hStrong (r : ℝ → ℝ) (hr : Continuous r) :
      ∀ᶠ n in atTop, ResponseStrong (fun t => unitaryOp (U n (r t))) := by
    filter_upwards [hU] with n hn
    exact ResponseStrong.of_isometry (fun t v => (U n (r t)).norm_map v)
      (fun v => (stoneOrbit_continuous hn v).comp hr)
  constructor
  · apply ScaleJet.of_column hk₀ (hStrong (fun t => τ*t) (by fun_prop))
    intro p u hu
    obtain ⟨v,hv,h₁⟩ := hInsert hu
    obtain ⟨z,hz,h₂⟩ := hInsert hv
    refine ⟨fun n => a • v n,fun n => a^2 • z n,hu.congr ?_,
      hv.smul (norm_nonneg _) (.of_forall fun _ => le_rfl),
      hz.smul (norm_nonneg _) (.of_forall fun _ => le_rfl),?_⟩
    · filter_upwards [hU] with n hn
      change u n = U n (τ*0) (u n)
      rw [mul_zero,stone_zero hn]
    · filter_upwards [hU,h₁,h₂] with n hn hd hy
      exact response_stone_line hn hd hy τ
  · apply ScaleJet.of_column hk₀ (hStrong (fun t => τ*(t^2/2)) (by fun_prop))
    intro p u hu
    obtain ⟨v,hv,h₁⟩ := hInsert hu
    refine ⟨0,fun n => a • v n,hu.congr ?_,ScaleColumn.zero E s hv.1,
      (hv.smul (a := fun _ => a) (norm_nonneg _) (.of_forall fun _ => le_rfl)).mono ?_,?_⟩
    · filter_upwards [hU] with n hn
      change u n = U n (τ*((0:ℝ)^2/2)) (u n)
      rw [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,stone_zero hn]
    · filter_upwards [hk,hv.1] with n hn h
      exact le_mul_of_one_le_left h hn
    · filter_upwards [hU,h₁] with n hn hd
      exact response_stone_parabola hn hd τ

end QG.Scalar.Fields
