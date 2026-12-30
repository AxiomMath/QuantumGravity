import QG.Scalar.Geometry.Flow.WordEnergy
import QG.Scalar.Geometry.Flow.CutFlowMultiplier

/-! The derivative-loss estimate used by the frequency-independent
energy inequalities. The lower order factor is small at order six,
and bounded by the preceding induction step at every higher order. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow MeasureTheory

theorem cutoff_order_bound (N : ℕ) {m : ℕ} {y : Amp} (hy : X m y) :
    X m (energyCutoff N y) ∧ xNorm m (energyCutoff N y) ≤ xNorm m y := by
  classical
  let S := Metric.ball (0 : Space3) (N : ℝ)
  let w := S.indicator (fun k => ScalarModel.bracket k ^ m)
  have hw : Measurable w :=
    (show Measurable (fun k : Space3 => ScalarModel.bracket k ^ m) by unfold ScalarModel.bracket; fun_prop).indicator
      measurableSet_ball
  have hb (k : Space3) : |w k| ≤ 1 * ScalarModel.bracket k ^ m := by
    have h : 0 ≤ ScalarModel.bracket k ^ m := pow_nonneg (Real.sqrt_nonneg _) _
    by_cases hk : k ∈ S <;> simp [w, hk, abs_of_nonneg h, h]
  have he : xWeight m (energyCutoff N y) = weightedAmp y w := by
    funext k
    by_cases hk : k ∈ S <;> simp [xWeight, weightedAmp, energyCutoff, w, S, hk]
  rw [X, xNorm, he]
  simpa only [one_mul] using weighted_amplitude_of_X hy hw hb

def PhaseGradient.TameRemainders {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (r : ℝ) : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ C > 0, ∀ y, inBall r y → SmoothEnergy y →
    ∀ n ≤ m, ∀ a : Fin n → Axis, ∀ N : ℕ,
      normAmp (vectorField (energyCutoff N (G.wordRemainder a y))) ≤
        C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y

end QG.Scalar.Geometry.Dirichlet
