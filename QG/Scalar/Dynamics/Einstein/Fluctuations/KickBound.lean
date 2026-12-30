import QG.Scalar.Dynamics.Einstein.Fluctuations.KickKernel
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickWeight
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkTwo
import QG.Scalar.Dynamics.Einstein.Fluctuations.QuadraticBound
import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange

/-! `sp:II:qu:calibration`. Uniform control of the shear differential in both directions,
including the vanishing-centre case. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (TangentBound)
open private kick_pure from QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}

/-- The true energy-coordinate centre controls the amplitude differential
of the physical shear. The constant is independent of the scale. -/
theorem kick_tangent_bound (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l) {y : Amp}, X 2 y → Amplitude (toAmp c y) →
      let T := kickTangent A hl (toAmp c y)
      TangentBound (1 + D * xNorm 2 y) T ∧
      ∀ a, Amplitude a → normAmp (T.direct a - a) ≤ D * xNorm 2 y * normAmp a := by
  obtain ⟨K,hK,hBound⟩ := kick_kernel A
  let t := -1 / c.hbar
  let C := 4 / Real.sqrt c.hbar
  have hC : 0 ≤ C := by unfold C; positivity
  let D := 4 * |t| * (K * C)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro l hl y hy hf T
  let P := responseLargeKickQuadratic A hl (toAmp c y)
  obtain ⟨hw,hN⟩ := kick_weight_of_X c hy
  have hY : 0 ≤ xNorm 2 y := Real.sqrt_nonneg _
  have hB : 0 ≤ K * C * xNorm 2 y := by positivity
  have hForm (u v : realFrameSpace) : |P.B u v| ≤ K * C * xNorm 2 y * ‖u‖ * ‖v‖ := by
    refine (hBound hl hf hw u v).trans ?_
    rw [mul_assoc K C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN hK) (norm_nonneg _)) (norm_nonneg _)
  have hCost : 4 * |t| * (K * C * xNorm 2 y) = D * xNorm 2 y := (mul_assoc _ _ _).symm
  have hLin : P.L = 0 := kick_pure A hl _
  refine ⟨⟨le_add_of_nonneg_right (by unfold D; positivity),?_⟩,?_⟩
  · intro a ha
    obtain ⟨hF,hI⟩ := kickTangent_apply A hl (toAmp c y) ha
    dsimp only [T]
    rw [hF,hI,← hCost]
    exact ⟨quadratic_label_bound P hLin hB hForm t ha,
      by simpa only [abs_neg] using quadratic_label_bound P hLin hB hForm (-t) ha⟩
  · intro a ha
    dsimp only [T]
    rw [(kickTangent_apply A hl (toAmp c y) ha).1, ← hCost]
    exact quadratic_label_delta P hLin hB hForm t ha

/-- Uniform bound at any sequence of marked physical endpoints. -/
theorem kick_tangent_mark (A : Shear c) {U : Set History} {L : ℕ → ℝ}
    {y : ℕ → Amp} {d k : ℕ → History} (hl : ∀ n, 0 < L n)
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (k n))) atTop (𝓝 0)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (kickTangent A (hl n) (toAmp c (y n))) := by
  obtain ⟨D,hD,h⟩ := kick_tangent_bound A
  refine ⟨1 + D * (1 + e.bound * e.small),?_⟩
  filter_upwards [fitted_mark_two hU hd hm hy hClose] with n hn
  have hB := (h (hl n) (hy.smooth n 2) (hy.valid n)).1
  have hle := add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hn hD)
  refine ⟨hB.1.trans hle,fun a ha => ?_⟩
  have hPrice := mul_le_mul_of_nonneg_right hle (show 0 ≤ normAmp a from Real.sqrt_nonneg _)
  exact ⟨(hB.2 a ha).1.trans hPrice,(hB.2 a ha).2.trans hPrice⟩

end QG.Scalar.Dynamics.Einstein
