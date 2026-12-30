import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct

/-! Detect the physical low-frequency norm with order-two test directions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Geometry.Dirichlet

set_option autoImplicit false

/-- The ball restriction itself is an admissible direction for the low-frequency test. -/
theorem newton_low_duality {u B : ℝ} {g : Amp} (hg : X 2 g) (hB : 0 ≤ B)
    (h : ∀ {v : Amp}, X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
      |trialWeakPhasePair (newtonPoint g) (newtonPoint v)| ≤ B * normAmp v) :
    normAmp ((Metric.ball (0 : Space3) u).indicator g) ≤ B := by
  let U := Metric.ball (0 : Space3) u
  let v := U.indicator g
  have hWeight : xWeight 2 v = U.indicator (xWeight 2 g) := by
    funext k
    by_cases hk : k ∈ U <;> simp [xWeight, weightedAmp, v, hk]
  have hv : X 2 v := by
    rw [X, hWeight]
    exact newton_indicator_amp measurableSet_ball hg
  have hOff (k : Space3) (hk : u ≤ ‖k‖) : v k = 0 :=
    indicator_of_notMem (fun hm => (not_lt_of_ge hk) (mem_ball_zero_iff.mp hm)) g
  have hPair : pairAmp g v = pairAmp v v := by
    apply integral_congr_ae
    refine Eventually.of_forall fun k => ?_
    by_cases hk : k ∈ U <;> simp [v, hk]
  have hTest := h hv hOff
  rw [newton_point_eq hg, newton_point_eq hv, trialWeakPhasePair_physical hg hv,
    hPair, pair_norm_sq (amplitude_norm_of_X hv).1, ← Complex.ofReal_pow, Complex.ofReal_re,
    abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))] at hTest
  change normAmp v ≤ B
  rcases eq_or_lt_of_le (show 0 ≤ normAmp v from Real.sqrt_nonneg _) with hv₀ | hvPos
  · rwa [← hv₀]
  apply (mul_le_mul_iff_right₀ hvPos).mp
  nlinarith only [hTest, sq_nonneg (normAmp v)]

end QG.Scalar.Laboratory
