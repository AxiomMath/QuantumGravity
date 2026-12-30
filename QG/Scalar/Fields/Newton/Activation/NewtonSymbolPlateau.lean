import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg

/-! Eventual unit activation from the limiting physical coordinates. -/

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open private softLambda softGamma softAngle softDenominator softDenominator_spec
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

/-- A bounded strong reading and a strictly positive limiting cone defect put
all four factors of the activation symbol on their unit plateaux. -/
theorem newton_symbol_plateau {a u : ℝ} (ha : 0 < a) (hu : a / 4 < u)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεt : Tendsto ε atTop (𝓝 0))
    {p : ℕ → Fin 7 → ℝ} (h₀ : ∀ᶠ n in atTop, p n 0 ≤ 25 * a)
    (h₁ : Tendsto (fun n => p n 1) atTop (𝓝 u))
    (h₂ : Tendsto (fun n => p n 2) atTop (𝓝 u))
    (h₃ : Tendsto (fun n => p n 3) atTop (𝓝 u))
    {v : Fin 3 → ℝ} (h₄ : Tendsto (fun n => p n 4) atTop (𝓝 (v 0)))
    (h₅ : Tendsto (fun n => p n 5) atTop (𝓝 (v 1)))
    (h₆ : Tendsto (fun n => p n 6) atTop (𝓝 (v 2)))
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < u ^ 2) :
    ∀ᶠ n in atTop, newtonActivationSymbol a (ε n) (p n) = 1 := by
  have hu₀ : 0 < u := by linarith
  have hu₈ : a / 8 < u := by linarith
  have hcone : Tendsto (fun n => p n 2 ^ 2 - (p n 4 ^ 2 + p n 5 ^ 2 + p n 6 ^ 2) - 4 * ε n)
      atTop (𝓝 (u ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))) := by
    simpa only [mul_zero, sub_zero] using
      (((h₂.pow 2).sub (((h₄.pow 2).add (h₅.pow 2)).add (h₆.pow 2))).sub (hεt.const_mul 4))
  have hratio : Tendsto (fun n => p n 3 / p n 2) atTop (𝓝 1) := by
    change Tendsto ((fun n => p n 3) / (fun n => p n 2)) atTop (𝓝 1)
    simpa only [div_self hu₀.ne'] using h₃.div h₂ hu₀.ne'
  filter_upwards [h₀, h₁.eventually (eventually_gt_nhds hu), h₂.eventually (eventually_gt_nhds hu₈),
    hcone.eventually (eventually_gt_nhds (sub_pos.mpr hv)),
    hratio.eventually (eventually_gt_nhds (by norm_num : (3 / 4 : ℝ) < 1))]
    with n hn₀ hn₁ hn₂ hncone hnratio
  have hstrong := movingOrderedWait_strongProfile_low ((div_le_iff₀ ha).mpr hn₀)
  have hlambda : softLambda a (p n 1) = 1 := by
    unfold softLambda
    apply Real.smoothTransition.one_of_one_le
    have hq : 2 ≤ 8 * p n 1 / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith only [hq]
  have hgamma : softGamma ((p n 2 ^ 2 - (p n 4 ^ 2 + p n 5 ^ 2 + p n 6 ^ 2)) / ε n) = 1 := by
    unfold softGamma
    apply Real.smoothTransition.one_of_one_le
    have hq : 4 ≤ (p n 2 ^ 2 - (p n 4 ^ 2 + p n 5 ^ 2 + p n 6 ^ 2)) / ε n :=
      (le_div_iff₀ (hε n)).mpr (by linarith only [hncone])
    linarith only [hq]
  have hangle : Real.sin (softAngle (p n 3 / softDenominator a (p n 2))) = 1 := by
    have hden := (softDenominator_spec ha (by linarith : 0 ≤ p n 2)).2 hn₂.le
    rw [hden, softAngle, Real.smoothTransition.one_of_one_le (by linarith only [hnratio]),
      mul_one, Real.sin_pi_div_two]
  simp only [newtonActivationSymbol, hstrong, hlambda, hgamma, hangle, one_mul]

end QG.Scalar.Fields
