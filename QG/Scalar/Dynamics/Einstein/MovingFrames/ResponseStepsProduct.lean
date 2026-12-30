import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSteps

/-! Signed differences of a moving column multiplied by a scalar. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Multiplication by a bounded scalar preserves the first and symmetric
second difference prices. The latter contains two products of first differences. -/
theorem ResponseSteps.smul {H : Hilbert} {s : ResponseScale} {k : ℕ} {a b c : ℕ → ℂ}
    {u v w : ℕ → H.E} (h : ResponseSteps s k a b c) (g : ResponseSteps s k u v w)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hu : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖u n‖ ≤ s.L n^ε) :
    ResponseSteps s k (fun n => a n • u n) (fun n => b n • v n) (fun n => c n • w n) := by
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  filter_upwards [h δ hδ, g δ hδ, hu δ hδ,
    ((tendsto_rpow_atTop hδ).comp s.large).eventually_ge_atTop (4 : ℝ), s.range]
    with n hs hv hu hM hRange
  let A := ((s.L n)^k)⁻¹ * s.R n
  let M := (s.L n)^δ
  have hL := zero_lt_one.trans_le (hRange.1.trans hRange.2)
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le _)) (zero_le_one.trans hRange.1)
  have hM₁ : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 4).trans hM
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have hMM : 0 ≤ M * M := mul_nonneg hM₀ hM₀
  have hPow : M * M * M = (s.L n)^ε := by
    dsimp only [M]
    rw [← Real.rpow_add hL, ← Real.rpow_add hL, show δ + δ + δ = ε by dsimp only [δ]; ring]
  have hBudget {p : ℝ} (hp : 0 ≤ p) : 4 * (M * M) * p ≤ (s.L n)^ε * p := by
    apply mul_le_mul_of_nonneg_right _ hp
    calc
      _ ≤ M * (M * M) := mul_le_mul_of_nonneg_right hM hMM
      _ = _ := by rw [← mul_assoc, hPow]
  have hMono {p : ℝ} (hp : 0 ≤ p) : M * p ≤ (M * M) * p :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM₀ hM₁) hp
  have hSmul {z : ℂ} {x : H.E} {p q : ℝ} (hz : ‖z‖ ≤ p) (hx : ‖x‖ ≤ q) :
      ‖z • x‖ ≤ p * q := by
    rw [norm_smul]
    exact mul_le_mul hz hx (norm_nonneg _) ((norm_nonneg _).trans hz)
  have hStep {z : ℂ} {x : H.E} (hz : ‖z‖ ≤ 1) (hza : ‖z - a n‖ ≤ M * A)
      (hxu : ‖x - u n‖ ≤ M * A) : ‖z • x - a n • u n‖ ≤ (s.L n)^ε * A := by
    have he : z • x - a n • u n = z • (x - u n) + (z - a n) • u n := by
      rw [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ 1 * (M * A) + (M * A) * M :=
        (norm_add_le _ _).trans (add_le_add (hSmul hz hxu) (hSmul hza hu))
      _ ≤ 4 * (M * M) * A := by
        nlinarith only [hMono hA, mul_nonneg hMM hA]
      _ ≤ _ := hBudget hA
  refine ⟨hStep (hb n) hs.1 hv.1, hStep (hc n) hs.2.1 hv.2.1, ?_⟩
  have he : (b n • v n - a n • u n) + (c n • w n - a n • u n) =
      a n • ((v n - u n) + (w n - u n)) + ((b n - a n) + (c n - a n)) • u n +
        (b n - a n) • (v n - u n) + (c n - a n) • (w n - u n) := by
    simp only [smul_add, smul_sub, add_smul, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ 1 * (M * A^2) + (M * A^2) * M + (M * A) * (M * A) + (M * A) * (M * A) := by
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hSmul (ha n) hv.2.2) (hSmul hs.2.2 hu)))
          (hSmul hs.1 hv.1))) (hSmul hs.2.1 hv.2.1))
    _ ≤ 4 * (M * M) * A^2 := by nlinarith only [hMono (sq_nonneg A)]
    _ ≤ _ := hBudget (sq_nonneg A)

end QG.Scalar.Fields
