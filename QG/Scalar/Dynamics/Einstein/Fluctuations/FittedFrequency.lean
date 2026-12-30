import QG.Scalar.Laboratory.NewtonExitFrequency

/-! The physical frequency comparison for two moving fitted centres. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (xNorm_smul xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false

/-- The polarized exit estimate applies in both directions once the
fitted and reference data share an eventual `X 6` radius. -/
theorem fitted_center_frequency {c : Constants} (A : Shear c)
    (L : ℕ → ℝ) (hp : ∀ n, 0 < L n) (y z : ℕ → Amp) {R : ℝ}
    (hy : ∀ᶠ n in atTop, X 6 (y n) ∧ Amplitude (toAmp c (y n)))
    (hz : ∀ᶠ n in atTop, X 6 (z n) ∧ Amplitude (toAmp c (z n)))
    (hBound : ∀ᶠ n in atTop, xNorm 6 (z n) ≤ R)
    (hClose : Tendsto (fun n => xNorm 6 (y n - z n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      normAmp (weightedAmp (centre A (L n • dilate (L n) (toAmp c (y n))))
        (ScalarModel.BH.frequency c)) -
      normAmp (weightedAmp (centre A (L n • dilate (L n) (toAmp c (z n))))
        (ScalarModel.BH.frequency c))) atTop (𝓝 0) := by
  let r := max 0 R + 1
  have hr : 0 ≤ r := add_nonneg (le_max_left _ _) zero_le_one
  obtain ⟨K, hK, hPrice⟩ := QG.Scalar.Laboratory.newton_exit_frequency A hr
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := min 1 (η / (K + 1))
  have hK₁ : 0 < K + 1 := by positivity
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hη hK₁)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεsq : ε ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le hε₁ 2
  have hKε : K * ε < η := calc
    K * ε < (K + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one K) hε
    _ = ε * (K + 1) := mul_comm _ _
    _ ≤ η := (le_div_iff₀ hK₁).mp (min_le_right _ _)
  filter_upwards [hy, hz, hBound, hClose.eventually_lt_const (sq_pos_of_pos hε)]
    with n hyn hzn hznR hn
  have hDiff := x_sub hyn.1 hzn.1
  have hRev : xNorm 6 (z n - y n) = xNorm 6 (y n - z n) := by
    rw [show z n - y n = (-1 : ℝ) • (y n - z n) by rw [neg_one_smul, neg_sub],
      xNorm_smul _ hDiff]
    norm_num
  have hzR : xNorm 6 (z n) ≤ r :=
    hznR.trans ((le_max_right (0 : ℝ) R).trans (le_add_of_nonneg_right zero_le_one))
  have hyR : xNorm 6 (y n) ≤ r := calc
    xNorm 6 (y n) = xNorm 6 ((y n - z n) + z n) := by rw [sub_add_cancel]
    _ ≤ xNorm 6 (y n - z n) + xNorm 6 (z n) := xNorm_add_le hDiff hzn.1
    _ ≤ 1 + max 0 R := add_le_add (hn.le.trans hεsq) (hznR.trans (le_max_right _ _))
    _ = r := add_comm _ _
  have hForward := hPrice hzn.1 hyn.1 hzn.2 hyn.2 hzR hε hε₁ hn.le (hp n)
  have hBackward := hPrice hyn.1 hzn.1 hyn.2 hzn.2 hyR hε hε₁
    (hRev.trans_le hn.le) (hp n)
  rw [Real.dist_eq, sub_zero]
  refine (abs_le.mpr ⟨?_, ?_⟩).trans_lt hKε
  · linarith only [hBackward]
  · linarith only [hForward]

end QG.Scalar.Fields
