import QG.Scalar.Integration.Calibration.SelectedReceiverRows

/-! Square-summed control of the actual fitted quadratic row readings. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Scalar.Fields
open private abs_ev_re_le from QG.Scalar.Fields.Energy.Traces.CorrectedSeries

private theorem receiverQuadratic_read_sub {H : Hilbert} (T : Op H) (v w : H.E) :
    |(ev v T).re - (ev w T).re| ≤ ‖T‖ * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have h : ev v T - ev w T = ⟪v - w, T v⟫_ℂ + ⟪w, T (v - w)⟫_ℂ := by
    simp only [ev, inner_sub_left, map_sub, inner_sub_right]
    abel
  rw [← Complex.sub_re, h]
  calc
    _ ≤ ‖⟪v - w, T v⟫_ℂ + ⟪w, T (v - w)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪v - w, T v⟫_ℂ‖ + ‖⟪w, T (v - w)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v - w‖ * (‖T‖ * ‖v‖) + ‖w‖ * (‖T‖ * ‖v - w‖) :=
      add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
    _ = _ := by ring

/-- A common square-summable envelope controls the full trace difference,
including both placements of the differing window column. -/
theorem receiverQuadratic_trace_sub {H : Hilbert} {ι : Type} (T : Op H) (v w : ι → H.E)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (hs : Summable (fun i => g i ^ 2))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hv : ∀ i, ‖v i‖ ≤ B * g i)
    (hd : ∀ i, ‖v i - w i‖ ≤ ε * g i) :
    Summable (fun i => (ev (v i) T).re) ∧ Summable (fun i => (ev (w i) T).re) ∧
      |(∑' i, (ev (v i) T).re) - ∑' i, (ev (w i) T).re| ≤
        ‖T‖ * (2 * B + ε) * ε * ∑' i, g i ^ 2 := by
  have hw (i : ι) : ‖w i‖ ≤ (B + ε) * g i := calc
    _ ≤ ‖v i‖ + ‖v i - w i‖ := by
      have he : v i + (w i - v i) = w i := by abel
      simpa only [he, norm_sub_rev (w i) (v i)] using norm_add_le (v i) (w i - v i)
    _ ≤ B * g i + ε * g i := add_le_add (hv i) (hd i)
    _ = _ := by ring
  have hSummable (u : ι → H.E) {D : ℝ} (hu : ∀ i, ‖u i‖ ≤ D * g i) :
      Summable (fun i => (ev (u i) T).re) := by
    apply Summable.of_norm_bounded (hs.mul_left (‖T‖ * D ^ 2))
    intro i
    rw [Real.norm_eq_abs]
    exact (abs_ev_re_le T (u i)).trans (by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) (norm_nonneg _))
  have hvs := hSummable v hv
  have hws := hSummable w hw
  refine ⟨hvs, hws, ?_⟩
  rw [← Real.norm_eq_abs]
  apply HasSum.norm_le_of_bounded (hvs.hasSum.sub hws.hasSum)
    (hs.hasSum.mul_left (‖T‖ * (2 * B + ε) * ε))
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖T‖ * (‖v i‖ + ‖w i‖) * ‖v i - w i‖ :=
      receiverQuadratic_read_sub T (v i) (w i)
    _ ≤ ‖T‖ * (B * g i + (B + ε) * g i) * (ε * g i) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add (hv i) (hw i)) (norm_nonneg _))
        (hd i) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (add_nonneg (mul_nonneg hB (hg i)) (mul_nonneg (add_nonneg hB hε) (hg i))))
    _ = _ := by ring

end QG.Scalar.Integration
