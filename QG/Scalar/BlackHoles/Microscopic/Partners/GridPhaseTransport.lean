import QG.Recognition.Levy

/-! A bounded intertwiner of the rounded-energy phases transports all
measurable energy events. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic

private theorem waveIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (QG.Recognition.wave t) μ :=
  Integrable.of_bound (waveBB t).1.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (waveNorm t x).le)

private theorem spectral_projection_inner {K : Hilbert} (S : Spectrum K)
    {A : Set ℝ} (hA : MeasurableSet A) (u v : K.E) :
    ⟪S.P A u, S.P A v⟫_ℂ = ⟪u, S.P A v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, (S.symm A hA).adjoint_eq]
  exact congrArg (fun z => ⟪u,z⟫_ℂ)
    (DFunLike.congr_fun (by simpa only [Set.inter_self] using (S.inter A A hA hA).symm) v)

/-- Bounded intertwiners of every signed phase intertwine the full
spectral event projections. -/
theorem gridPhaseTransport {H K : Hilbert} (S : Spectrum H) (T : Spectrum K)
    (L : Between H K)
    (h : ∀ t v, L (S.bounded (forward 1 t) v) = T.bounded (forward 1 t) (L v))
    {A : Set ℝ} (hA : MeasurableSet A) (v : H.E) :
    L (S.P A v) = T.P A (L v) := by
  have hw (t : ℝ) (u : H.E) :
      L (S.bounded (wave t) u) = T.bounded (wave t) (L u) := by
    rw [waveForward (by norm_num : (0 : ℝ) < 1)]
    exact h _ _
  have hcross (t : ℝ) (w : K.E) :
      ⟪L.adjoint w, S.bounded (wave t) v⟫_ℂ =
        ⟪w, T.bounded (wave t) (L v)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hw]
  have hswap (t : ℝ) (w : K.E) :
      ⟪v, S.bounded (wave t) (L.adjoint w)⟫_ℂ =
        ⟪L v, T.bounded (wave t) w⟫_ℂ := by
    rw [← neg_neg t, waveNeg, ← boundedAdj _ (waveBB (-t)),
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hw,
      ← ContinuousLinearMap.adjoint_inner_right, boundedAdj _ (waveBB (-t)), ← waveNeg, neg_neg]
  have hreal (w : K.E) : (⟪w, L (S.P A v)⟫_ℂ).re = (⟪w, T.P A (L v)⟫_ℂ).re := by
    let a := L.adjoint w
    let b := L v
    let := S.finite (a + v)
    let := S.finite (a - v)
    let := T.finite (w + b)
    let := T.finite (w - b)
    have hμ : S.law (a + v) + T.law (w - b) = S.law (a - v) + T.law (w + b) := by
      apply Measure.ext_of_charFun
      funext t
      simp only [← waveChar, integral_add_measure (waveIntegrable _ t) (waveIntegrable _ t),
        ← boundedDiag _ (waveBB t), map_add, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, a, b, hcross, hswap]
      ring
    have hm := congrArg (fun μ : Measure ℝ => (μ A).toReal) hμ
    simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm
    change (S.law (a+v)).real A + (T.law (w-b)).real A =
      (S.law (a-v)).real A + (T.law (w+b)).real A at hm
    simp only [Spectral.mass _ _ _ hA, map_add, map_sub, norm_add_sq (𝕜 := ℂ),
      norm_sub_sq (𝕜 := ℂ), spectral_projection_inner _ hA, RCLike.re_to_complex,
      a, b, ContinuousLinearMap.adjoint_inner_left] at hm
    linarith
  have hz := hreal (L (S.P A v) - T.P A (L v))
  have he : (⟪L (S.P A v) - T.P A (L v), L (S.P A v) - T.P A (L v)⟫_ℂ).re = 0 := by
    rw [inner_sub_right, Complex.sub_re, hz, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (Complex.ext he (inner_self_im (𝕜 := ℂ) _)))

end QG.Scalar.Microscopic
