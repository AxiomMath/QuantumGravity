import QG.Spectral.Continuous
import QG.Recognition.ScalarLaws

/-! Norm bounds and a bounded inverse on a positive spectral band. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- The multiplier preserves its positive band, is a contraction there,
and has an inverse given by the reciprocal on that band. -/
theorem stationSpectralBand {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    (hr : ∀ t, ((f t).re : ℂ) = f t) (hS : IsSelfAdjoint (E.bounded f))
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    let T := {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c}
    let S := E.bounded f
    (∀ u, E.P T u = u → E.P T (S u) = S u) ∧
    (∀ u, E.P T u = u → ‖u - S u‖ ≤ (1 - c) * ‖u‖) ∧
    (∀ u, E.P T u = u → ‖S u‖ ≤ (1 - c) * ‖u‖) ∧
    (∀ u, E.P T u = u → ∀ y, S y = y ∨ S y = -y → ⟪u, y⟫_ℂ = 0) ∧
    ∀ u, E.P T u = u → ∃ v, E.P T v = v ∧ S v = u := by
  let T := {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c}
  let S := E.bounded f
  have hMeas : Measurable (fun t => (f t).re) := Complex.continuous_re.measurable.comp hf.1
  have hT : MeasurableSet T := (measurableSet_le measurable_const hMeas).inter
    (measurableSet_le hMeas measurable_const)
  have hC : 0 ≤ 1 - c := sub_nonneg.mpr hc'
  have hCut (g : X → ℂ) (hg : IsBoundedBorel g) (u : H.E) :
      E.bounded g (E.P T u) = E.bounded (T.indicator g) u := by
    have he : g * ind T = T.indicator g := by
      funext t
      by_cases ht : t ∈ T <;> simp [ind, ht]
    rw [← boundedInd E hT, boundedMul E hg (indBB hT), he]
  have hRange (g : X → ℂ) (hg : IsBoundedBorel (T.indicator g)) (u : H.E) :
      E.P T (E.bounded (T.indicator g) u) = E.bounded (T.indicator g) u := by
    have he : ind T * T.indicator g = T.indicator g := by
      funext t
      by_cases ht : t ∈ T <;> simp [ind, ht]
    rw [← boundedInd E hT, boundedMul E (indBB hT) hg, he]
  have hFix (u : H.E) (hu : E.P T u = u) : E.P T (S u) = S u := by
    have he : S u = E.bounded (T.indicator f) u := by
      simpa only [hu] using hCut f hf u
    rw [he, hRange f (bbInd hT hf)]
  have hBound (g : X → ℂ) (hg : IsBoundedBorel g) (h : ∀ t ∈ T, ‖g t‖ ≤ 1 - c)
      (u : H.E) (hu : E.P T u = u) : ‖E.bounded g u‖ ≤ (1 - c) * ‖u‖ := by
    have he : E.bounded g u = E.bounded (T.indicator g) u := by
      simpa only [hu] using hCut g hg u
    rw [he]
    apply (E.bounded (T.indicator g)).le_of_opNorm_le (boundedNorm E (bbInd hT hg) hC ?_) u
    intro t
    by_cases ht : t ∈ T
    · simpa only [Set.indicator_of_mem ht] using h t ht
    · rwa [Set.indicator_of_notMem ht, norm_zero]
  have hNorm (u : H.E) (hu : E.P T u = u) : ‖S u‖ ≤ (1 - c) * ‖u‖ := by
    apply hBound f hf _ u hu
    intro t ht
    change c ≤ (f t).re ∧ (f t).re ≤ 1 - c at ht
    rw [← hr t, Complex.norm_real, Real.norm_of_nonneg (hc.le.trans ht.1)]
    exact ht.2
  have hDifference (u : H.E) (hu : E.P T u = u) : ‖u - S u‖ ≤ (1 - c) * ‖u‖ := by
    have he : E.bounded (1 - f) u = u - S u := by
      rw [boundedSub E bbOne hf, boundedOne]
    rw [← he]
    apply hBound (1 - f) (bbSub bbOne hf) _ u hu
    intro t ht
    change c ≤ (f t).re ∧ (f t).re ≤ 1 - c at ht
    have hUpper : (f t).re ≤ 1 := ht.2.trans (sub_le_self _ hc.le)
    change ‖(1 : ℂ) - f t‖ ≤ 1 - c
    rw [← hr t, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hUpper)]
    exact sub_le_sub_left ht.1 1
  have hProjection (u : H.E) : E.P T (E.P T u) = E.P T u := by
    change (E.P T * E.P T) u = E.P T u
    rw [← E.inter T T hT hT, Set.inter_self]
  have hSymm : (E.P T).adjoint = E.P T := (E.symm T hT).adjoint_eq
  have hCommute (u : H.E) : S (E.P T u) = E.P T (S u) := by
    have hPS : E.P T * S * E.P T = S * E.P T :=
      ContinuousLinearMap.ext fun v => hFix _ (hProjection v)
    have hSP : E.P T * S * E.P T = E.P T * S := by
      have hAdj := congrArg star hPS
      have hS' : star S = S := hS.star_eq
      simpa only [star_mul, hS', (E.symm T hT).star_eq, mul_assoc] using hAdj
    exact DFunLike.congr_fun (hPS.symm.trans hSP) u
  have hOrth (u : H.E) (hu : E.P T u = u) (y : H.E) (hy : S y = y ∨ S y = -y) :
      ⟪u, y⟫_ℂ = 0 := by
    have hEigenNorm : ‖S (E.P T y)‖ = ‖E.P T y‖ := by
      rw [hCommute y]
      rcases hy with hy | hy
      · rw [hy]
      · rw [hy, map_neg, norm_neg]
    have hZero : E.P T y = 0 := by
      by_contra hn
      have hPos := mul_pos hc (norm_pos_iff.mpr hn)
      have hb := hNorm (E.P T y) (hProjection y)
      rw [hEigenNorm] at hb
      nlinarith only [hPos, hb]
    calc
      ⟪u, y⟫_ℂ = ⟪E.P T u, y⟫_ℂ := by rw [hu]
      _ = ⟪u, E.P T y⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hSymm]
      _ = 0 := by rw [hZero, inner_zero_right]
  let a := T.indicator (f⁻¹)
  have ha : IsBoundedBorel a := by
    refine ⟨hf.1.inv.indicator hT, c⁻¹, fun t => ?_⟩
    change ‖T.indicator (f⁻¹) t‖ ≤ c⁻¹
    by_cases ht : t ∈ T
    · have hLower : c ≤ (f t).re := ht.1
      rw [Set.indicator_of_mem ht, Pi.inv_apply, norm_inv, ← hr t,
        Complex.norm_real, Real.norm_of_nonneg (hc.le.trans hLower)]
      simpa only [one_div] using one_div_le_one_div_of_le hc hLower
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact inv_nonneg.mpr hc.le
  have hInverse : f * a = ind T := by
    funext t
    by_cases ht : t ∈ T
    · have hLower : c ≤ (f t).re := ht.1
      have hn : f t ≠ 0 := by
        intro h
        have hPos := hc.trans_le hLower
        rw [h, Complex.zero_re] at hPos
        exact (lt_irrefl _ hPos)
      simp only [Pi.mul_apply, a, Set.indicator_of_mem ht, Pi.inv_apply,
        mul_inv_cancel₀ hn, ind, Pi.one_apply]
    · simp [a, ind, ht]
  refine ⟨hFix, hDifference, hNorm, hOrth, ?_⟩
  intro u hu
  refine ⟨E.bounded a u, hRange (f⁻¹) ha u, ?_⟩
  rw [boundedMul E hf ha, hInverse, boundedInd E hT, hu]


end QG.Scalar.Measurements.Stations
