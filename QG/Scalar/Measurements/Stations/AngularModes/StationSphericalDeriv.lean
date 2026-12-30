import QG.ScalarModel.Causal

/-! Differentiation commutes with the simultaneous rotation of the two spacetime legs. -/

noncomputable section

open Filter QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

private theorem stationMetricPair_unit (A : Tensor) (i j : Index) :
    metricPair A (unit4 i) (unit4 j) = A i j := by
  have hCoord (k l : Index) : at4 (unit4 l) k = if k = l then 1 else 0 := by
    refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
    all_goals simp [at4, unit4, axis, PiLp.single_apply, eq_comm]
  simp [metricPair, hCoord, mul_ite]

private def stationMetricPairLinear (v w : Four) : Tensor →ₗ[ℝ] ℝ where
  toFun A := metricPair A v w
  map_add' A B := by
    simp only [metricPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [metricPair, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

private def stationMetricPairEntries (U : Space3 ≃ₗᵢ[ℝ] Space3) : Tensor →L[ℝ] Tensor :=
  ((Matrix.ofLinearEquiv ℝ).toLinearMap.comp (LinearMap.pi fun i : Index =>
    LinearMap.pi fun j : Index => stationMetricPairLinear
      ((unit4 i).1,U (unit4 i).2) ((unit4 j).1,U (unit4 j).2))).toContinuousLinearMap

private theorem stationMetricPairEntries_eventuallyEq (U : Space3 ≃ₗᵢ[ℝ] Space3) (f g : ℝ → Tensor)
    (h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ v w : Four,
      metricPair (g a) (v.1,U v.2) (w.1,U w.2) = metricPair (f a) v w) :
    stationMetricPairEntries U ∘ g =ᶠ[𝓝 0] f := by
  filter_upwards [h] with a ha
  ext i j
  change metricPair (g a) ((unit4 i).1,U (unit4 i).2) ((unit4 j).1,U (unit4 j).2) = f a i j
  rw [ha, stationMetricPair_unit]

theorem stationSpherical_deriv (U : Space3 ≃ₗᵢ[ℝ] Space3) (f g : ℝ → Tensor)
    (h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ v w : ScalarModel.Four,
      ScalarModel.metricPair (g a) (v.1,U v.2) (w.1,U w.2) = ScalarModel.metricPair (f a) v w) :
    ∀ v w : ScalarModel.Four, ScalarModel.metricPair (deriv g 0) (v.1,U v.2) (w.1,U w.2) =
      ScalarModel.metricPair (deriv f 0) v w := by
  intro v w
  by_cases hg : DifferentiableAt ℝ g 0
  · have hf : DifferentiableAt ℝ f 0 :=
      ((stationMetricPairEntries U).differentiableAt.comp 0 hg).congr_of_eventuallyEq
        (stationMetricPairEntries_eventuallyEq U f g h).symm
    let L := (stationMetricPairLinear (v.1,U v.2) (w.1,U w.2)).toContinuousLinearMap
    let M := (stationMetricPairLinear v w).toContinuousLinearMap
    have he : L ∘ g =ᶠ[𝓝 0] M ∘ f := h.mono fun _ ha => ha v w
    exact ((L.hasFDerivAt.comp_hasDerivAt 0 hg.hasDerivAt).deriv.symm.trans he.deriv_eq).trans
      (M.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).deriv
  · have hSwap : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ v w : Four,
        metricPair (f a) (v.1,U.symm v.2) (w.1,U.symm w.2) = metricPair (g a) v w := by
      filter_upwards [h] with a ha v w
      simpa only [U.apply_symm_apply, Prod.mk.eta] using
        (ha (v.1,U.symm v.2) (w.1,U.symm w.2)).symm
    have hf : ¬DifferentiableAt ℝ f 0 := fun hf => hg <|
      ((stationMetricPairEntries U.symm).differentiableAt.comp 0 hf).congr_of_eventuallyEq
        (stationMetricPairEntries_eventuallyEq U.symm g f hSwap).symm
    simp only [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hf,
      metricPair, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

end QG.Scalar.Measurements.Stations
