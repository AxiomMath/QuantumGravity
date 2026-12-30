import QG.Scalar.Scattering.Transport.FieldRadialDenseCore
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! From convergence on regular radial intervals to strong convergence. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private fieldConvergenceSpace fieldConvergenceSpace_closed fieldRegularTests_eq_top
  from QG.Scalar.Scattering.Transport.FieldRadialDenseCore

private def fieldRadialOperator (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : ℝ → ℝ} (hm : Measurable E) (t : ℝ) : RadialScalarL2 →L[ℂ] RadialScalarL2 :=
  let U := trialPhaseIsometry (volume : Measure ℝ) (hm.const_mul (-t))
  (U.symm : RadialScalarL2 →L[ℂ] RadialScalarL2).comp (T.comp (U : RadialScalarL2 →L[ℂ] RadialScalarL2))

private theorem fieldRadialOperator_norm_le (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : ℝ → ℝ} (hm : Measurable E) (t : ℝ) : ‖fieldRadialOperator T hm t‖₊ ≤ ‖T‖₊ := by
  change ‖fieldRadialOperator T hm t‖ ≤ ‖T‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  let U := trialPhaseIsometry (volume : Measure ℝ) (hm.const_mul (-t))
  change ‖U.symm (T (U u))‖ ≤ ‖T‖ * ‖u‖
  rw [U.symm.norm_map, ← U.norm_map u]
  exact T.le_opNorm (U u)

private theorem fieldRadialOperator_const (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : ℝ → ℝ} (hm : Measurable E) (hc : ∀ x, E x = E 0) (t : ℝ) (u : RadialScalarL2) :
    fieldRadialOperator T hm t u = T u := by
  let U := trialPhaseIsometry (volume : Measure ℝ) (hm.const_mul (-t))
  have hU (v : RadialScalarL2) : U v = cis (-(t : ℝ) * E 0) • v := by
    apply Lp.ext
    filter_upwards [trialPhaseIsometry_ae _ (hm.const_mul (-t)) v,
      Lp.coeFn_smul (cis (-t * E 0)) v] with x hx hsmul
    change U v x = (cis (-t * E 0) • v) x
    rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hc x]
  change U.symm (T (U u)) = T u
  apply U.injective
  rw [U.apply_symm_apply, hU u, hU (T u), map_smul]

/-- For an analytic radial phase it suffices to verify convergence on
smooth tests supported in intervals where the derivative stays nonzero. -/
theorem fieldRadialDense (T : RadialScalarL2 →L[ℂ] RadialScalarL2) {E : ℝ → ℝ}
    (hE : AnalyticOnNhd ℝ E Set.univ) (out : Bool)
    (hloc : ∀ {a b : ℝ}, a < b → (∀ y ∈ Set.Icc a b, deriv E y ≠ 0) →
      ∀ (u : RadialScalarL2) {f : ℝ → ℂ}, ContDiff ℝ ∞ f → (∀ y ∉ Set.Ioo a b, f y = 0) →
        ((u : ℝ → ℂ) =ᵐ[volume] f) →
        ∃ v, Tendsto (fun t : ℝ =>
          let U := trialPhaseIsometry (volume : Measure ℝ) (hE.continuous.measurable.const_mul (-t))
          U.symm (T (U u))) (times out) (𝓝 v))
    (u : RadialScalarL2) :
    ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ) (hE.continuous.measurable.const_mul (-t))
      U.symm (T (U u))) (times out) (𝓝 v) := by
  let A := fieldRadialOperator T hE.continuous.measurable
  change ∃ v, Tendsto (fun t => A t u) (times out) (𝓝 v)
  by_cases hc : ∀ x, E x = E 0
  · exact ⟨T u, tendsto_const_nhds.congr fun t =>
      (fieldRadialOperator_const T hE.continuous.measurable hc t u).symm⟩
  · have : (times out).NeBot := by
      cases out
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    let K := fieldConvergenceSpace A (times out)
    have hK : IsClosed (K : Set RadialScalarL2) :=
      fieldConvergenceSpace_closed A (times out) ‖T‖₊
        (fieldRadialOperator_norm_le T hE.continuous.measurable)
    have htop : K = ⊤ :=
      fieldRegularTests_eq_top K hK hE.deriv.continuous
        (fieldAnalytic_deriv_ae_ne_zero hE (not_forall.mp hc)) (fun hab hd v _ hf hs hfa =>
          hloc hab hd v hf hs hfa)
    have hu : u ∈ K := htop.symm ▸ Submodule.mem_top
    exact hu

end QG.Scalar.Scattering
