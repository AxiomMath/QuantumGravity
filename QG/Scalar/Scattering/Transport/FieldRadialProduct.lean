import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! Strong convergence of lifted radial conjugates from almost-everywhere fibre limits. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private radialBochner_norm_sq from QG.Scalar.Scattering.Radial.RadialProductFree

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem fieldRadialPhase_section {φ : X × ℝ → ℝ} (hφ : Measurable φ)
    (f : RadialProductL2 μ) :
    ∀ᵐ x ∂μ, radialSection (trialPhaseIsometry (μ.prod volume) hφ f) x =
      trialPhaseIsometry (volume : Measure ℝ)
        (hφ.comp (measurable_prodMk_left (x := x))) (radialSection f x) := by
  filter_upwards [ae_radialSection_coe (Lp.memLp (trialPhaseIsometry (μ.prod volume) hφ f)),
    ae_radialSection_coe (Lp.memLp f),
    Measure.ae_ae_eq_curry_of_prod (trialPhaseIsometry_ae (μ.prod volume) hφ f)]
    with x hout hin hprod
  apply Lp.ext
  filter_upwards [hout, hin, hprod, trialPhaseIsometry_ae (volume : Measure ℝ)
    (hφ.comp (measurable_prodMk_left (x := x))) (radialSection f x)]
    with y hout' hin' hprod' hfibre
  rw [hout', hfibre, hin']
  exact hprod'

private theorem fieldRadialPhaseInverse_section {φ : X × ℝ → ℝ} (hφ : Measurable φ)
    (f : RadialProductL2 μ) :
    ∀ᵐ x ∂μ, radialSection ((trialPhaseIsometry (μ.prod volume) hφ).symm f) x =
      (trialPhaseIsometry (volume : Measure ℝ)
        (hφ.comp (measurable_prodMk_left (x := x)))).symm (radialSection f x) :=
  fieldRadialPhase_section hφ.neg f

private def fieldRadialProductConjugate (μ : Measure X)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) {E : X × ℝ → ℝ} (hE : Measurable E)
    (f : RadialProductL2 μ) (t : ℝ) : RadialProductL2 μ :=
  let U := trialPhaseIsometry (μ.prod (volume : Measure ℝ)) (hE.const_mul (-t))
  U.symm (radialProductOperator μ T (U f))

private def fieldRadialFibreConjugate (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : X × ℝ → ℝ} (hE : Measurable E) (x : X) (u : RadialScalarL2)
    (t : ℝ) : RadialScalarL2 :=
  let U := trialPhaseIsometry (volume : Measure ℝ)
    ((hE.comp (measurable_prodMk_left (x := x))).const_mul (-t))
  U.symm (T (U u))

private theorem fieldRadialProductConjugate_section (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : X × ℝ → ℝ} (hE : Measurable E) (f : RadialProductL2 μ) (t : ℝ) :
    ∀ᵐ x ∂μ, radialSection (fieldRadialProductConjugate μ T hE f t) x =
      fieldRadialFibreConjugate T hE x (radialSection f x) t := by
  let U := trialPhaseIsometry (μ.prod (volume : Measure ℝ)) (hE.const_mul (-t))
  filter_upwards [fieldRadialPhaseInverse_section (hE.const_mul (-t))
      (radialProductOperator μ T (U f)), ae_radialProductOperator_section T (U f),
    fieldRadialPhase_section (hE.const_mul (-t)) f] with x hout hT hin
  unfold fieldRadialProductConjugate fieldRadialFibreConjugate
  rw [hout, hT, hin]

private theorem fieldRadialFibreConjugate_norm_le
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) {E : X × ℝ → ℝ} (hE : Measurable E)
    (x : X) (u : RadialScalarL2) (t : ℝ) :
    ‖fieldRadialFibreConjugate T hE x u t‖ ≤ ‖T‖ * ‖u‖ := by
  let U := trialPhaseIsometry (volume : Measure ℝ)
    ((hE.comp (measurable_prodMk_left (x := x))).const_mul (-t))
  change ‖U.symm (T (U u))‖ ≤ ‖T‖ * ‖u‖
  rw [U.symm.norm_map, ← U.norm_map u]
  exact T.le_opNorm (U u)

private theorem fieldRadialProductConjugate_difference_tendsto
    (μ : Measure X) (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : X × ℝ → ℝ} (hE : Measurable E) {l : Filter ℝ} [l.IsCountablyGenerated]
    (h : ∀ᵐ x ∂μ, ∀ u : RadialScalarL2, ∃ v,
      Tendsto (fieldRadialFibreConjugate T hE x u) l (𝓝 v))
    (f : RadialProductL2 μ) :
    Tendsto (fun p : ℝ × ℝ => ‖fieldRadialProductConjugate μ T hE f p.1 -
      fieldRadialProductConjugate μ T hE f p.2‖) (l ×ˢ l) (𝓝 0) := by
  let A := fieldRadialProductConjugate μ T hE f
  let H := radialFubini μ f
  let G (p : ℝ × ℝ) := radialFubini μ (A p.1 - A p.2)
  have hsection (p : ℝ × ℝ) : ∀ᵐ x ∂μ,
      G p x = fieldRadialFibreConjugate T hE x (H x) p.1 -
        fieldRadialFibreConjugate T hE x (H x) p.2 := by
    have hG : G p = radialFubini μ (A p.1) - radialFubini μ (A p.2) :=
      map_sub (radialFubini μ) _ _
    rw [hG]
    filter_upwards [Lp.coeFn_sub (radialFubini μ (A p.1)) (radialFubini μ (A p.2)),
      ae_radialFubini (A p.1), ae_radialFubini (A p.2), ae_radialFubini f,
      fieldRadialProductConjugate_section T hE f p.1,
      fieldRadialProductConjugate_section T hE f p.2] with x hs h₁ h₂ hf ht₁ ht₂
    rw [hs, Pi.sub_apply, h₁, h₂, ht₁, ht₂]
    change _ = fieldRadialFibreConjugate T hE x (radialFubini μ f x) p.1 -
      fieldRadialFibreConjugate T hE x (radialFubini μ f x) p.2
    rw [hf]
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hu₁ := tendsto_fst.comp hu
  have hu₂ := tendsto_snd.comp hu
  have hlimit : ∀ᵐ x ∂μ, Tendsto (fun n => ‖G (u n) x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [h, ae_all_iff.mpr (fun n : ℕ => hsection (u n))] with x hx hs
    obtain ⟨v, hv⟩ := hx (H x)
    have hd := (((hv.comp hu₁).sub (hv.comp hu₂)).norm).pow 2
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      hs] using hd
  have hdom : Integrable (fun x => ((‖T‖ + ‖T‖) * ‖H x‖) ^ 2) μ := by
    simp only [mul_pow]
    exact ((Lp.memLp H).integrable_norm_pow (by norm_num)).const_mul _
  have hbound (n : ℕ) :
      ∀ᵐ x ∂μ, ‖‖G (u n) x‖ ^ 2‖ ≤ ((‖T‖ + ‖T‖) * ‖H x‖) ^ 2 := by
    filter_upwards [hsection (u n)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), hx]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (fieldRadialFibreConjugate_norm_le T hE x (H x) _)
      (fieldRadialFibreConjugate_norm_le T hE x (H x) _))
  have hdct := tendsto_integral_of_dominated_convergence
    (fun x => ((‖T‖ + ‖T‖) * ‖H x‖) ^ 2)
    (fun n => (Lp.aestronglyMeasurable (G (u n))).norm.pow 2) hdom hbound hlimit
  have hsquares : Tendsto (fun n => ‖G (u n)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [radialBochner_norm_sq]
    simpa only [integral_zero, Pi.pow_apply] using hdct
  have hnorm := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsquares
  rw [Real.sqrt_zero] at hnorm
  refine hnorm.congr fun n => ?_
  change Real.sqrt (‖G (u n)‖ ^ 2) = ‖A (u n).1 - A (u n).2‖
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (radialFubini μ).norm_map _

/-- Almost-everywhere strong limits of the scalar conjugates give a strong limit of
the conjugated product operator on every product L² vector. -/
theorem fieldRadialProduct (μ : Measure X) (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {E : X × ℝ → ℝ} (hE : Measurable E) (out : Bool)
    (h : ∀ᵐ x ∂μ, ∀ u : RadialScalarL2, ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ)
        ((hE.comp (measurable_prodMk_left (x := x))).const_mul (-t))
      U.symm (T (U u))) (times out) (𝓝 v))
    (f : RadialProductL2 μ) : ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (μ.prod (volume : Measure ℝ)) (hE.const_mul (-t))
      U.symm (radialProductOperator μ T (U f))) (times out) (𝓝 v) := by
  let _ : (times out).NeBot := by
    cases out <;> dsimp [times] <;> infer_instance
  let _ : (times out).IsCountablyGenerated := by
    cases out <;> dsimp [times] <;> infer_instance
  change ∃ v, Tendsto (fieldRadialProductConjugate μ T hE f) (times out) (𝓝 v)
  rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm] using fieldRadialProductConjugate_difference_tendsto μ T hE h f

end QG.Scalar.Scattering
