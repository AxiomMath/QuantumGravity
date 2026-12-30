import QG.Scalar.Scattering.Delay.DelayPairPosition
import QG.Scalar.Scattering.PhaseSpace.Timelike

/-! The free phase on a spatial trial fibre has an absolutely integrable
oscillatory limit. Resolving the last leg against the first fixes the
spatial total and permits arbitrary other incoming legs and spectators. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- At every fixed total momentum, the exceptional Cartesian first momenta
for a pair are null. This includes total momentum zero. -/
theorem delayCartesianPair_ae_timelike_at (P : Space3) :
    ∀ᵐ q : Space3 ∂volume, delayCartesianPair P q ∈ pairTimelike := by
  have he (q : Space3) : delayCartesianPair P q ∈ pairTimelike ↔
      ‖P‖ < ‖q‖ + ‖P - q‖ := by
    simp only [pairTimelike, mem_ofPred_eq, total, Fin.sum_univ_two, delayCartesianPair,
      Matrix.cons_val_zero, Matrix.cons_val_one, nullVec, Prod.fst_add, Prod.snd_add,
      add_sub_cancel]
  by_cases hP : P = 0
  · have hq : ∀ᵐ q : Space3 ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      change volume ({0} : Set Space3) = 0
      exact measure_singleton (0 : Space3)
    filter_upwards [hq] with q hq
    rw [he, hP, norm_zero, zero_sub, norm_neg]
    exact add_pos (norm_pos_iff.mpr hq) (norm_pos_iff.mpr hq)
  · let S := Submodule.span ℝ ({P} : Set Space3)
    have hproper : S ≠ ⊤ := by
      intro h
      have hdim : Module.finrank ℝ S = 1 := finrank_span_singleton hP
      rw [h, finrank_top] at hdim
      simp [Space3] at hdim
    have hq : ∀ᵐ q : Space3 ∂volume, q ∉ S := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_submodule (volume : Measure Space3) S hproper
    filter_upwards [hq] with q hq
    rw [he]
    have hadd : q + (P - q) = P := add_sub_cancel q P
    have htri := norm_add_le q (P-q)
    rw [hadd] at htri
    refine lt_of_le_of_ne htri fun h => hq ?_
    have h' : ‖q + (P-q)‖ = ‖q‖ + ‖P-q‖ := by rwa [hadd]
    have hsmul := (norm_add_eq_iff_real.mp h')
    have heq : ‖P‖ • q = ‖q‖ • P := by
      rw [h, add_smul, hsmul, ← smul_add, hadd]
    have hex := congrArg (fun z : Space3 => ‖P‖⁻¹ • z) heq
    simp only [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP), one_smul] at hex
    exact Submodule.mem_span_singleton.mpr ⟨_, hex.symm⟩

/-- Riemann–Lebesgue decay for any integrable amplitude at fixed
Cartesian pair total. The free phase uses the exact pair energy. -/
theorem tendsto_cartesianPair_oscillation (ϑ : Cutoff) (P : Space3)
    {f : Space3 → ℂ} (hm : Measurable f) (hi : Integrable f) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * (‖q‖ + ‖P - q‖))) * f q)
      (cocompact ℝ) (𝓝 0) := by
  let F : Space3 × Space3 → ℂ := f ∘ Prod.snd
  have hF : Measurable F := hm.comp measurable_snd
  have hP := delayCartesianPair_ae_timelike_at P
  refine (relativePairPosition_tendsto ϑ P
    (delayPartialPosition_eq_radial ϑ hF 0 P 0 hP hi).1 0).congr ?_
  intro t
  rw [← (delayPartialPosition_eq_radial ϑ hF t P 0 hP hi).2]
  simp only [delayPartialPosition, F, Function.comp_apply, inner_zero_right, mul_zero,
    show cis 0 = 1 by simp [cis], one_mul]

private theorem fibrePhase_measurable {X : Type*} [MeasurableSpace X] {e : X → ℝ}
    (he : Measurable e) : Measurable (fun x => cis (e x)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp he))

private theorem fibrePhase_norm (e : ℝ) : ‖cis e‖ = 1 := Complex.norm_exp_I_mul_ofReal e

/-- Extra incoming momenta contribute their own signed free energy.
Absolute integrability over the incoming product suffices for the
fixed-total oscillatory integral to vanish at both ends. -/
theorem tendsto_spatialFibre_oscillation (ϑ : Cutoff) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {P : X → Space3} (hP : Measurable P)
    {ω : X → ℝ} (hω : Measurable ω) {f : X × Space3 → ℂ}
    (hm : Measurable f) (hi : Integrable f (μ.prod volume)) :
    Tendsto (fun t : ℝ =>
      ∫ z, cis (-(t * (ω z.1 + (‖z.2‖ + ‖P z.1 - z.2‖)))) * f z ∂μ.prod volume)
      (cocompact ℝ) (𝓝 0) := by
  let G (t : ℝ) (z : X × Space3) :=
    cis (-(t * (ω z.1 + (‖z.2‖ + ‖P z.1 - z.2‖)))) * f z
  have hG (t : ℝ) : Measurable (G t) := by
    have hp : Measurable (fun z : X × Space3 => ω z.1 + (‖z.2‖ + ‖P z.1 - z.2‖)) :=
      (hω.comp measurable_fst).add
        (measurable_snd.norm.add (((hP.comp measurable_fst).sub measurable_snd).norm))
    exact (fibrePhase_measurable (hp.const_mul t).neg).mul hm
  have hiG (t : ℝ) : Integrable (G t) (μ.prod volume) := by
    apply hi.norm.mono (hG t).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp only [G, norm_mul, fibrePhase_norm, one_mul, norm_norm, le_refl]
  let B (t : ℝ) (x : X) := ∫ q : Space3, G t (x,q)
  have hBm (t : ℝ) : AEStronglyMeasurable (B t) μ :=
    (hG t).aestronglyMeasurable.integral_prod_right'
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hL : Tendsto (fun t : ℝ => ∫ x, B t x ∂μ) (cocompact ℝ) (𝓝 (∫ _ : X, 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ∫ q : Space3, ‖f (x,q)‖) (Eventually.of_forall hBm)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) hi.integral_norm_prod_left ?_
    · simpa only [B, G, norm_mul, fibrePhase_norm, one_mul] using
        norm_integral_le_integral_norm (fun q : Space3 => G t (x,q))
    · filter_upwards [hi.prod_right_ae] with x hx
      have h := tendsto_cartesianPair_oscillation ϑ (P x)
        (hm.comp (measurable_const.prodMk measurable_id)) hx
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine (tendsto_zero_iff_norm_tendsto_zero.mp h).congr fun t => ?_
      have he (q : Space3) : G t (x,q) =
          cis (-(t * ω x)) * (cis (-(t * (‖q‖ + ‖P x - q‖))) * f (x,q)) := by
        simp only [G, mul_add, neg_add_rev,
          cis, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
        ring
      simp only [B, he, integral_const_mul, norm_mul, fibrePhase_norm, one_mul, Function.comp_apply, id_eq]
  rw [integral_zero] at hL
  exact hL.congr fun t => (integral_prod _ (hiG t)).symm

end QG.Scalar.Scattering
