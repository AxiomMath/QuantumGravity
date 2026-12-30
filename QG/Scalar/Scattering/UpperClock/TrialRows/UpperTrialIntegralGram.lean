import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalTripleGram

/-! Bochner expansion of the labelled removal Gram, retaining the
original measures in the input and output fibres. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Pair two bounded removal kernels with common finite-measure output
support. The two input measures are unchanged in their Gram form. -/
theorem trialIntegralGram_pairing {A B : Y × X → ℂ}
    (hA : Measurable A) (hB : Measurable B) {C D : ℝ} (hC : 0 ≤ C)
    (hAC : ∀ z, ‖A z‖ ≤ C) (hBD : ∀ z, ‖B z‖ ≤ D)
    {T : Set Y} (hT : MeasurableSet T) (hν : ν T < ⊤)
    (hS : ∀ p ∉ T, ∀ k, A (p,k) = 0)
    {v u : X → ℂ} (hvm : Measurable v) (hum : Measurable u)
    (hv : Integrable v μ) (hu : Integrable u μ) :
    let G := fun z : X × X =>
      conj (v z.1) * (∫ p, conj (A (p,z.1)) * B (p,z.2) ∂ν) * u z.2
    let T := fun p => conj (∫ k, A (p,k) * v k ∂μ) * (∫ l, B (p,l) * u l ∂μ)
    Integrable G (μ.prod μ) ∧ Integrable T ν ∧
      (∫ p, T p ∂ν) =
        ∫ z, G z ∂μ.prod μ := by
  intro G Q
  let F (z : Y × (X × X)) :=
    conj (A (z.1,z.2.1) * v z.2.1) * (B (z.1,z.2.2) * u z.2.2)
  have hm : Measurable F :=
    (Complex.continuous_conj.measurable.comp
      ((hA.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hvm.comp measurable_snd.fst))).mul
      ((hB.comp (measurable_fst.prodMk measurable_snd.snd)).mul
        (hum.comp measurable_snd.snd))
  have hF : Integrable F (ν.prod (μ.prod μ)) := by
    let G := T.indicator (fun _ : Y => C*D)
    have hG : Integrable G ν := by
      apply (integrable_indicator_iff hT).mpr
      let : IsFiniteMeasure (ν.restrict T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact integrable_const _
    apply (hG.mul_prod (hv.norm.mul_prod hu.norm)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖F z‖ ≤ G z.1 * (‖v z.2.1‖ * ‖u z.2.2‖)
    by_cases hz : z.1 ∈ T
    · rw [show G z.1 = C*D from indicator_of_mem hz _]
      simp only [F, Complex.norm_conj, norm_mul]
      calc
        _ ≤ (C * ‖v z.2.1‖) * (D * ‖u z.2.2‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hAC _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hBD _) (norm_nonneg _))
            (by positivity) (by positivity)
        _ = _ := by ring
    · simp [F, hS z.1 hz, G, hz]
  have he (z : X × X) : (∫ p, F (p,z) ∂ν) = G z := by
    unfold G
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      simp only [F, map_mul]
      ring
  have hT : ∀ᵐ p ∂ν, (∫ z, F (p,z) ∂μ.prod μ) = Q p := by
    filter_upwards [hF.prod_right_ae] with p hp
    rw [integral_prod _ hp]
    simp only [F, Q, integral_const_mul]
    rw [← integral_conj, integral_mul_const]
  refine ⟨hF.swap.integral_prod_left.congr (Eventually.of_forall he),
    hF.integral_prod_left.congr hT, ?_⟩
  calc
    _ = ∫ p, (∫ z, F (p,z) ∂μ.prod μ) ∂ν := integral_congr_ae (EventuallyEq.symm hT)
    _ = ∫ z, (∫ p, F (p,z) ∂ν) ∂μ.prod μ :=
      (integral_prod F hF).symm.trans (integral_prod_symm F hF)
    _ = _ := integral_congr_ae (Eventually.of_forall he)

end QG.Scalar.Scattering
