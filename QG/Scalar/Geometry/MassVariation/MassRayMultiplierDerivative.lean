import QG.Scalar.Geometry.MassVariation.MassRayMultiplierAverage
import QG.Scalar.Geometry.MassVariation.MassRayMultiplierTranslation

/-! Fréchet differentiation of the translation orbit in the actual
Lebesgue multiplier norms. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Evaluate a spatial differential represented in Lᵖ, retaining its
bounded linear dependence on the spatial direction. -/
def multiplierDerivative (U : Lp (Space3 →L[ℝ] E) p (volume : Measure Space3)) :
    Space3 →L[ℝ] Lp E p (volume : Measure Space3) :=
  ((ContinuousLinearMap.apply ℝ E (E := Space3)).compLpL₂ p volume).flip U

theorem multiplierDerivative_ae
    (U : Lp (Space3 →L[ℝ] E) p (volume : Measure Space3)) (h : Space3) :
    ⇑(multiplierDerivative U h) =ᵐ[volume] fun x => U x h :=
  ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.apply ℝ E h) U

private theorem multiplierDerivative_sub_bound
    (U V : Lp (Space3 →L[ℝ] E) p (volume : Measure Space3)) (h : Space3) :
    ‖multiplierDerivative U h - multiplierDerivative V h‖ ≤ ‖U-V‖ * ‖h‖ := by
  let Eₕ : (Space3 →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E h
  have hE : ‖Eₕ‖ ≤ ‖h‖ :=
    ContinuousLinearMap.opNorm_le_bound (f := Eₕ) (norm_nonneg h) fun L =>
      (L.le_opNorm h).trans_eq (mul_comm _ _)
  change ‖Eₕ.compLpL p volume U - Eₕ.compLpL p volume V‖ ≤ _
  rw [← map_sub, mul_comm]
  exact ((Eₕ.compLpL p volume).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((Eₕ.norm_compLpL_le (p := p) (μ := volume)).trans hE)
      (norm_nonneg _))

omit [Fact (1 ≤ p)] in
private theorem translatedRepresentative_ae
    {G : Type*} [NormedAddCommGroup G] {U : Lp G p (volume : Measure Space3)}
    {u : Space3 → G} (hu : ⇑U =ᵐ[volume] u) (x : Space3) :
    ⇑(multiplierTranslate x U) =ᵐ[volume] fun y => u (y+x) :=
  (multiplierTranslate_ae x U).trans
    (hu.comp_tendsto (measurePreserving_add_right volume x).quasiMeasurePreserving.tendsto_ae)

variable [CompleteSpace E]

private theorem integral_multiplierRemainder
    {f : Space3 → E} {D : Space3 → Space3 →L[ℝ] E}
    (hf : ∀ x, HasFDerivAt f (D x) x) (hD : Continuous D)
    (x y h : Space3) :
    (∫ s in Icc (0 : ℝ) 1, (D (y+(x+s • h)) - D (y+x)) h) =
      f (y+(x+h)) - f (y+x) - D (y+x) h := by
  let g (s : ℝ) := f (y+(x+s • h)) - s • D (y+x) h
  let G (s : ℝ) := (D (y+(x+s • h)) - D (y+x)) h
  have hg (s : ℝ) : HasDerivAt g (G s) s := by
    have hline : HasDerivAt (fun s : ℝ => y+(x+s • h)) h s :=
      by simpa only [one_smul] using (((hasDerivAt_id' s).smul_const h).const_add x).const_add y
    have hd := (hf (y+(x+s • h))).comp_hasDerivAt_of_eq s hline rfl
    change HasDerivAt ((fun t : ℝ => f (y+(x+t • h))) - fun t => t • D (y+x) h) (G s) s
    simpa only [G, sub_apply, Function.comp_def, one_smul] using
      hd.sub ((hasDerivAt_id' s).smul_const (D (y+x) h))
  have hGc : Continuous G := by
    dsimp only [G]
    exact ((hD.comp (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)))).sub
      continuous_const).clm_apply continuous_const
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) (hGc.intervalIntegrable _ _)]
  simp only [g, one_smul, zero_smul, add_zero, sub_zero]
  abel

/-- If the translated differential is continuous in Lᵖ, its pointwise
action on directions gives the Fréchet derivative of translation in Lᵖ.
The theorem includes p = ∞ and uses only one spatial derivative. -/
theorem hasFDerivAt_multiplierTranslate (F : Lp E p (volume : Measure Space3))
    (U : Lp (Space3 →L[ℝ] E) p (volume : Measure Space3))
    {f : Space3 → E} {D : Space3 → Space3 →L[ℝ] E}
    (hf : ⇑F =ᵐ[volume] f) (hU : ⇑U =ᵐ[volume] D)
    (hd : ∀ x, HasFDerivAt f (D x) x) (hD : Continuous D) (x : Space3)
    (hcont : ContinuousAt (fun s => multiplierTranslate s U) x) :
    HasFDerivAt (fun s => multiplierTranslate s F) (multiplierDerivative (multiplierTranslate x U)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Space3) hδ] with h hh
  have hn : ‖h‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  let G (s : ℝ) (y : Space3) := (D (y+(x+s • h)) - D (y+x)) h
  have hG : Continuous (fun p : ℝ × Space3 => G p.1 p.2) := by
    dsimp only [G]
    exact ((hD.comp (continuous_snd.add (continuous_const.add (continuous_fst.smul continuous_const)))).sub
      (hD.comp (continuous_snd.add continuous_const))).clm_apply continuous_const
  have hG_ae (s : ℝ) :
      ⇑(multiplierDerivative (multiplierTranslate (x+s • h) U) h -
        multiplierDerivative (multiplierTranslate x U) h) =ᵐ[volume] G s := by
    filter_upwards [Lp.coeFn_sub (multiplierDerivative (multiplierTranslate (x+s • h) U) h)
      (multiplierDerivative (multiplierTranslate x U) h),
      multiplierDerivative_ae (multiplierTranslate (x+s • h) U) h,
      multiplierDerivative_ae (multiplierTranslate x U) h,
      translatedRepresentative_ae hU (x+s • h), translatedRepresentative_ae hU x]
      with y h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, G, sub_apply]
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : eLpNorm (G s) p volume ≤ ENNReal.ofReal (ε * ‖h‖) := by
    have hsδ : dist (x+s • h) x < δ := by
      rw [dist_eq_norm, add_comm x, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt hn
    have hb := multiplierDerivative_sub_bound (multiplierTranslate (x+s • h) U)
      (multiplierTranslate x U) h
    rw [← eLpNorm_congr_ae (hG_ae s), ← Lp.enorm_def]
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal
      (hb.trans (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using (hball hsδ).le) (norm_nonneg h)))
  have hm : eLpNorm (fun y => ∫ s in Icc (0 : ℝ) 1, G s y) p volume ≤ ENNReal.ofReal (ε * ‖h‖) := by
    by_cases hp : p = (∞ : ℝ≥0∞)
    · subst p
      exact eLpNorm_unitInterval_average_top_le G hG (mul_nonneg hε.le (norm_nonneg h)) hbound
    · exact eLpNorm_unitInterval_average_le G hG Fact.out hp hbound
  let R := multiplierTranslate (x+h) F - multiplierTranslate x F -
      multiplierDerivative (multiplierTranslate x U) h
  have hR : ⇑R =ᵐ[volume] fun y => ∫ s in Icc (0 : ℝ) 1, G s y := by
    filter_upwards [Lp.coeFn_sub (multiplierTranslate (x+h) F - multiplierTranslate x F)
      (multiplierDerivative (multiplierTranslate x U) h),
      Lp.coeFn_sub (multiplierTranslate (x+h) F) (multiplierTranslate x F),
      translatedRepresentative_ae hf (x+h), translatedRepresentative_ae hf x,
      multiplierDerivative_ae (multiplierTranslate x U) h, translatedRepresentative_ae hU x]
      with y h₁ h₂ h₃ h₄ h₅ h₆
    change (multiplierTranslate (x+h) F - multiplierTranslate x F -
      multiplierDerivative (multiplierTranslate x U) h) y = _
    simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, h₆, G, integral_multiplierRemainder hd hD]
  have he : ‖R‖ₑ ≤ ENNReal.ofReal (ε * ‖h‖) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hR]
    exact hm
  change ‖R‖ ≤ ε * ‖h‖
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le (norm_nonneg h)), ofReal_norm]
  exact he

/-- Each additional order of smooth spatial translation follows from
the corresponding order for the translated spatial differential. -/
theorem contDiff_succ_multiplierTranslate (F : Lp E p (volume : Measure Space3))
    (U : Lp (Space3 →L[ℝ] E) p (volume : Measure Space3))
    {f : Space3 → E} {D : Space3 → Space3 →L[ℝ] E}
    (hf : ⇑F =ᵐ[volume] f) (hU : ⇑U =ᵐ[volume] D)
    (hd : ∀ x, HasFDerivAt f (D x) x) (hD : Continuous D) (n : ℕ)
    (hUorbit : ContDiff ℝ n (fun s => multiplierTranslate s U)) :
    ContDiff ℝ (n+1 : ℕ) (fun s => multiplierTranslate s F) := by
  have hdF (x : Space3) := hasFDerivAt_multiplierTranslate F U hf hU hd hD x hUorbit.continuous.continuousAt
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hdF x).differentiableAt, by simp, ?_⟩
  have hF' : fderiv ℝ (fun s => multiplierTranslate s F) =
      fun s => multiplierDerivative (multiplierTranslate s U) := funext fun s => (hdF s).fderiv
  rw [hF']
  exact (((ContinuousLinearMap.apply ℝ E (E := Space3)).compLpL₂ p volume).flip).contDiff.comp hUorbit

end QG.Scalar.Geometry.Dirichlet
