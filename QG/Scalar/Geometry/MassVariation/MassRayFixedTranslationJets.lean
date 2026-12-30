import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets

/-! Translations of the fixed physical spatial jets in the Lebesgue and
bounded-continuous norms used by the strong residual. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private fromAxis fromAxis_apply norm_le_lpNorm_top_of_continuous from
  QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private translatedRepresentative_ae from QG.Scalar.Geometry.MassVariation.MassRayMultiplierDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def boundedOfTop {f : Space3 → E} (hc : Continuous f) (hf : MemLp f ∞ volume) :
    Space3 →ᵇ E :=
  BoundedContinuousFunction.mkOfBound ⟨f,hc⟩ (lpNorm f ∞ volume + lpNorm f ∞ volume)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (norm_le_lpNorm_top_of_continuous hc hf x)
        (norm_le_lpNorm_top_of_continuous hc hf y)))

theorem spatialDifferentialWord_translate (f : Space3 → E) (x : Space3) (l : List Axis) :
    spatialDifferentialWord (fun y => f (y+x)) l =
      fun y => spatialDifferentialWord f l (y+x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [spatialDifferentialWord_cons, ih]
    funext y
    simp only [spatialDirection, spatialDifferentialWord_cons, fderiv_comp_add_right]

theorem SpatialJetMemLp.translate {p : ℝ≥0∞} {f : Space3 → E}
    (hf : SpatialJetMemLp p f) (x : Space3) : SpatialJetMemLp p (fun y => f (y+x)) := by
  refine ⟨fun n => (hf.smooth n).comp (contDiff_id.add contDiff_const), fun l => ?_⟩
  rw [spatialDifferentialWord_translate]
  exact (hf.memLp l).comp_measurePreserving (measurePreserving_add_right volume x)

theorem SpatialJetMemLp.word {p : ℝ≥0∞} {f : Space3 → E}
    (hf : SpatialJetMemLp p f) (l : List Axis) : SpatialJetMemLp p (spatialDifferentialWord f l) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.direction i

private def boundedTranslate (x : Space3) (F : Space3 →ᵇ E) : Space3 →ᵇ E :=
  F.compContinuous ⟨fun y => y+x, continuous_id.add continuous_const⟩

private def boundedDerivative : (Space3 →ᵇ (Space3 →L[ℝ] E)) →L[ℝ]
    (Space3 →L[ℝ] (Space3 →ᵇ E)) :=
  fromAxis ∘L ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.apply ℝ E (axis i)).compLeftContinuousBounded Space3

private theorem boundedDerivative_apply (U : Space3 →ᵇ (Space3 →L[ℝ] E)) (h y : Space3) :
    boundedDerivative U h y = U y h := by
  have he : (BoundedContinuousFunction.evalCLM ℝ y).comp (boundedDerivative U) = U y := by
    apply ContinuousLinearMap.ext_on (s := Set.range axis)
    · rw [show Submodule.span ℝ (Set.range axis) = ⊤ by
        rw [Submodule.eq_top_iff']
        intro w
        rw [← axis_sum w]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)]
      exact dense_univ
    · rintro _ ⟨i,rfl⟩
      simp [boundedDerivative, fromAxis, axis, PiLp.single_apply]
  exact DFunLike.congr_fun he h

variable [CompleteSpace E]

private theorem contDiff_boundedTranslate {f : Space3 → E}
    (hf : SpatialJetMemLp ∞ f) (n : ℕ) :
    ContDiff ℝ n (fun x => boundedTranslate x (boundedOfTop (hf.smooth 0).continuous (hf.memLp []))) := by
  let F := boundedOfTop (hf.smooth 0).continuous (hf.memLp [])
  change ContDiff ℝ n (fun x => boundedTranslate x F)
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have hu := Metric.uniformContinuous_iff.mp hf.uniformContinuous
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hfδ⟩ := hu (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun x' hx' => ?_⟩
    rw [dist_eq_norm]
    refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_).trans_lt
      (half_lt_self hε)
    change ‖f (y+x') - f (y+x)‖ ≤ ε/2
    rw [← dist_eq_norm]
    exact (hfδ (by simpa only [dist_add_left] using hx')).le
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hD := hf.fderiv
    let U := boundedOfTop (hD.smooth 0).continuous (hD.memLp [])
    let P := (hf.memLp []).toLp f
    let Q := (hD.memLp []).toLp (fderiv ℝ f)
    have hP : ⇑P =ᵐ[volume] f := (hf.memLp []).coeFn_toLp
    have hQ : ⇑Q =ᵐ[volume] fderiv ℝ f := (hD.memLp []).coeFn_toLp
    have hL₂ (x : Space3) := hasFDerivAt_multiplierTranslate P Q hP hQ
      (fun y => ((hf.smooth 1).differentiable one_ne_zero y).hasFDerivAt)
      (hD.smooth 0).continuous x (hD.contDiff_translate Q hQ 0).continuous.continuousAt
    have hd (x : Space3) : HasFDerivAt (fun x => boundedTranslate x F)
        (boundedDerivative (boundedTranslate x U)) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      have hsmall := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hL₂ x))
      rw [Asymptotics.isLittleO_iff] at hsmall
      intro ε hε
      filter_upwards [hsmall hε] with h hh
      let L := multiplierTranslate (x+h) P - multiplierTranslate x P -
        multiplierDerivative (multiplierTranslate x Q) h
      let B := boundedTranslate (x+h) F - boundedTranslate x F -
        boundedDerivative (boundedTranslate x U) h
      change ‖L‖ ≤ ε * ‖h‖ at hh
      change ‖B‖ ≤ ε * ‖h‖
      have hBL : ⇑L =ᵐ[volume] ⇑B := by
        filter_upwards [Lp.coeFn_sub (multiplierTranslate (x+h) P - multiplierTranslate x P)
            (multiplierDerivative (multiplierTranslate x Q) h),
          Lp.coeFn_sub (multiplierTranslate (x+h) P) (multiplierTranslate x P),
          translatedRepresentative_ae hP (x+h), translatedRepresentative_ae hP x,
          multiplierDerivative_ae (multiplierTranslate x Q) h, translatedRepresentative_ae hQ x]
          with y h₁ h₂ h₃ h₄ h₅ h₆
        simp only [L, h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, h₆, B,
          BoundedContinuousFunction.sub_apply, boundedDerivative_apply]
        rfl
      have hLp : MemLp (⇑B) ∞ volume := (Lp.memLp L).ae_eq hBL
      apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg h))).mpr
      intro y
      refine (norm_le_lpNorm_top_of_continuous B.continuous hLp y).trans ?_
      rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hBL, ← Lp.norm_def]
      exact hh
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => boundedTranslate x F) =
      (fun x => boundedDerivative (boundedTranslate x U)) from funext fun x => (hd x).fderiv]
    exact boundedDerivative.contDiff.comp (ih hD)

/-- The translate of any fixed word has a jointly smooth bounded-continuous
representative in the translation parameter. -/
theorem exists_bounded_translate_word {f : Space3 → E}
    (hf : SpatialJetMemLp ∞ f) (n : ℕ) (l : List Axis) :
    ∃ F : Space3 → (Space3 →ᵇ E), ContDiff ℝ n F ∧
      ∀ x, ⇑(F x) = fun y => spatialDifferentialWord f l (y+x) := by
  let H := hf.word l
  exact ⟨fun x => boundedTranslate x (boundedOfTop (H.smooth 0).continuous (H.memLp [])),
    contDiff_boundedTranslate H n, fun _ => rfl⟩

/-- Positive-order words also have smooth translated Lᵖ representatives if
every positive-order word belongs to Lᵖ. -/
theorem exists_lp_translate_positive_word {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Space3 → E} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (h : ∀ l : List Axis, 0 < l.length → MemLp (spatialDifferentialWord f l) p volume)
    (n : ℕ) (l : List Axis) (hl : 0 < l.length) :
    ∃ F : Space3 → Lp E p (volume : Measure Space3), ContDiff ℝ n F ∧
      ∀ x, ⇑(F x) =ᵐ[volume] fun y => spatialDifferentialWord f l (y+x) := by
  have H : SpatialJetMemLp p (spatialDifferentialWord f l) := by
    refine ⟨spatialDifferentialWord_smooth hf l, fun k => ?_⟩
    rw [show spatialDifferentialWord (spatialDifferentialWord f l) k =
      spatialDifferentialWord f (k ++ l) by simp only [spatialDifferentialWord, List.foldr_append]]
    exact h _ (by simp only [List.length_append]; omega)
  let P := (h l hl).toLp (spatialDifferentialWord f l)
  have hP : ⇑P =ᵐ[volume] spatialDifferentialWord f l := (h l hl).coeFn_toLp
  exact ⟨fun x => multiplierTranslate x P, H.contDiff_translate P hP n, translatedRepresentative_ae hP⟩

end QG.Scalar.Geometry.Dirichlet
