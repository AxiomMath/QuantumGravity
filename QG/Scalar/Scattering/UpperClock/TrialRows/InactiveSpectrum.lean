import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialStrong
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Exact agreement of two spectra on a common reducing projection. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open private onReal onRealBB onRealEstimate boundedAdd boundedSmul
  from QG.Spectral.Continuous
open private bounded_resolvent_identity from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialStrong
open QG.Scalar.Fields (bounded_commutes_of_events)

variable {H : Hilbert}

private def agreeingCalculus (A B : Spectrum H) (Q : Op H) (hQ : IsSelfAdjoint Q)
    (hA : ∀ E, MeasurableSet E → Commute Q (A.P E))
    (hB : ∀ E, MeasurableSet E → Commute Q (B.P E)) :
    StarSubalgebra ℂ C(OnePoint ℝ, ℂ) where
  carrier := {g | A.bounded (onReal g) * Q = B.bounded (onReal g) * Q}
  add_mem' {f g} hf hg := by
    apply ContinuousLinearMap.ext
    intro v
    change A.bounded (onReal f + onReal g) (Q v) = B.bounded (onReal f + onReal g) (Q v)
    rw [boundedAdd A (onRealBB f) (onRealBB g), boundedAdd B (onRealBB f) (onRealBB g)]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun hf v) (DFunLike.congr_fun hg v)
  mul_mem' {f g} hf hg := by
    apply ContinuousLinearMap.ext
    intro v
    change A.bounded (onReal f * onReal g) (Q v) = B.bounded (onReal f * onReal g) (Q v)
    rw [← boundedMul A (onRealBB f) (onRealBB g), ← boundedMul B (onRealBB f) (onRealBB g)]
    rw [show A.bounded (onReal g) (Q v) = B.bounded (onReal g) (Q v) from DFunLike.congr_fun hg v]
    rw [show B.bounded (onReal g) (Q v) = Q (B.bounded (onReal g) v) from
      DFunLike.congr_fun (bounded_commutes_of_events B Q hB (onRealBB g)).symm.eq v]
    exact DFunLike.congr_fun hf (B.bounded (onReal g) v)
  algebraMap_mem' z := by
    have hz : onReal (algebraMap ℂ C(OnePoint ℝ, ℂ) z) = z • (1 : ℝ → ℂ) := by
      ext x
      simp [onReal, Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro v
    change A.bounded (onReal (algebraMap ℂ _ z)) (Q v) = B.bounded (onReal (algebraMap ℂ _ z)) (Q v)
    rw [hz, boundedSmul A z bbOne, boundedSmul B z bbOne, boundedOne, boundedOne]
  star_mem' {f} hf := by
    have he := congrArg star hf
    change star (A.bounded (onReal f) * Q) = star (B.bounded (onReal f) * Q) at he
    rw [star_mul, star_mul, hQ.star_eq] at he
    have hC (S : Spectrum H) : star (S.bounded (onReal f)) = S.bounded (onReal (star f)) :=
      boundedAdj S (onRealBB f)
    rw [hC A,hC B] at he
    exact ((bounded_commutes_of_events A Q hA (onRealBB (star f))).eq).symm.trans
      (he.trans (bounded_commutes_of_events B Q hB (onRealBB (star f))).eq)

private theorem agreeingCalculus_closed (A B : Spectrum H) (Q : Op H) (hQ : IsSelfAdjoint Q)
    (hA : ∀ E, MeasurableSet E → Commute Q (A.P E))
    (hB : ∀ E, MeasurableSet E → Commute Q (B.P E)) :
    IsClosed (agreeingCalculus A B Q hQ hA hB : Set C(OnePoint ℝ, ℂ)) := by
  change IsClosed {f : C(OnePoint ℝ, ℂ) | A.bounded (onReal f) * Q = B.bounded (onReal f) * Q}
  simp_rw [ContinuousLinearMap.ext_iff]
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  have hcont (S : Spectrum H) : Continuous (fun f : C(OnePoint ℝ, ℂ) => S.bounded (onReal f) (Q v)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖Q v‖₊) fun f g => by
      simpa only [coe_nnnorm, mul_comm] using onRealEstimate S f g (Q v)).continuous
  exact isClosed_eq (hcont A) (hcont B)

/-- If two bounded spectral generators agree on a common reducing
projection, all their Borel projections agree on its range. -/
theorem spectralCut_eq_on_reducingProjection (A B : Spectrum H) (T F Q : Op H)
    (hT : A.operator = everywhere T) (hF : B.operator = everywhere F) (hQ : IsStarProjection Q)
    (hA : ∀ E, MeasurableSet E → Commute Q (A.P E))
    (hB : ∀ E, MeasurableSet E → Commute Q (B.P E))
    (he : T * Q = F * Q) {D : Set ℝ} (hD : MeasurableSet D) :
    A.P D * Q = B.P D * Q := by
  have hR : A.bounded (inverseShift id) * Q = B.bounded (inverseShift id) * Q := by
    apply ContinuousLinearMap.ext
    intro v
    have hr := bounded_resolvent_identity A B T F hT hF (Q v)
    have hc := DFunLike.congr_fun (bounded_commutes_of_events B Q hB
      (inverseBB continuous_id)).symm.eq v
    change B.bounded (inverseShift id) (Q v) = Q (B.bounded (inverseShift id) v) at hc
    have hn : (F - T) (B.bounded (inverseShift id) (Q v)) = 0 := by
      rw [hc, sub_apply, sub_eq_zero]
      exact (DFunLike.congr_fun he (B.bounded (inverseShift id) v)).symm
    change A.bounded _ (Q v) - B.bounded _ (Q v) = A.bounded _ _ at hr
    rw [hn, map_zero] at hr
    exact sub_eq_zero.mp hr
  have hcalc (g : C(OnePoint ℝ, ℂ)) :
      A.bounded (onReal g) * Q = B.bounded (onReal g) * Q :=
    compactCalculus_mem_of_resolvent _ (agreeingCalculus_closed A B Q hQ.isSelfAdjoint hA hB)
      (fun f hf => by
        change A.bounded (f ∘ OnePoint.some) * Q = B.bounded (f ∘ OnePoint.some) * Q
        rwa [hf]) g
  have hlaw (v : H.E) : A.law (Q v) = B.law (Q v) := by
    let : IsFiniteMeasure (A.law (Q v)) := A.finite (Q v)
    let : IsFiniteMeasure (B.law (Q v)) := B.finite (Q v)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g : C(OnePoint ℝ, ℂ) := OnePoint.continuousMapMk
      ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ 0
      (by
        change Filter.Tendsto (Complex.ofReal ∘ ⇑f) (Filter.coclosedCompact ℝ) (𝓝 (0 : ℂ))
        rw [Filter.coclosedCompact_eq_cocompact]
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp f.hasCompactSupport.is_zero_at_infty)
    have hh := congrArg (fun w => ⟪Q v,w⟫_ℂ) (DFunLike.congr_fun (hcalc g) v)
    change ⟪Q v,A.bounded (onReal g) (Q v)⟫_ℂ = ⟪Q v,B.bounded (onReal g) (Q v)⟫_ℂ at hh
    rw [boundedDiag A (onRealBB g), boundedDiag B (onRealBB g)] at hh
    have hreal := congrArg Complex.re hh
    change (∫ z, (f z : ℂ) ∂A.law (Q v)).re = (∫ z, (f z : ℂ) ∂B.law (Q v)).re at hreal
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using hreal
  have hdiag : Q * (A.P D * Q) = Q * (B.P D * Q) := by
    apply operatorDiag
    intro v
    change ⟪v,Q (A.P D (Q v))⟫_ℂ = ⟪v,Q (B.P D (Q v))⟫_ℂ
    have hInner (w : H.E) : ⟪v,Q w⟫_ℂ = ⟪Q v,w⟫_ℂ := by
      simpa only [hQ.isSelfAdjoint.adjoint_eq] using Q.adjoint_inner_right v w
    rw [hInner, hInner]
    rw [← boundedInd A hD, ← boundedInd B hD, boundedDiag A (indBB hD), boundedDiag B (indBB hD), hlaw]
  rw [← mul_assoc, (hA D hD).eq, mul_assoc, hQ.isIdempotentElem.eq,
    ← mul_assoc Q (B.P D) Q, (hB D hD).eq, mul_assoc, hQ.isIdempotentElem.eq] at hdiag
  exact hdiag

end QG.Scalar.Scattering
