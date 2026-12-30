import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCanonicalCarrier
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability and reality of the exact canonical carrier densities. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem transform_family_measurable {f : Periodic} (hf : Continuous (Function.uncurry f)) :
    Measurable (fun p : Space3 × ℝ => transform (f p.2) p.1) := by
  unfold transform
  refine measurable_const.mul (StronglyMeasurable.integral_prod_right (ν := volume) ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  change Measurable (fun p : (Space3 × ℝ) × Space3 => Complex.exp (-Complex.I * ⟪p.1.1,p.2⟫_ℝ) *
    (f p.1.2 p.2 : ℂ))
  exact (by fun_prop : Measurable fun p : (Space3 × ℝ) × Space3 =>
      Complex.exp (-Complex.I * ⟪p.1.1,p.2⟫_ℝ)).mul
    (Complex.continuous_ofReal.measurable.comp (hf.measurable.comp
      (measurable_fst.snd.prodMk measurable_snd)))

theorem carrier_harmonic_measurable {f : Periodic} (hf : Continuous (Function.uncurry f)) (l : ℤ) :
    Measurable (ScalarModel.harmonic f l) := by
  unfold ScalarModel.harmonic
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2*Real.pi by positivity)]
  refine (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))) ?_).measurable.div
    measurable_const
  refine Measurable.stronglyMeasurable ?_
  change Measurable (fun p : Space3 × ℝ => cis (-(l : ℝ)*p.2) * transform (f p.2) p.1)
  have htransform : Measurable (fun p : Space3 × ℝ => transform (f p.2) p.1) :=
    transform_family_measurable hf
  exact (by unfold cis; fun_prop : Measurable fun p : Space3 × ℝ => cis (-(l : ℝ)*p.2)).mul htransform

private theorem transform_conjugate (f : Function3) (k : Space3) :
    transform f (-k) = conj (transform f k) := by
  unfold transform
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, ← Complex.exp_conj,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]

theorem carrier_harmonic_reality (f : Periodic) : ModeConjugateSymmetric (ScalarModel.harmonic f) := by
  intro l
  refine ae_of_all _ fun k => ?_
  unfold ScalarModel.harmonic
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2*Real.pi by positivity)]
  rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change cis (-(↑(-l) : ℝ) * t) * transform (f t) (-k) =
      conj (cis (-(l : ℝ) * t) * transform (f t) k)
    rw [transform_conjugate, map_mul]
    congr 1
    simp only [cis, Int.cast_neg, neg_neg, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_neg, map_neg]
    congr 1
    ring

private theorem continuous_uncurry_modulationD {f : Periodic} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (Q : ℝ) (j : Axis) : Continuous (Function.uncurry (modulationD Q f j)) := by
  let F := Function.uncurry f
  have hD : Continuous (fderiv ℝ F) := hf.continuous_fderiv (by norm_num)
  have he : Function.uncurry (modulationD Q f j) = fun p : ScalarModel.Four =>
      (fderiv ℝ F p) (0, axis j) + (kr j 2 * Q) * (fderiv ℝ F p) (1, 0) := by
    funext p
    have dd : HasFDerivAt F (fderiv ℝ F p) p := (hf.differentiable (by norm_num) p).hasFDerivAt
    have hs : HasFDerivAt (fun x : Space3 => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have ht : HasDerivAt (fun t : ℝ => (t, p.2)) ((1, 0) : ScalarModel.Four) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have ds : HasFDerivAt (f p.1) ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) p.2 :=
      dd.comp (f := fun x : Space3 => (p.1, x)) p.2 hs
    have dt : HasDerivAt (fun t => f t p.2) (fderiv ℝ F p (1, 0)) p.1 :=
      dd.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 ht
    change fderiv ℝ (f p.1) p.2 (axis j) + kr j 2 * Q * deriv (fun a => f a p.2) p.1 = _
    rw [ds.fderiv, dt.deriv]
    rfl
  rw [he]
  exact (hD.clm_apply continuous_const).add ((hD.clm_apply continuous_const).const_mul _)

theorem carrierFreeValues_measurable (c : Constants) (u : CarrierData) :
    ∀ j l, Measurable (carrierFreeValues c u j l) := by
  rintro (⟨i,j⟩ | j) l
  · exact measurable_const.mul (carrier_harmonic_measurable ((u.regular (tt i j)).1.2.1 0).continuous l)
  · exact measurable_const

theorem carrierFreeRates_measurable (c : Constants) (Q : ℝ) (u : CarrierData) :
    ∀ j l, Measurable (carrierFreeRates c Q u j l) := by
  rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩) l
  · exact measurable_const.mul (carrier_harmonic_measurable
      (continuous_uncurry_modulationD ((u.regular (tt i j)).1.2.1 1) Q k) l)
  · exact measurable_const.mul (carrier_harmonic_measurable ((u.regular (tt i j)).2.2.1 0).continuous l)
  · exact carrier_harmonic_measurable ((u.regular sc).2.2.1 0).continuous l
  · exact carrier_harmonic_measurable (continuous_uncurry_modulationD ((u.regular sc).1.2.1 1) Q i) l
  · exact measurable_const
  · exact measurable_const

private theorem modeZero_reality : ModeConjugateSymmetric 0 := by
  intro l
  exact ae_of_all _ fun k => by simp

theorem carrierFreeValues_reality (c : Constants) (u : CarrierData) :
    ∀ j, ModeConjugateSymmetric (carrierFreeValues c u j) := by
  rintro (⟨i,j⟩ | j)
  · exact modeRealScale_reality (carrier_harmonic_reality _) c.kappa
  · exact modeZero_reality

theorem carrierFreeRates_reality (c : Constants) (Q : ℝ) (u : CarrierData) :
    ∀ j, ModeConjugateSymmetric (carrierFreeRates c Q u j) := by
  rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
  · exact modeRealScale_reality (carrier_harmonic_reality _) c.kappa
  · exact modeRealScale_reality (carrier_harmonic_reality _) c.kappa⁻¹
  · exact carrier_harmonic_reality _
  · exact carrier_harmonic_reality _
  · exact modeZero_reality
  · exact modeZero_reality

end QG.Scalar.Geometry.AuxiliaryPrice
