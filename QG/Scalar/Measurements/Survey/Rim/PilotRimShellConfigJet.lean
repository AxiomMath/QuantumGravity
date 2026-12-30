import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAction
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

/-! The seven terms in the second derivative of the exact quadratic rate density. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Filter
open scoped Topology

open private rateEntry_contDiffAt_coords from QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

private abbrev RimRates := RateIndex → ℝ
private abbrev RimJet := ValueCoordinates × RimRates

private def rimRateForm (c : Constants) (v : ValueCoordinates) (i j : RateIndex) : ℝ :=
  rateEntry c (DensityValues.ofCoords v) i j

private def rimPair (c : Constants) (v : ValueCoordinates) (a b : RimRates) : ℝ :=
  ∑ i, ∑ j, a i * b j * rimRateForm c v i j

private theorem rimRateForm_apply (c : Constants) (H : DensityValues) (D E : DensityRates) :
    rimPair c H.coords D.entry E.entry = densityRatePair c H D E := by
  have hH : DensityValues.ofCoords H.coords = H := by cases H; rfl
  rw [densityRatePair_expand]
  simp only [rimPair, rimRateForm, hH]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem rimRateForm_smooth (c : Constants) {H : ValueCoordinates}
    (hH : 0 < (DensityValues.ofCoords H).metric.det) (n : ℕ) (i j : RateIndex) :
    ContDiffAt ℝ n (fun z => rimRateForm c z i j) H :=
  rateEntry_contDiffAt_coords c i j hH n

private def rimRateDensity (c : Constants) (p : RimJet) : ℝ :=
  rimPair c p.1 p.2 p.2

private def rimMonomial {E R : Type*} (B : E → ℝ) (P Q : R → ℝ) (p : E × R) : ℝ :=
  P p.2 * Q p.2 * B p.1

section Calculus

variable {E R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup R]
  [NormedSpace ℝ E] [NormedSpace ℝ R]

private theorem rimMonomial_smooth {B : E → ℝ} (P Q : R →L[ℝ] ℝ) {p : E × R}
    (hB : ContDiffAt ℝ 2 B p.1) : ContDiffAt ℝ 2 (rimMonomial B P Q) p :=
  ((P.contDiff.contDiffAt.comp p contDiffAt_snd).mul
    (Q.contDiff.contDiffAt.comp p contDiffAt_snd)).mul (hB.comp p contDiffAt_fst)

private theorem rimMonomial_deriv {B : E → ℝ} (P Q : R →L[ℝ] ℝ) {p : E × R}
    (hB : DifferentiableAt ℝ B p.1) (v : E × R) :
    fderiv ℝ (rimMonomial B P Q) p v =
      (P v.2 * Q p.2 + P p.2 * Q v.2) * B p.1 + P p.2 * Q p.2 * fderiv ℝ B p.1 v.1 := by
  let S : (E × R) →L[ℝ] R := ContinuousLinearMap.snd ℝ E R
  let T : (E × R) →L[ℝ] E := ContinuousLinearMap.fst ℝ E R
  have hP := (P.comp S).hasFDerivAt (x := p)
  have hQ := (Q.comp S).hasFDerivAt (x := p)
  have hB' := hB.hasFDerivAt.comp (f := T) p T.hasFDerivAt
  have h := (hP.mul hQ).mul hB'
  rw [show fderiv ℝ (rimMonomial B P Q) p = _ from h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
  simp only [Pi.mul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  change P p.2 * Q p.2 * fderiv ℝ B p.1 v.1 + B p.1 * (P p.2 * Q v.2 + Q p.2 * P v.2) = _
  ring

private theorem rimMonomial_hessian {B : E → ℝ} (P Q : R →L[ℝ] ℝ) {p : E × R}
    (hB : ContDiffAt ℝ 2 B p.1) (u v : E × R) :
    fderiv ℝ (fderiv ℝ (rimMonomial B P Q)) p u v =
      fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1 * P p.2 * Q p.2
      + fderiv ℝ B p.1 v.1 * P u.2 * Q p.2 + fderiv ℝ B p.1 v.1 * P p.2 * Q u.2
      + fderiv ℝ B p.1 u.1 * P v.2 * Q p.2 + fderiv ℝ B p.1 u.1 * P p.2 * Q v.2
      + B p.1 * P v.2 * Q u.2 + B p.1 * P u.2 * Q v.2 := by
  let L (t : ℝ) : E × R := p+t • u
  have hL₁ : HasDerivAt (fun t => (L t).1) u.1 0 := by
    change HasDerivAt (fun t : ℝ => p.1+t • u.1) u.1 0
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u.1).const_add p.1
  have hL₂ : HasDerivAt (fun t => (L t).2) u.2 0 := by
    change HasDerivAt (fun t : ℝ => p.2+t • u.2) u.2 0
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u.2).const_add p.2
  have hL : HasDerivAt L u 0 := by
    simpa only [L,one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p
  have hL₀ : L 0 = p := by simp [L]
  have hTop := ((rimMonomial_smooth P Q hB).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hActual := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (hTop.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL₀.symm)
  have hB' := (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hC : HasDerivAt (fun t => B (L t).1) (fderiv ℝ B p.1 u.1) 0 :=
    hB.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL₁
      (congrArg Prod.fst hL₀.symm)
  have hE : HasDerivAt (fun t => fderiv ℝ B (L t).1 v.1)
      (fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v.1).hasFDerivAt.comp_hasDerivAt 0
      (hB'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL₁ (congrArg Prod.fst hL₀.symm))
  have hP := P.hasFDerivAt.comp_hasDerivAt 0 hL₂
  have hQ := Q.hasFDerivAt.comp_hasDerivAt 0 hL₂
  have hRaw := (((hQ.const_mul (P v.2)).add (hP.mul_const (Q v.2))).mul hC).add
    ((hP.mul hQ).mul hE)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ B (L t).1 := by
    have h := hL₁.continuousAt.tendsto
    rw [congrArg Prod.fst hL₀] at h
    exact h.eventually ((hB.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
  apply (hActual.congr_of_eventuallyEq (hNear.mono fun t ht => (rimMonomial_deriv P Q ht v).symm)).unique
  convert hRaw using 1
  · funext t
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
  · simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, hL₀]
    ring

private theorem rimHessian_sum {ι : Type*} (s : Finset ι) (F : ι → E → ℝ)
    {p : E} (h : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) p) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun x => ∑ i ∈ s, F i x)) p u v =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (F i)) p u v := by
  have hNear : ∀ᶠ x in 𝓝 p, ∀ i ∈ s, DifferentiableAt ℝ (F i) x := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => ((h i hi).eventually (by norm_num)).mono fun x hx =>
      hx.differentiableAt (by norm_num)
  have hEq : (fderiv ℝ (fun x => ∑ i ∈ s, F i x)) =ᶠ[𝓝 p]
      fun x => ∑ i ∈ s, fderiv ℝ (F i) x :=
    hNear.mono fun x hx => fderiv_fun_sum hx
  rw [hEq.fderiv_eq, fderiv_fun_sum fun i hi =>
    ((h i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  simp only [sum_apply]

end Calculus

private def rimRateTerm (c : Constants) (i j : RateIndex) : RimJet → ℝ :=
  rimMonomial (fun z => rimRateForm c z i j)
    (ContinuousLinearMap.proj (R := ℝ) i) (ContinuousLinearMap.proj (R := ℝ) j)

private theorem rimRateTerm_smooth (c : Constants) {p : RimJet}
    (hP : 0 < (DensityValues.ofCoords p.1).metric.det) (i j : RateIndex) :
    ContDiffAt ℝ 2 (rimRateTerm c i j) p :=
  rimMonomial_smooth _ _ (rimRateForm_smooth c hP 2 i j)

private theorem rimRateDensity_smooth (c : Constants) {p : RimJet}
    (hP : 0 < (DensityValues.ofCoords p.1).metric.det) : ContDiffAt ℝ 2 (rimRateDensity c) p := by
  change ContDiffAt ℝ 2 (fun x => ∑ i, ∑ j, rimRateTerm c i j x) p
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => rimRateTerm_smooth c hP i j

private theorem rimRateDensity_hessian (c : Constants) {p : RimJet}
    (hP : 0 < (DensityValues.ofCoords p.1).metric.det) (u v : RimJet) :
    fderiv ℝ (fderiv ℝ (rimRateDensity c)) p u v =
      (∑ i, ∑ j, let B := fun z => rimRateForm c z i j
        fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1 * p.2 i * p.2 j
        + fderiv ℝ B p.1 v.1 * u.2 i * p.2 j + fderiv ℝ B p.1 v.1 * p.2 i * u.2 j
        + fderiv ℝ B p.1 u.1 * v.2 i * p.2 j + fderiv ℝ B p.1 u.1 * p.2 i * v.2 j)
        + rimPair c p.1 v.2 u.2 + rimPair c p.1 u.2 v.2 := by
  change fderiv ℝ (fderiv ℝ (fun x : RimJet => ∑ i, ∑ j, rimRateTerm c i j x)) p u v = _
  rw [rimHessian_sum _ _ (fun i _ => ContDiffAt.sum fun j _ => rimRateTerm_smooth c hP i j)]
  have hInner (i : RateIndex) :
      fderiv ℝ (fderiv ℝ (fun x : RimJet => ∑ j, rimRateTerm c i j x)) p u v =
      ∑ j, fderiv ℝ (fderiv ℝ (rimRateTerm c i j)) p u v :=
    rimHessian_sum _ _ (fun j _ => rimRateTerm_smooth c hP i j) u v
  have hTerm (i j : RateIndex) := rimMonomial_hessian
    (ContinuousLinearMap.proj (R := ℝ) i : RimRates →L[ℝ] ℝ)
    (ContinuousLinearMap.proj (R := ℝ) j : RimRates →L[ℝ] ℝ)
    (p := p) (rimRateForm_smooth c hP 2 i j) u v
  simp_rw [hInner]
  change (∑ i, ∑ j, fderiv ℝ (fderiv ℝ (rimRateTerm c i j)) p u v) = _
  simp only [rimPair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rimRateTerm, hTerm]
  simp only [ContinuousLinearMap.proj_apply]
  ring


end QG.Scalar.Geometry.Dirichlet
