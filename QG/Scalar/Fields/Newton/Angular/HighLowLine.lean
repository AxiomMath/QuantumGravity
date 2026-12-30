import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

/-! Order-one directional jets along a translated line with zero weak slots. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The continuous linear map taking a real parameter to its multiple of the tangent. -/
abbrev highLowDirection (v : ↥freeSpace) : ℝ →L[ℝ] ↥freeSpace :=
  ContinuousLinearMap.toSpanSingleton ℝ v

private theorem eq_zero_of_weak_nonpos {v : E} (h : weakNorm v ≤ 0) : v = 0 := by
  apply weakHilbert_injective
  rw [map_zero]
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

private theorem low_line_fderiv_norm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v : E) :
    ‖fderiv ℝ ((fun z => f (x + z)) ∘ highLowDirection v) (0 : ℝ)‖ =
      |fderiv ℝ f x v| := by
  have hAffine : HasFDerivAt (fun r : ℝ => x + highLowDirection v r) (highLowDirection v) 0 :=
    (highLowDirection v).hasFDerivAt.const_add x
  have hOuter : HasFDerivAt f (fderiv ℝ f x) (x + highLowDirection v 0) := by
    simpa only [map_zero, add_zero] using (hf.differentiable (by simp) x).hasFDerivAt
  have hLine : HasFDerivAt ((fun z => f (x + z)) ∘ highLowDirection v)
      ((fderiv ℝ f x).comp (highLowDirection v)) (0 : ℝ) := by
    have hComp := hOuter.comp (0 : ℝ) hAffine
    exact hComp
  have hMap : (fderiv ℝ f x).comp (highLowDirection v) =
      ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ f x v) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply, highLowDirection,
      ContinuousLinearMap.toSpanSingleton_apply, map_smul]
  rw [hLine.fderiv, hMap, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

/-- At weak radius zero, the order-one jets along a translated line record
smoothness, the value at the base point and the derivative on the tangent. -/
theorem high_low_line {f : E → ℝ} {x v : E} {B : ℝ} :
    HighDirectionalJets 1 (0 : ℝ) (highLowDirection v) 0 (fun z => f (x + z)) B ↔
      ContDiff ℝ ∞ f ∧ |f x| ≤ B ∧ |fderiv ℝ f x v| ≤ B := by
  constructor
  · intro h
    have hf : ContDiff ℝ ∞ f := by
      have hTranslate : f = (fun z : E => f (x + z)) ∘ (fun z : E => -x + z) := by
        funext z
        simp [← add_assoc]
      rw [hTranslate]
      exact h.smooth.comp (contDiff_const.add contDiff_id)
    refine ⟨hf, ?_, ?_⟩
    · simpa only [Function.comp_apply, map_zero, add_zero, Real.norm_eq_abs] using h.value.value
    · rw [← low_line_fderiv_norm hf x v, ← norm_iteratedFDeriv_one]
      exact h.value.bound 1 le_rfl
  · rintro ⟨hf, hx, hv⟩
    have hSmooth : ContDiff ℝ ∞ (fun z : E => f (x + z)) :=
      hf.comp (contDiff_const.add contDiff_id)
    have hB : 0 ≤ B := (abs_nonneg _).trans hx
    have hZero : NewtonJets 1 (0 : ℝ) (fun _ => (0 : ℝ)) B :=
      ⟨contDiff_const, fun i _ => by simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using hB⟩
    refine ⟨hSmooth, ⟨hSmooth.comp_continuousLinearMap, ?_⟩, ?_, ?_⟩
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simpa only [norm_iteratedFDeriv_zero, Function.comp_apply, map_zero, add_zero, Real.norm_eq_abs] using hx
      · rw [norm_iteratedFDeriv_one, low_line_fderiv_norm hf x v]
        exact hv
    · intro p hp
      obtain rfl := eq_zero_of_weak_nonpos hp
      simpa only [map_zero] using hZero
    · intro p q _ hq
      obtain rfl := eq_zero_of_weak_nonpos hq
      simpa only [map_zero] using hZero

/-- Order-one line jets give the value and directional derivative bounds directly. -/
theorem high_low_line_bounds {f : E → ℝ} {x v : E} {B : ℝ}
    (h : HighDirectionalJets 1 (0 : ℝ) (highLowDirection v) 0 (fun z => f (x + z)) B) :
    |f x| ≤ B ∧ |fderiv ℝ f x v| ≤ B :=
  (high_low_line.mp h).2

end QG.Scalar.Fields
