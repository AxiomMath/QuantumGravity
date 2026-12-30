import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-! Interpolation of a family of integrals by the same finite tests that
interpolate each integrand. Only the actual sampled functions need be
integrable. No measurable choice of the pointwise coefficients is needed. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.LowBlock

variable {X Y V : Type} [MeasurableSpace Y] {μ : Measure Y} [AddCommGroup V] [Module ℝ V]

private theorem sampleLift (v : X → V) :
    ∃ S : V →ₗ[ℝ] (X →₀ ℝ), ∀ x, Finsupp.linearCombination ℝ v (S (v x)) = v x := by
  let F := Finsupp.linearCombination ℝ v
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨G,fun x => ?_⟩
  have h : v x ∈ LinearMap.range F :=
    ⟨Finsupp.single x 1,by simp [F]⟩
  let u : LinearMap.range F := ⟨v x,h⟩
  have h' : G (v x) = g u := DFunLike.congr_fun hG u
  rw [h']
  exact congrArg Subtype.val (DFunLike.congr_fun hg u)

theorem integral_factor (v : X → V) (f : X → Y → ℂ)
    (hi : ∀ x, Integrable (f x) μ)
    (h : ∀ y, ∃ A : V →ₗ[ℝ] ℂ, ∀ x, f x y = A (v x)) :
    ∃ A : V →ₗ[ℝ] ℂ, ∀ x, (∫ y, f x y ∂μ) = A (v x) := by
  obtain ⟨S,hS⟩ := sampleLift v
  refine ⟨(Finsupp.linearCombination ℝ (fun x => ∫ y, f x y ∂μ)).comp S, fun x => ?_⟩
  let w := S (v x)
  have he : ∀ y, f x y = ∑ a ∈ w.support, w a • f a y := by
    intro y
    obtain ⟨A,hA⟩ := h y
    have hw : Finsupp.linearCombination ℝ v w = v x := hS x
    rw [hA,← hw,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    simp only [map_smul,hA]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => show Integrable (fun y => w a • f a y) μ from (hi a).smul (w a))]
  simp only [integral_smul, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,w]

theorem integral_factor_ae [MeasurableSpace X] {ν : Measure X}
    (v : X → V) (f : X → Y → ℂ)
    (hi : ∀ᵐ x ∂ν, Integrable (f x) μ)
    (h : ∀ y, ∃ A : V →ₗ[ℝ] ℂ, ∀ x, f x y = A (v x)) :
    ∃ A : V →ₗ[ℝ] ℂ, ∀ᵐ x ∂ν, (∫ y, f x y ∂μ) = A (v x) := by
  let s := {x | Integrable (f x) μ}
  obtain ⟨A,hA⟩ := integral_factor (fun x : s => v x) (fun x : s => f x)
    (μ := μ) (fun x => x.property) (fun y => by
      obtain ⟨B,hB⟩ := h y
      exact ⟨B, fun x => hB x⟩)
  refine ⟨A,?_⟩
  filter_upwards [hi] with x hx
  exact hA ⟨x,hx⟩

end QG.Scalar.Measurements.Area.LowBlock
