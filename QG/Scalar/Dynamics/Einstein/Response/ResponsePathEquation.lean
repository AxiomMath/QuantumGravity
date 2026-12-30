import QG.Scalar.Dynamics.Einstein.Response.ResponsePathIntegral

/-! The signed integral equation for a quadratic path. -/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace QG.Scalar.Dynamics.Einstein

open private ResponseTime responseTimeClamp responsePathIntegrand responsePathIntegralMap
  responsePathIntegralMap_norm_le responsePathIntegralMap_apply
  from QG.Scalar.Dynamics.Einstein.Response.ResponsePathIntegral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local instance : CompactSpace ResponseTime := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrate the quadratic vector field from zero to each signed date.
The resulting bilinear map has norm bounded by that of the vector field. -/
theorem response_path_integral (B : E →L[ℝ] E →L[ℝ] E) :
    ∃ A : C(Icc (-1 : ℝ) 1, E) →L[ℝ] C(Icc (-1 : ℝ) 1, E) →L[ℝ] C(Icc (-1 : ℝ) 1, E),
      ‖A‖ ≤ ‖B‖ ∧ ∀ (f : ℝ → E) (y : C(Icc (-1 : ℝ) 1, E)),
        (∀ t, y t = f t) → (∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt f (B (f s) (f s)) s) →
        y = ContinuousMap.const _ (f 0) + A y y := by
  refine ⟨responsePathIntegralMap B, responsePathIntegralMap_norm_le B, ?_⟩
  intro f y hy hf
  ext t
  have hDom : uIcc (0 : ℝ) (t : ℝ) ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) t.property
  have hEq : EqOn (responsePathIntegrand B y y) (fun s => B (f s) (f s))
      (uIcc (0 : ℝ) (t : ℝ)) := by
    intro s hs
    have hs' := hDom hs
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    change B (y (projIcc (-1) 1 hle s)) (y (projIcc (-1) 1 hle s)) = B (f s) (f s)
    rw [projIcc_of_mem hle hs', hy ⟨s, hs'⟩]
  have hInt : IntervalIntegrable (fun s => B (f s) (f s)) volume 0 (t : ℝ) :=
    ((responsePathIntegrand B y y).continuous.intervalIntegrable 0 (t : ℝ)).congr
      (fun s hs => hEq (uIoc_subset_uIcc hs))
  have hFTC := integral_eq_sub_of_hasDerivAt (fun s hs => hf s (hDom hs)) hInt
  change y t = f 0 + responsePathIntegralMap B y y t
  rw [responsePathIntegralMap_apply, integral_congr hEq, hFTC, hy]
  abel

end QG.Scalar.Dynamics.Einstein
