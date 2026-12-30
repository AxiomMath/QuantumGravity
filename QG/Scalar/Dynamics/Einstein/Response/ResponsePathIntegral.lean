import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-! Bounded bilinear integration of continuous paths from zero to signed time. -/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev ResponseTime := Icc (-1 : ℝ) 1

local instance : CompactSpace ResponseTime := inferInstance

private def responseTimeClamp : C(ℝ, ResponseTime) :=
  ⟨projIcc (-1) 1 (by norm_num), continuous_projIcc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def responsePathIntegrand (B : E →L[ℝ] E →L[ℝ] E)
    (x y : C(ResponseTime, E)) : C(ℝ, E) :=
  ⟨fun s => B (x (responseTimeClamp s)) (y (responseTimeClamp s)),
    (B.continuous.comp (x.continuous.comp responseTimeClamp.continuous)).clm_apply
      (y.continuous.comp responseTimeClamp.continuous)⟩

private def responsePathIntegralValue (B : E →L[ℝ] E →L[ℝ] E)
    (x y : C(ResponseTime, E)) : C(ResponseTime, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), responsePathIntegrand B x y s,
    (continuous_primitive (fun a b =>
      (responsePathIntegrand B x y).continuous.intervalIntegrable a b) 0).comp continuous_subtype_val⟩

private def responsePathIntegralLinear (B : E →L[ℝ] E →L[ℝ] E) :
    C(ResponseTime, E) →ₗ[ℝ] C(ResponseTime, E) →ₗ[ℝ] C(ResponseTime, E) :=
  LinearMap.mk₂ ℝ (responsePathIntegralValue B)
    (fun x x' y => by
      ext t
      simp only [responsePathIntegralValue, ContinuousMap.coe_mk, ContinuousMap.add_apply]
      rw [← integral_add ((responsePathIntegrand B x y).continuous.intervalIntegrable _ _)
        ((responsePathIntegrand B x' y).continuous.intervalIntegrable _ _)]
      apply integral_congr
      intro s _
      simp [responsePathIntegrand])
    (fun a x y => by
      ext t
      simp only [responsePathIntegralValue, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
      rw [← intervalIntegral.integral_smul]
      apply integral_congr
      intro s _
      simp [responsePathIntegrand])
    (fun x y y' => by
      ext t
      simp only [responsePathIntegralValue, ContinuousMap.coe_mk, ContinuousMap.add_apply]
      rw [← integral_add ((responsePathIntegrand B x y).continuous.intervalIntegrable _ _)
        ((responsePathIntegrand B x y').continuous.intervalIntegrable _ _)]
      apply integral_congr
      intro s _
      simp [responsePathIntegrand])
    (fun a x y => by
      ext t
      simp only [responsePathIntegralValue, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
      rw [← intervalIntegral.integral_smul]
      apply integral_congr
      intro s _
      simp [responsePathIntegrand])

private theorem responsePathIntegralLinear_bound (B : E →L[ℝ] E →L[ℝ] E)
    (x y : C(ResponseTime, E)) : ‖responsePathIntegralLinear B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  let K := ‖B‖ * ‖x‖ * ‖y‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  apply (ContinuousMap.norm_le _ hK).2
  intro t
  change ‖∫ s in (0 : ℝ)..(t : ℝ), responsePathIntegrand B x y s‖ ≤ K
  have hBound (s : ℝ) : ‖responsePathIntegrand B x y s‖ ≤ K := by
    let p := responseTimeClamp s
    exact B.le_of_opNorm₂_le_of_le le_rfl (x.norm_coe_le_norm p) (y.norm_coe_le_norm p)
  have hInt := norm_integral_le_of_norm_le_const
    (fun s (_ : s ∈ uIoc (0 : ℝ) (t : ℝ)) => hBound s)
  rw [sub_zero] at hInt
  exact hInt.trans (mul_le_of_le_one_right hK (abs_le.mpr t.property))

private def responsePathIntegralMap (B : E →L[ℝ] E →L[ℝ] E) :
    C(ResponseTime, E) →L[ℝ] C(ResponseTime, E) →L[ℝ] C(ResponseTime, E) :=
  (responsePathIntegralLinear B).mkContinuous₂ ‖B‖ (responsePathIntegralLinear_bound B)

private theorem responsePathIntegralMap_norm_le (B : E →L[ℝ] E →L[ℝ] E) :
    ‖responsePathIntegralMap B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) (responsePathIntegralLinear_bound B)

private theorem responsePathIntegralMap_apply (B : E →L[ℝ] E →L[ℝ] E)
    (x y : C(ResponseTime, E)) (t : ResponseTime) :
    responsePathIntegralMap B x y t = ∫ s in (0 : ℝ)..(t : ℝ), responsePathIntegrand B x y s :=
  rfl

end QG.Scalar.Dynamics.Einstein
