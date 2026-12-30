import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-! Integration from zero as a bounded operator on continuous paths. -/

noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Topology

namespace QG.Scalar.Geometry

abbrev UnitInterval := Icc (0 : ℝ) 1

def unitStart : UnitInterval := ⟨0,by norm_num⟩
def unitEnd : UnitInterval := ⟨1,by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extendPath (w : C(UnitInterval,E)) (t : ℝ) : E :=
  w (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_extendPath (w : C(UnitInterval,E)) :
    Continuous (extendPath w) :=
  w.continuous.comp (continuous_projIcc (h := zero_le_one))

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem extendPath_coe (w : C(UnitInterval,E)) (t : UnitInterval) :
    extendPath w t = w t := by simp [extendPath,projIcc_of_mem zero_le_one t.property]

def pathPrimitive : C(UnitInterval,E) →L[ℝ] C(UnitInterval,E) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun s => ∫ t in (0 : ℝ)..s, extendPath w t,
        (continuous_primitive (fun a b => (continuous_extendPath w).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := by
        intro x y
        ext s
        exact integral_add
          ((continuous_extendPath x).intervalIntegrable _ _)
          ((continuous_extendPath y).intervalIntegrable _ _)
      map_smul' := by
        intro r x
        ext s
        exact integral_smul r (extendPath x) }
    1
    (fun w => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg w)).2
      intro s
      change ‖∫ t in (0 : ℝ)..s, extendPath w t‖ ≤ ‖w‖
      have h := norm_integral_le_of_norm_le_const
        (fun t (_ : t ∈ uIoc (0 : ℝ) (s : ℝ)) => w.norm_coe_le_norm (projIcc 0 1 zero_le_one t))
      rw [sub_zero,abs_of_nonneg s.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg w) s.property.2))

omit [CompleteSpace E] in
@[simp] theorem pathPrimitive_apply (w : C(UnitInterval,E)) (s : UnitInterval) :
    pathPrimitive w s = ∫ t in (0 : ℝ)..s, extendPath w t := rfl

/-- Constant paths as a continuous linear map in their value. -/
def pathConst : E →L[ℝ] C(UnitInterval,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const UnitInterval
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).2 (fun _ => le_rfl))

omit [CompleteSpace E] in
@[simp] theorem pathConst_apply (x : E) (s : UnitInterval) : pathConst x s = x := rfl

end QG.Scalar.Geometry
