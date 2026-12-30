import QG.ScalarModel.Processes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! A lift of a contractive rectangular writer through its positive square. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel ContinuousLinearMap

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

/-- Choose one multiplier in the generated algebra for both writer equations. -/
theorem stationWriterLift_exists {H K : Hilbert} (S : StarSubalgebra ℂ (Op H))
    (T : Between H K) (hT : ‖T‖ ≤ 1)
    (hGenerated : T.adjoint.comp T ∈ generated (S : Set (Op H))) :
    ∃ C ∈ generated (S : Set (Op H)), ∀ o : H.E, ∃ x : H.E,
      (2 : ℝ) • T (C x) = T o ∧ x + (T.comp C).adjoint (T (C x)) = o := by
  rcases subsingleton_or_nontrivial H.E with h | h
  · let := h
    exact ⟨0, fun B _ => Commute.zero_left B, fun o => ⟨o, by simp [Subsingleton.elim o 0]⟩⟩
  let := h
  let X := T.adjoint.comp T
  have hX : IsSelfAdjoint X := T.isPositive_adjoint_comp_self.isSelfAdjoint
  have hNorm : ‖X‖ ≤ 1 := by
    change ‖T.adjoint.comp T‖ ≤ 1
    rw [norm_adjoint_comp_self]
    exact (mul_le_of_le_one_left (norm_nonneg T) hT).trans hT
  have hSpec (t : ℝ) (ht : t ∈ spectrum ℝ X) : t ≤ 1 :=
    (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hNorm)
  let d (t : ℝ) := 1 + Real.sqrt (1 - t)
  let f (t : ℝ) := (d t)⁻¹
  have hd : Continuous d :=
    continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  have hd₀ (t : ℝ) : d t ≠ 0 := by
    dsimp only [d]
    positivity
  have hf : Continuous f := hd.inv₀ hd₀
  let C := cfc f X
  let D := cfc d X
  have hC : C ∈ generated (S : Set (Op H)) := by
    intro B hB
    exact (show Commute X B from hGenerated B hB).cfc_real f
  have hAdj : C.adjoint = C := by
    change star (cfc f X) = cfc f X
    exact (cfc_star f X).symm
  have hProduct : C * D = 1 := by
    calc
      C * D = cfc (fun t => f t * d t) X :=
        (cfc_mul f d X hf.continuousOn hd.continuousOn).symm
      _ = cfc (fun _ : ℝ => 1) X := by
        apply cfc_congr
        intro t _
        exact inv_mul_cancel₀ (hd₀ t)
      _ = 1 := cfc_const_one ℝ X hX
  have hSum : D + C * X = (2 : ℝ) • (1 : Op H) := by
    calc
      D + C * X = cfc (fun t => d t + f t * t) X := by
        rw [cfc_add X d (fun t => f t * t) hd.continuousOn
          (hf.mul continuous_id).continuousOn,
          cfc_mul f (fun t : ℝ => t) X hf.continuousOn continuousOn_id, cfc_id' ℝ X hX]
      _ = cfc (fun _ : ℝ => 2) X := by
        apply cfc_congr
        intro t ht
        have hsqrt := Real.sq_sqrt (sub_nonneg.mpr (hSpec t ht))
        change (1 + Real.sqrt (1 - t)) + (1 + Real.sqrt (1 - t))⁻¹ * t = 2
        field_simp [show 1 + Real.sqrt (1 - t) ≠ 0 from hd₀ t]
        nlinarith only [hsqrt]
      _ = (2 : ℝ) • (1 : Op H) := by
        rw [cfc_const (2 : ℝ) X hX, Algebra.algebraMap_eq_smul_one]
  refine ⟨C, hC, fun o => ?_⟩
  have hEval : C (D o) = o := DFunLike.congr_fun hProduct o
  refine ⟨(1 / 2 : ℝ) • D o, ?_, ?_⟩
  · rw [C.map_smul_of_tower, hEval, T.map_smul_of_tower, smul_smul]
    norm_num
  · have hTotal : D o + C (T.adjoint (T o)) = (2 : ℝ) • o := DFunLike.congr_fun hSum o
    rw [C.map_smul_of_tower, hEval, adjoint_comp, comp_apply, hAdj]
    simp only [ContinuousLinearMap.map_smul_of_tower]
    rw [← smul_add, hTotal, smul_smul]
    norm_num

end QG.Scalar.Measurements.Stations
