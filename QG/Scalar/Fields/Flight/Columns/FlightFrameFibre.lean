import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Geometry

set_option autoImplicit false

open QG.Boson.TensorTests
open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

theorem flight_frame_fibre {y : Space3} {H : ℝ}
    (f : Component → 𝓢(Space3, ℂ))
    (h : ∀ a, (∫ x, (min 1 ‖x-y‖ * ‖f a x‖)^2) ≤ H^2) (ξ : Space3) (a : Component) :
    ∃ g : 𝓢(Space3, ℂ),
      (∀ k, faceFlatComplexFourier g k =
        radialMeshFibreProjection ξ (fun d => faceFlatComplexFourier (f d) k) a) ∧
      (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ (Real.sqrt (Fintype.card Component) * H)^2 := by

  let g : 𝓢(Space3, ℂ) := ∑ d, screenCoordinate d ξ a • f d
  refine ⟨g, ?_, ?_⟩
  · intro k
    simp only [g, faceFlatComplexFourier_eq_grazing, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, radialMeshFibreProjection, mul_comm]
  · have hPoint (x : Space3) : ‖g x‖ ^ 2 ≤ ∑ d, ‖f d x‖ ^ 2 := by
      have hg : g x = radialMeshFibreProjection ξ (fun d => f d x) a := by
        simp only [g, sum_apply, smul_apply, smul_eq_mul, radialMeshFibreProjection, mul_comm]
      rw [hg]
      exact (Finset.single_le_sum
        (f := fun d => ‖radialMeshFibreProjection ξ (fun j => f j x) d‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
        (radialMeshFibreProjection_sum_norm_sq_le ξ _)
    let W (x : Space3) := min 1 ‖x - y‖
    have hW : Continuous W := continuous_const.min (continuous_id.sub continuous_const).norm
    have hInt (u : 𝓢(Space3, ℂ)) : Integrable (fun x => (W x * ‖u x‖) ^ 2) := by
      have hSq := (u.memLp 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      refine hSq.mono' ((hW.mul u.continuous.norm).pow 2).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (le_min zero_le_one (norm_nonneg _)) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)) 2
    change (∫ x, (W x * ‖g x‖) ^ 2) ≤ _
    calc
      _ ≤ ∫ x, ∑ d, (W x * ‖f d x‖) ^ 2 := by
        refine integral_mono (hInt g) (integrable_finsetSum _ (fun d _ => hInt (f d))) (fun x => ?_)
        simp only [mul_pow, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hPoint x) (sq_nonneg _)
      _ = ∑ d, ∫ x, (W x * ‖f d x‖) ^ 2 :=
        integral_finsetSum _ (fun d _ => hInt (f d))
      _ ≤ ∑ _ : Component, H ^ 2 := Finset.sum_le_sum (fun d _ => h d)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]

end QG.Scalar.Fields
