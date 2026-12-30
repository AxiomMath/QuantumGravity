import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedAxis
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! The strong Hamiltonian speed from a single strong gradient derivative. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open _root_.QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_le_coordinates xNorm_add_le
  xNorm_nonneg x_add)
open private translate_axis_hasDerivAt translate_axis_at_zero from QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedAxis

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- One strong gradient derivative controls the strong speed of the
physical Hamiltonian with the free term included. -/
theorem newton_strong_speed :
    ∃ D > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f →
      (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y g : Amp} (hy : SmoothEnergy y) {A B C : ℝ},
      NewtonKernelJets 1 (trialStrongPoint (hy 2)) f A B C →
      ∀ hg : X 2 g, trialStrongPoint hg = newtonGradient f (trialStrongPoint (hy 2)) →
      X 2 (vectorField (y + g)) ∧
        ‖newtonPoint (vectorField (y + g))‖ ≤ D * (1 + B) * xNorm 3 y := by
  let S := Real.sqrt (Fintype.card Component)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨3 * (1 + S), by positivity, ?_⟩
  intro f hf hInvariant y g hy A B C h hg hgRep
  let x := trialStrongPoint (hy 2)
  have hgS := newton_gradient_smooth_energy hf h.gradient.smooth hInvariant hy hg hgRep
  have hDiff := (contDiff_infty.mp h.gradient.smooth 1).differentiable (by norm_num) x
  have hB := h.gradient.nonneg
  have hDeriv : ‖fderiv ℝ (newtonGradient f) x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using h.gradient.bound 1 le_rfl
  have hAxis (j : Axis) : xNorm 2 (spatialAxis j g) ≤ S * B * xNorm 3 y := by
    have hY := spatialAxis_smooth 2 j hy
    have hG := spatialAxis_smooth 2 j hgS
    have hCov : (fun t : ℝ => newtonTranslate (t • axis j) (trialStrongPoint (hgS 2))) =
        newtonGradient f ∘ (fun t : ℝ => newtonTranslate (t • axis j) x) := by
      funext t
      change newtonTranslate (t • axis j) (trialStrongPoint hg) =
        newtonGradient f (newtonTranslate (t • axis j) x)
      rw [hgRep, newton_gradient_translate hf hInvariant]
    have hGDeriv := translate_axis_hasDerivAt hgS j
    rw [hCov] at hGDeriv
    have hYDeriv := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (translate_axis_hasDerivAt hy j) (translate_axis_at_zero (hy 2) j).symm
    have hEq := hGDeriv.unique hYDeriv
    have hInput : ‖trialStrongPoint hY.1‖ ≤ xNorm 3 y := by
      have hb := spatialAxis_bound 2 j (hy 3)
      exact (coordinates_norm_le_xNorm hb.1).trans hb.2
    calc
      _ ≤ S * ‖trialStrongPoint hG.1‖ := xNorm_le_coordinates hG.1
      _ = S * ‖fderiv ℝ (newtonGradient f) x (trialStrongPoint hY.1)‖ :=
        congrArg (fun z : E => S * ‖z‖) hEq
      _ ≤ S * (B * xNorm 3 y) := mul_le_mul_of_nonneg_left
        (((fderiv ℝ (newtonGradient f) x).le_opNorm _).trans
          (mul_le_mul hDeriv hInput (norm_nonneg _) hB)) hS
      _ = _ := (mul_assoc _ _ _).symm
  have hu : SmoothEnergy (y + g) := fun m => x_add (hy m) (hgS m)
  obtain ⟨hVector, hVectorNorm⟩ := vectorField_bound_of_spatial 2
    (fun j => (spatialAxis_smooth 2 j hu).1)
  refine ⟨hVector, ?_⟩
  have hAxisSum (j : Axis) :
      xNorm 2 (spatialAxis j (y + g)) ≤ (1 + S) * (1 + B) * xNorm 3 y := by
    have hAdd : spatialAxis j (y + g) = spatialAxis j y + spatialAxis j g := by
      funext k i
      simp only [spatialAxis, Pi.add_apply, mul_add]
    rw [hAdd]
    calc
      _ ≤ xNorm 2 (spatialAxis j y) + xNorm 2 (spatialAxis j g) :=
        xNorm_add_le (spatialAxis_smooth 2 j hy).1 (spatialAxis_smooth 2 j hgS).1
      _ ≤ xNorm 3 y + S * B * xNorm 3 y :=
        add_le_add (spatialAxis_bound 2 j (hy 3)).2 (hAxis j)
      _ = (1 + S * B) * xNorm 3 y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hS, hB]) (xNorm_nonneg _ _)
  rw [newton_point_eq hVector]
  refine (coordinates_norm_le_xNorm hVector).trans (hVectorNorm.trans ?_)
  calc
    _ ≤ ∑ _j : Axis, (1 + S) * (1 + B) * xNorm 3 y := Finset.sum_le_sum fun j _ => hAxisSum j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      push_cast
      ring

end QG.Scalar.Laboratory
