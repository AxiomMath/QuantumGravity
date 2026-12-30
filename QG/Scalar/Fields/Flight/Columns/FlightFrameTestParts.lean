import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped SchwartzMap

theorem flight_frame_test_parts {w : Amp} (hw : SmoothEnergy w) (d : TestAux) (hd : compactAux d)
    {u : Function3} (hu : (∃ i : Component, u = position w i ∨ u = velocity w i) ∨
      ∃ q : AuxiliarySlot, u = auxiliarySlot (testAux d) q)
    (k : Axis) (g : 𝓢(Space3, ℝ)) :
    Integrable (fun x => g x * u x) ∧
    Integrable (fun x => g x * partialD u k x) ∧
    Integrable (fun x => partialD g k x * u x) ∧
    (∫ x, g x * partialD u k x) = -(∫ x, partialD g k x * u x) := by
  have hBound {f : Component → Function3} {T : Component → Space3 → (Phase →L[ℝ] ℝ)}
      (hT : ∃ C > (0 : ℝ), ∀ i x, ‖T i x‖ ≤ C)
      (he : ∀ i x, T i x (coordinates 3 w) = f i x) (i : Component) :
      ∃ M : ℝ, ∀ x, ‖f i x‖ ≤ M := by
    obtain ⟨C, hC, hT⟩ := hT
    refine ⟨C * xNorm 3 w, fun x => ?_⟩
    rw [← he i x]
    exact ((T i x).le_opNorm _).trans
      (mul_le_mul (hT i x) (coordinates_norm_le_xNorm (hw 3)) (norm_nonneg _) hC.le)
  obtain ⟨hSmooth, ⟨M, hM⟩, ⟨N, hN⟩⟩ : ContDiff ℝ 1 u ∧
      (∃ M : ℝ, ∀ x, ‖u x‖ ≤ M) ∧ (∃ N : ℝ, ∀ x, ‖partialD u k x‖ ≤ N) := by
    rcases hu with ⟨i, rfl | rfl⟩ | ⟨q, rfl⟩
    · refine ⟨(Energy.position_smooth hw i).of_le (by norm_num), ?_, ?_⟩
      · exact hBound (positionDerivativeEvaluation_bound (m := 3) (a := []) (by decide))
          (positionDerivativeEvaluation_eq (m := 3) (a := []) (by decide) hw) i
      · exact hBound (positionDerivativeEvaluation_bound (m := 3) (a := [k]) (by simp))
          (positionDerivativeEvaluation_eq (m := 3) (a := [k]) (by simp) hw) i
    · refine ⟨Energy.velocity_smooth hw i, ?_, ?_⟩
      · exact hBound (velocityDerivativeEvaluation_bound (m := 3) (a := []) (by decide))
          (velocityDerivativeEvaluation_eq (m := 3) (a := []) (by decide) hw) i
      · exact hBound (velocityDerivativeEvaluation_bound (m := 3) (a := [k]) (by simp))
          (velocityDerivativeEvaluation_eq (m := 3) (a := [k]) (by simp) hw) i
    · have hA := hd _ (auxiliarySlot_mem (testAux d) q)
      exact ⟨hA.2 1, (hA.2 1).continuous.bounded_above_of_compact_support hA.1,
        (partialD_continuous (hA.2 1) k).bounded_above_of_compact_support
          (hA.1.fderiv_apply ℝ (axis k))⟩
  have hg : Integrable (g : Function3) := g.integrable
  have hdg : Integrable (partialD g k) := (LineDeriv.lineDerivOp (axis k) g).integrable
  have huMeas := hSmooth.continuous.aestronglyMeasurable (μ := volume)
  have hduMeas := (partialD_continuous hSmooth k).aestronglyMeasurable (μ := volume)
  have hgu := hg.mul_bdd huMeas (.of_forall hM)
  have hgdu := hg.mul_bdd hduMeas (.of_forall hN)
  have hdgu := hdg.mul_bdd huMeas (.of_forall hM)
  exact ⟨hgu, hgdu, hdgu, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := axis k) (f := (g : Function3)) (g := u) hdgu hgdu hgu
    (fun _ _ => g.differentiableAt) (fun x _ => hSmooth.differentiable one_ne_zero x)⟩

end QG.Scalar.Fields
