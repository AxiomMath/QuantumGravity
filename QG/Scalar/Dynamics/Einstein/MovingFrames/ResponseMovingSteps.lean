import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicMotion
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicOverlap
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseNormalize

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Signed estimates on the two overlap products give the phase-normalized
motion of a unitary with both cubic expansions and graph control at zero. -/
theorem scale_moving_of_steps {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U : ℕ → ℝ → Unitary H H} {o : H.E} (hE : E.nonnegative) (ho : ‖o‖ = 1)
    (hc : ScaleColumn E s 1 (fun _ => o))
    (hT : ScaleTransport E s (fun n => U n 0) (fun n => U n 0))
    (h : ScaleCubic E s U) (g : ScaleCubic E s (fun n t => (U n t).symm)) :
    let z := fun n t => ⟪U n t o, U n 0 o⟫_ℂ
    let F := fun n t (v : H.E) => z n t • U n t v
    let B := fun n t (v : H.E) => conj (z n t) • (U n t).symm v
    (∀ {v}, ScaleColumn E s 1 v → ∀ k : ℕ, 1 ≤ k →
      let a := fun n => ((s.L n)^k)⁻¹
      ResponseSteps s k (fun n => F n 0 (v n)) (fun n => F n (a n) (v n))
        (fun n => F n (-a n) (v n)) ∧
      ResponseSteps s k (fun n => B n 0 (v n)) (fun n => B n (a n) (v n))
        (fun n => B n (-a n) (v n))) →
    ScaleMoving E s U := by
  intro z F B hSteps
  obtain ⟨hStrongF, hStrongB, hCubicF, hCubicB⟩ := h.overlap g ho hc
  have hz₀ (n : ℕ) : z n 0 = 1 := by
    change ⟪U n 0 o, U n 0 o⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, ho]
    norm_num
  apply scale_moving_of_overlap ho hc
  · refine ScaleMotion.of_cubic_steps hE hStrongF ?_ hCubicF
      (fun hv k hk => (hSteps hv k hk).1)
    intro v hv
    refine (hT.forward (ScalePair.same hv)).actual.congr (.of_forall fun n => ?_)
    change U n 0 (v n) = z n 0 • U n 0 (v n)
    rw [hz₀, one_smul]
  · refine ScaleMotion.of_cubic_steps hE hStrongB ?_ hCubicB
      (fun hv k hk => (hSteps hv k hk).2)
    intro v hv
    refine (hT.backward (ScalePair.same hv)).actual.congr (.of_forall fun n => ?_)
    change (U n 0).symm (v n) = conj (z n 0) • (U n 0).symm (v n)
    rw [hz₀, map_one, one_smul]

end QG.Scalar.Fields
