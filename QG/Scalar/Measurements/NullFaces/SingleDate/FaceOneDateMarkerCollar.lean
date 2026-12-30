import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerBall
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
/-! Move the joint marker bound to the attained filling's common collar. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped FourierTransform SchwartzMap

namespace QG.Scalar.Laboratory

private theorem marker_leg_norm_le (p : OneDateMarkerCartesian) (j : Fin 3) :
    ‖oneDateMarkerCartesianChart p j‖ ≤ ‖p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.single_le_sum (f := fun i : Fin 3 => ∑ k : Fin 3, p (i,k) ^ 2)
    (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg (p (i,k))) (Finset.mem_univ j) |>.trans_eq ?_
  rfl

/-- Squared mass of the marker in the common collar, expressed in the
reference marker position chart. The relative length is bounded below. -/
theorem oneDateMarker_commonCollar_rapid {τ r d₀ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8)
    (hr : 0 < r) (hd₀ : 0 < d₀) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a : ℝ in atTop,
      ∃ (ha : 1 ≤ a) (hρ : 0 < a ^ (-1 + τ))
        (hw : a ^ (-1 + τ) < (20 * a ^ (3 / 4 : ℝ))⁻¹),
        ∀ d : ℝ, d₀ ≤ d →
          (∫ p in {p : OneDateMarkerCartesian | ∃ j, d * r ≤ ‖oneDateMarkerCartesianChart p j‖},
              ‖𝓕⁻ (oneDateMarkerComoving ha hρ hw) p‖ ^ 2) ≤ C * a ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hTail⟩ := oneDateMarkerComoving_ball_exterior_rapid hτ hτ' (mul_pos hd₀ hr) N
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTail] with a ha
  obtain ⟨ha, hρ, hw, hBall⟩ := ha
  refine ⟨ha, hρ, hw, fun d hd => ?_⟩
  let g := 𝓕⁻ (oneDateMarkerComoving ha hρ hw)
  have hG : Integrable (fun p => ‖g p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  apply (setIntegral_mono_set hG.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) ?_).trans hBall
  apply Eventually.of_forall
  rintro p ⟨j,hj⟩
  exact (mul_le_mul_of_nonneg_right hd hr.le).trans (hj.trans (marker_leg_norm_le p j))

end QG.Scalar.Laboratory
