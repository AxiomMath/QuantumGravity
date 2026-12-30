import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerExterior
/-! The fixed-comoving-ball form of the marker estimate. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped FourierTransform SchwartzMap

namespace QG.Scalar.Laboratory

private theorem markerBallExterior_subset {b : ℝ} (hb : 0 < b) :
    {x : OneDateMarkerCartesian | b ≤ ‖x‖} ⊆
      {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b / 4 ≤ |x i|} := by
  intro x hx
  by_contra h
  have hCoord (i : Fin 3 × Fin 3) : |x i| < b / 4 := lt_of_not_ge fun hi => h ⟨i, hi⟩
  change b ≤ ‖x‖ at hx
  have hS : ‖x‖ ^ 2 ≤ 9 * (b / 4) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3 × Fin 3, (b / 4) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i).le 2
      _ = _ := by simp [Fintype.card_prod]
  nlinarith [pow_le_pow_left₀ hb.le hx 2, sq_pos_of_pos hb]

/-- The squared joint position norm outside every fixed positive
comoving Euclidean ball is rapid for the exact normalized marker. -/
theorem oneDateMarkerComoving_ball_exterior_rapid {τ b : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a : ℝ in atTop,
      ∃ (ha : 1 ≤ a) (hρ : 0 < a ^ (-1 + τ))
        (hw : a ^ (-1 + τ) < (20 * a ^ (3 / 4 : ℝ))⁻¹),
        (∫ x in {x : OneDateMarkerCartesian | b ≤ ‖x‖},
          ‖𝓕⁻ (oneDateMarkerComoving ha hρ hw) x‖ ^ 2) ≤ C * a ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := oneDateMarkerComoving_exterior_rapid hτ hτ' (b := b / 4) (by positivity) N
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with a ha
  obtain ⟨ha, hρ, hw, hTail⟩ := ha
  let g := 𝓕⁻ (oneDateMarkerComoving ha hρ hw)
  have hG : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  refine ⟨ha, hρ, hw, (setIntegral_mono_set hG.integrableOn ?_ ?_).trans hTail⟩
  · exact Eventually.of_forall (fun _ => sq_nonneg _)
  · exact Eventually.of_forall (markerBallExterior_subset hb)

end QG.Scalar.Laboratory
