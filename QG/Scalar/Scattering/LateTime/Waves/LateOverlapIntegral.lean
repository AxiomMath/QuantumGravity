import QG.Scalar.Scattering.LateTime.Groups.LateVelocityBox

/-! Squared integral of an overlap with a small-velocity bound. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel

/-- A uniform size bound and the exceptional-shift estimate together control
    the squared overlap integral by `C * D^4 * η`. -/
theorem late_overlap_integral : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ (σ D : ℝ),
    0 ≤ D → ∀ G : Space3 × Space3 → ℂ, Measurable G →
    (∀ p, ‖G p‖ ≤ (volume : Measure Space3).real (Metric.closedBall 0 1) * D ^ 2) →
    (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → G p = 0) →
    (∀ p, ‖G p‖ ≤ 2 * (2 * D ^ 2) *
      (3 * (volume : Measure Space3).real (Metric.closedBall 0 2) * η +
        volume.real (lateVelocityBad η σ p))) →
    (∫ p, ‖G p‖ ^ 2 ∂(volume : Measure Space3).prod volume) ≤ C * D ^ 4 * η := by
  obtain ⟨C, hC, hBox⟩ := late_velocity_box
  let vol : Measure Space3 := volume
  let B := Metric.closedBall (0 : Space3) 1
  let S := B ×ˢ B
  let μ := vol.prod vol
  let θ := μ.restrict S
  let V := vol.real B
  let W := vol.real (Metric.closedBall 0 2)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  let _ : IsFiniteMeasure θ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact ((isCompact_closedBall (0 : Space3) 1).prod (isCompact_closedBall (0 : Space3) 1)).measure_lt_top⟩
  have hθ : θ.real univ = V ^ 2 := by
    dsimp only [θ, S, μ, Measure.real, V]
    rw [Measure.restrict_apply_univ, Measure.prod_prod, ENNReal.toReal_mul, pow_two]
  refine ⟨4 * V * (3 * W * V ^ 2 + C), by positivity, ?_⟩
  intro η hη σ D _ G hG hSize hSupport hOverlap
  let f (p : Space3 × Space3) := vol.real (lateVelocityBad η σ p)
  let P := 4 * V * D ^ 4
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨hf, hfBound⟩ := hBox η hη σ
  have hfInt : Integrable f θ := hf
  have hBase : Integrable (fun p => 3 * W * η + f p) θ := (integrable_const _).add hfInt
  have hMajor (p : Space3 × Space3) : ‖G p‖ ^ 2 ≤ P * (3 * W * η + f p) := by
    rw [pow_two]
    calc
      _ ≤ (V * D ^ 2) * (2 * (2 * D ^ 2) * (3 * W * η + f p)) :=
        mul_le_mul (hSize p) (hOverlap p) (norm_nonneg _) (mul_nonneg hV (sq_nonneg _))
      _ = _ := by dsimp only [P]; ring
  have hzero : ∀ᵐ p ∂μ, p ∉ S → ‖G p‖ ^ 2 = 0 := .of_forall fun p hp => by
    have hOutside : 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ := by
      by_cases h₁ : ‖p.1‖ ≤ 1
      · exact Or.inr (lt_of_not_ge fun h₂ =>
          hp ⟨mem_closedBall_zero_iff.mpr h₁, mem_closedBall_zero_iff.mpr h₂⟩)
      · exact Or.inl (lt_of_not_ge h₁)
    simp [hSupport p hOutside]
  have hSqInt : Integrable (fun p => ‖G p‖ ^ 2) θ := by
    refine (hBase.const_mul P).mono' (hG.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖G p‖)] using hMajor p
  calc
    _ = ∫ p, ‖G p‖ ^ 2 ∂θ := (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ ≤ ∫ p, P * (3 * W * η + f p) ∂θ := integral_mono hSqInt (hBase.const_mul P) hMajor
    _ = P * ((3 * W * η) * V ^ 2 + ∫ p, f p ∂θ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hfInt, integral_const, hθ, smul_eq_mul]
      ring
    _ ≤ P * (3 * W * η * V ^ 2 + C * η) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hfBound _) hP
    _ = _ := by dsimp only [P]; ring

end QG.Scalar.Scattering
