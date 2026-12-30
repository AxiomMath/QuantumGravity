import QG.Scalar.BlackHoles.Records.Memory.Triangle

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Records (reassociateSplit_exists swapLegs)

set_option autoImplicit false

variable {H K Y Y₁ Y₂ K₁ K₂ I L : Hilbert}

/-- Expose each laboratory as a separate split of the common carrier. -/
theorem stationEquipmentSplits
    (R₁ : Split H K₁ Y₁) (R₂ : Split H K₂ Y₂)
    (E : Split K₁ K₂ K) (S : Split K I L) (R : Split H L Y)
    (z₁ : K₁.E) (hz₁ : ‖z₁‖ = 1) (z₂ : K₂.E) (hz₂ : ‖z₂‖ = 1)
    (z : I.E) (hz : ‖z‖ = 1) :
    ∃ (I₁ I₂ : Hilbert) (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y),
      (∃ u : I₁.E, ‖u‖ = 1) ∧ (∃ u : I₂.E, ‖u‖ = 1) ∧
      (∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X)) ∧
      (∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X)) ∧
      (∀ A, J₁.left.pull (R₁.right.pull A) = R.right.pull (S.left.pull (E.left.pull A))) ∧
      (∀ A, J₂.left.pull (R₂.right.pull A) = R.right.pull (S.left.pull (E.right.pull A))) := by
  obtain ⟨I₁, ⟨B₁⟩⟩ := hasSplit K₂ I
  obtain ⟨I₂, ⟨B₂⟩⟩ := hasSplit K₁ I
  obtain ⟨S₁, _, hS₁, _, _⟩ := reassociateSplit_exists E S B₁
  obtain ⟨S₂, _, hS₂, _, _⟩ := reassociateSplit_exists (swapLegs E) S B₂
  obtain ⟨C₁, _, _, hC₁Equipment, hC₁Field⟩ :=
    reassociateSplit_exists (swapLegs S₁) (swapLegs R) (swapLegs R₁)
  obtain ⟨C₂, _, _, hC₂Equipment, hC₂Field⟩ :=
    reassociateSplit_exists (swapLegs S₂) (swapLegs R) (swapLegs R₂)
  refine ⟨I₁, I₂, swapLegs C₁, swapLegs C₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨B₁.pair z₂ z, by simp only [pairNorm, hz₂, hz, mul_one]⟩
  · exact ⟨B₂.pair z₁ z, by simp only [pairNorm, hz₁, hz, mul_one]⟩
  · exact fun X => (hC₁Field X).symm
  · exact fun X => (hC₂Field X).symm
  · exact fun A => (hC₁Equipment A).trans (congrArg R.right.pull (hS₁ A))
  · exact fun A => (hC₂Equipment A).trans (congrArg R.right.pull (hS₂ A))

end QG.Scalar.Measurements.Stations
