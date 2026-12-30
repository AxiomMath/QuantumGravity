import QG.Scalar.Fields.Energy.Traces.RegularCoherentPhysical

/-! The native local energy quotient and its exact translation normalization. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.BH.FractionSymbol

variable {ι : Type*} [Fintype ι]

/-- Annular probe power (A) in the local energy fit. -/
def regularEnergyProbePower (probe : ι → Amp) (z : Amp) : ℝ :=
  ∑ i, ‖pairAmp (probe i) z‖ ^ 2

/-- The spatial normalization (D) of the local energy quotient. -/
def regularEnergyNormalization (probe : ι → Amp) (χ : ℝ → ℝ) (z : Amp) : ℝ :=
  ∫ y : Space3, χ (regularEnergyProbePower probe (DS.translate y z))

theorem regularEnergyNormalization_translate (probe : ι → Amp) (χ : ℝ → ℝ)
    (z : Amp) (a : Space3) :
    regularEnergyNormalization probe χ (DS.translate a z) =
      regularEnergyNormalization probe χ z := by
  simp only [regularEnergyNormalization, translate_add]
  exact integral_add_right_eq_self (μ := (volume : Measure Space3))
    (fun y => χ (regularEnergyProbePower probe (DS.translate y z))) a

/-- The quotient (B) prescribed on the native regular tube. -/
def regularEnergyLocalQuotient (probe : ι → Amp) (χ : ℝ → ℝ)
    (F E : Amp → ℝ) (z : Amp) : ℝ :=
  χ (regularEnergyProbePower probe z) / (regularEnergyProbePower probe z) ^ 2 *
    ((F z - E z) / regularEnergyNormalization probe χ z)

/-- The fitted energy uses the uncompressed exterior probe power and the
compressed argument of the localized quotient. -/
def regularNativeEnergySymbol (probe : ι → Amp) (E B : Amp → ℝ) (P : Amp → Amp)
    (z : Amp) : ℝ :=
  E z + ∫ y : Space3, (regularEnergyProbePower probe (DS.translate y z)) ^ 2 *
    B (P (DS.translate y z))

/-- Before finite rank compression the local partition recovers the energy on
every nonzero normalization orbit on which the two energy values are invariant. -/
theorem regularNativeEnergySymbol_uncompressed (probe : ι → Amp) (χ : ℝ → ℝ) (hχ : χ 0 = 0)
    (F E : Amp → ℝ) (z : Amp) (hD : regularEnergyNormalization probe χ z ≠ 0)
    (hF : ∀ y, F (DS.translate y z) = F z) (hE : ∀ y, E (DS.translate y z) = E z) :
    regularNativeEnergySymbol probe E (regularEnergyLocalQuotient probe χ F E) id z = F z := by
  have he (y : Space3) :
      (regularEnergyProbePower probe (DS.translate y z)) ^ 2 *
        regularEnergyLocalQuotient probe χ F E (DS.translate y z) =
        χ (regularEnergyProbePower probe (DS.translate y z)) *
          ((F z - E z) / regularEnergyNormalization probe χ z) := by
    rw [regularEnergyLocalQuotient, hF, hE, regularEnergyNormalization_translate]
    by_cases h : regularEnergyProbePower probe (DS.translate y z) = 0
    · simp [h, hχ]
    · field_simp
  unfold regularNativeEnergySymbol
  simp only [id_eq, he, integral_mul_const]
  change E z + regularEnergyNormalization probe χ z *
    ((F z - E z) / regularEnergyNormalization probe χ z) = F z
  field_simp
  ring

/-- Agreement of admissible extensions on the actual compressed, active
translations yields equality of the fitted energy on the same native input. -/
theorem regularNativeEnergySymbol_extension (probe : ι → Amp) (E B B' : Amp → ℝ) (P : Amp → Amp)
    (z : Amp) (h : ∀ y, regularEnergyProbePower probe (DS.translate y z) ≠ 0 →
      B (P (DS.translate y z)) = B' (P (DS.translate y z))) :
    regularNativeEnergySymbol probe E B P z = regularNativeEnergySymbol probe E B' P z := by
  unfold regularNativeEnergySymbol
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    by_cases ha : regularEnergyProbePower probe (DS.translate y z) = 0
    · simp [ha]
    · rw [h y ha]

end QG.Scalar.Fields
