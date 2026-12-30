import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilCharacter
import QG.Recognition.Fourier

/-! The spatial characters and their bounded actions for the registered line. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open private momentumSpectral momentumCoordinates_measurable from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private phase_comp from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilCharacter
open private boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false

/-- The negative-phase spatial characters are total in every finite scalar
momentum law. -/
def lineCharacters : TestsL2 Space3 Space3 := by
  refine characterTests (fun Y k => cis (-⟪Y, k⟫_ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro Y
    exact ⟨by unfold cis; fun_prop, 1, fun _ => (Complex.norm_exp_I_mul_ofReal _).le⟩
  · funext k
    simp [cis]
  · intro Y Z
    funext k
    simp only [Pi.mul_apply, inner_add_left, neg_add, cis, Complex.ofReal_add,
      mul_add, Complex.exp_add]
  · intro Y
    funext k
    simp [cis, inner_neg_left, ← Complex.exp_conj, map_mul]
  · intro ρ ν _ _ h
    apply Measure.ext_of_charFun
    funext Y
    have hphase (k : Space3) :
        cis (-⟪-Y, k⟫_ℝ) = Complex.exp ((↑⟪k, Y⟫_ℝ : ℂ) * Complex.I) := by
      rw [inner_neg_left, neg_neg, real_inner_comm Y, cis, mul_comm]
    simpa only [charFun_apply, hphase] using h (-Y)

variable {c : Constants}

/-- Bounded evaluation of a spatial character is the physical translation. -/
theorem lineCharacters_translate (x : Realized c) (Y : Space3) :
    (momentumSpectral x).bounded (lineCharacters.val Y) = Canonical.SpatialInput.translate x Y := by
  rw [momentumSpectral,
    marginalBounded _ (momentumCoordinates_measurable (c := c)) (lineCharacters.bb Y)]
  exact congrArg x.F.charge.bounded (phase_comp (c := c) Y)

/-- A shift of the momentum argument multiplies the translation by the
character at the shift. -/
theorem lineCharacters_shift (x : Realized c) (Y P : Space3) :
    (momentumSpectral x).bounded (lineCharacters.val Y ∘ (P + ·)) =
      lineCharacters.val Y P • Canonical.SpatialInput.translate x Y := by
  have hphase : lineCharacters.val Y ∘ (P + ·) = lineCharacters.val Y P • lineCharacters.val Y := by
    funext k
    change cis (-⟪Y, P + k⟫_ℝ) = cis (-⟪Y, P⟫_ℝ) * cis (-⟪Y, k⟫_ℝ)
    simp only [inner_add_right, neg_add, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [hphase, ← lineCharacters_translate x Y]
  apply ContinuousLinearMap.ext
  intro v
  exact boundedSmul (momentumSpectral x) (lineCharacters.val Y P) (lineCharacters.bb Y) v

end QG.Scalar.Integration.RegisteredClockBlocks
