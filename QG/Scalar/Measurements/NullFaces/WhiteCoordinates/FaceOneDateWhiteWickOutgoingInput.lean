import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingJets
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum

/-! The contracted reference is exactly the signed sum-frequency phase
of each coordinate of the original lift. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace
open QG.Boson QG.ScalarModel
open QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylHilbert
open QG.Scalar.Binding.PressureFillingWeylTraceRemainder
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum

namespace QG.Scalar.Laboratory

open private collarFourier from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum
open private translatedPair from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingJets

/-- Each lift coordinate uses the same input length and tube. The minus
sign is forced by the momentum `-k-p` of the contracted first slot. -/
theorem oneDate_whiteWick_firstLegSumInput (c : Constants) (cut : ShearCut)
    (a : Spins 3) (α β d K ℓ : ℝ) (h : ComponentSpace Component) (q : Space3 × Space3) :
    firstLeg (a 0) (fun k => actualSymbol c cut k a) (gatedCollarMomentum α β d K ℓ h) q =
      ∑ j : Component,
        whiteWickSumInput (-ℓ)
          (fun w => (((ℓ / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            (whiteWickPairSymbol c cut a w.1 w.2 *
              fillingTT_gate α β d ((ℓ / K) • (-w.1 - w.2)) (a 0) j))
          (h j) q := by
  classical
  have hc : planeTriple (-q.1 - q.2, q.1) =
      QG.Scalar.Evaporation.TerminalContractedPhase.translatedTriple (q.1+q.2,q.2) := by
    rw [translatedPair]
    funext i
    fin_cases i <;> simp [planeTriple]
    abel
  rw [firstLeg, hc, gatedCollarMomentum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : ∀ z : Space3,
      -2 * Real.pi * ⟪z, (ℓ / (2 * Real.pi)) • (-q.1 - q.2)⟫_ℝ =
        -⟪q.1+q.2, (-ℓ) • z⟫_ℝ := by
    intro z
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm z]
    simp only [inner_sub_right, inner_neg_right, inner_add_right]
    field_simp [Real.pi_ne_zero]
    ring
  have hF : 𝓕 (⇑(h j) : Space3 → ℂ) ((ℓ / (2 * Real.pi)) • (-q.1 - q.2)) =
      ∫ z, cis (-⟪q.1+q.2, (-ℓ) • z⟫_ℝ) * h j z := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [he, smul_eq_mul, cis, mul_comm Complex.I]
  rw [collarFourier, dilate, hF, whiteWickSumInput, whiteWickPairSymbol]
  ring

end QG.Scalar.Laboratory
