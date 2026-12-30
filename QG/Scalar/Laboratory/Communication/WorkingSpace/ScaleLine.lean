import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleWeyl
import QG.Scalar.Fields.Operators.ShiftPlane
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Stage prices and comparisons for a real line in amplitude space. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Fields
open private real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private theorem realLine_weighted {q : Amp} (hq : WeightedLabel q) (a : ℝ) :
    WeightedLabel (a • q) := by
  simpa only [real_smul_amp] using hq.smul (a : ℂ)

private theorem realLine_dilate (L a : ℝ) (q : Amp) :
    dilate L (a • q) = a • dilate L q := by
  simpa only [real_smul_amp] using dilate_smul_amp L (a : ℂ) q

private theorem realLine_budget {q : Amp} (hq : WeightedLabel q) (m : ℕ) {M : ℝ}
    (hqn : normAmp (weightAmp (labelWeight m) q) ≤ M/2) (a : ℝ) :
    normAmp (weightAmp (labelWeight m) (a • q)) ≤ M * (1 + |a|) := by
  have hq0 : 0 ≤ normAmp (weightAmp (labelWeight m) q) := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by linarith only [hq0, hqn]
  rw [weightAmp_real_smul, normAmp_real_smul a (hq m)]
  calc
    _ ≤ |a| * M :=
      mul_le_mul_of_nonneg_left (hqn.trans (half_le_self hM)) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_comm |a| M]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM

/-- The stage Weyl prices on an entire real line use the original
weighted norm of its direction. -/
theorem eventually_line_prices {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q : Amp}, Amplitude q → WeightedLabel q →
      normAmp (weightAmp (labelWeight (2*m+3)) q) ≤ (j : ℝ)/2 → ∀ a : ℝ,
      RowPrice (physicalSpectrum x S) m m ((j : ℝ)^d * (1+|a|)^(7*m))
        (unitaryOp (w.W (a • dilate (physicalS j) q))) ∧
      RowPrice (S.jointEnergy c.hbar 1) m m ((j : ℝ)^d * (1+|a|)^(7*m))
        (unitaryOp (S.displacement (a • q))) := by
  obtain ⟨d, hd⟩ := eventually_weyl_prices x A S B hx w m
  refine ⟨d, hd.mono ?_⟩
  intro j h q hq hqW hqn a
  simpa only [realLine_dilate] using h |a| (abs_nonneg _) _
    (line_valid hq a) (realLine_weighted hqW a) (realLine_budget hqW _ hqn a)

/-- One rapid error compares the two dilated line directions and
also compares the corrected direction to the original ordinary line. -/
theorem eventually_line_differences {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (w : Field x) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ {q' q : Amp}, Amplitude q' → Amplitude q → WeightedLabel q' → WeightedLabel q →
        normAmp (weightAmp (labelWeight 5) q) ≤ (j : ℝ)/2 →
        normAmp (weightAmp (labelWeight 3) (q'-q)) ≤ (physicalS j)⁻¹ → ∀ a : ℝ,
        RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) 1
          (δ j * (1+|a|)^7)
          (unitaryOp (w.W (a • dilate (physicalS j) q')))
          (unitaryOp (w.W (a • dilate (physicalS j) q))) ∧
        RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) 1
          (δ j * (1+|a|)^7)
          (unitaryOp (w.W (a • dilate (physicalS j) q')))
          (unitaryOp (S.displacement (a • q))) := by
  obtain ⟨δ, hRapid, hδ⟩ := eventually_weyl_differences x A S B hx w
  refine ⟨δ, hRapid, hδ.mono ?_⟩
  rintro j ⟨hNonneg, h⟩
  refine ⟨hNonneg, ?_⟩
  intro q' q hq' hq hq'W hqW hqn hqdiff a
  have hqSub : WeightedLabel (q'-q) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hq'W.add (hqW.smul (-1 : ℂ))
  have hqN : normAmp (weightAmp (labelWeight 3) (q'-q)) ≤ (2 * (physicalS j)⁻¹)/2 := by
    linarith only [hqdiff]
  have hSub : normAmp (weightAmp (labelWeight 3) (a • q' - a • q)) ≤
      2 * (physicalS j)⁻¹ * (1+|a|) := by
    rw [← smul_sub]
    exact realLine_budget hqSub 3 hqN a
  simpa only [realLine_dilate] using h |a| (abs_nonneg _) _ _
    (line_valid hq' a) (line_valid hq a) (realLine_weighted hq'W a) (realLine_weighted hqW a)
    (realLine_budget hqW 5 hqn a) hSub

end QG.Scalar.Measurements.Laboratory
