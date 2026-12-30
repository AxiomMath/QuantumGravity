import QG.Scalar.Laboratory.Communication.Offers.ScaledFollows
import QG.Scalar.Laboratory.Communication.Controllers.UniformDial
import QG.Scalar.Laboratory.Communication.Offers.UnitController
import QG.Scalar.Laboratory.Communication.Offers.PresetScale
import QG.Scalar.Laboratory.Controls.PacketEnvelopes

/-! The position allowance is uniform over the stage and the actual
normalized packet width for a fixed carried dial. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.Timing
open ScalarModel.Lab (Forty Program)
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- The two position hypotheses shared by the main and trial
physical-centre estimates. -/
def PositionBudget {j : ℕ} {w : Field x} {ι : Type} {A : OscFrame w ι}
    (U : StockBand A j ε) (η : ℝ) : Prop :=
  ∃ L₀ : ℝ,
    (∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖) ∧
    2 * ENNReal.ofReal (η ^ 2) +
      ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) ≤ ENNReal.ofReal (ε ^ 2)

/-- Narrowing the normalized packet pays the remaining position
allowance, with one width threshold for all stocks carrying this drive. -/
theorem UnitController.positionBudget (K : UnitController E₀ install₀ F₀ P R η r)
    (h : 2 * η ^ 2 < ε ^ 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ (hξ : 0 < ξ), ξ ≤ ξ₀ →
      ∀ {j : ℕ} {w : Field x} {ι : Type} {A : OscFrame w ι} (U : StockBand A j ε),
        U.E = QG.Scalar.Laboratory.packetEnvelopes ξ hξ →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d → PositionBudget U η := by
  obtain ⟨L₀, _, hLip⟩ := uniform_dialAt_lipschitz (PresetScale.unit_fock E₀) K.conjugate
  let moment := momentBound (QG.Scalar.Laboratory.packetEnvelopes 1 zero_lt_one) 2
  have hMoment : 0 ≤ moment := by
    unfold moment momentBound
    exact Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => by positivity
  let price := 200 * L₀ ^ 2 * moment
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  let slack := ε ^ 2 - 2 * η ^ 2
  have hSlack : 0 < slack := sub_pos.mpr h
  have hMax : 0 < max 1 price := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 (slack / max 1 price), lt_min zero_lt_one (div_pos hSlack hMax), ?_⟩
  intro ξ hξ hSmall j w ι A U hE hDrive
  have hOne := le_trans hSmall (min_le_left _ _)
  have hSq : ξ ^ 2 ≤ ξ := by
    nlinarith only [mul_nonneg hξ.le (sub_nonneg.mpr hOne)]
  have hCost : price * ξ ^ 2 ≤ slack := calc
    _ ≤ max 1 price * ξ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ ≤ max 1 price * ξ := mul_le_mul_of_nonneg_left hSq hMax.le
    _ ≤ _ := by
      rw [mul_comm]
      exact (le_div_iff₀ hMax).mp (hSmall.trans (min_le_right _ _))
  refine ⟨L₀, fun X Y => ?_, ?_⟩
  · rw [hDrive]
    exact hLip j X Y
  · have hEq : 200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2 = price * ξ ^ 2 := by
      rw [hE]
      change 200 * L₀ ^ 2 * ξ ^ 2 * moment = price * ξ ^ 2
      unfold price
      ring
    rw [hEq, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hPrice (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [slack] at hCost; linarith only [hCost])

end QG.Scalar.Measurements.Laboratory
