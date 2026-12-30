import QG.Scalar.Fields.Transfers.MovingDistinguishedMassGate

/-! Ordered assembly of the two distinguished branches and the collision. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

variable {H : Hilbert}

/-- The blocks and diagonal gates in one shell of the ordered wait.
The upper angular gate is the identity. The hard count gate belongs
only to the collision term. -/
structure MovingOrderedWaitShell (H : Hilbert) where
  soft : Op H
  upper : Op H
  intermediate : Op H
  collision : Op H
  strongGuard : Op H
  massGate : Op H
  upperGuard : Op H
  intermediateGuard : Op H
  intermediateAngle : Op H
  hardProjection : Op H
  ordinaryWindow : Op H

namespace MovingOrderedWaitShell

variable (A : MovingOrderedWaitShell H)

/-- The complete soft and one-body expression between the mass gates. -/
def ordinary (r : ℝ) : Op H :=
  r • A.soft + A.upperGuard * A.upper * A.upperGuard +
    (A.intermediateAngle * A.intermediateGuard) * A.intermediate *
      (A.intermediateGuard * A.intermediateAngle)

/-- The shell interaction, with each endpoint factor in spectral order. -/
def interaction (r : ℝ) : Op H :=
  (A.strongGuard * A.massGate) * A.ordinary r * (A.massGate * A.strongGuard) +
    (A.hardProjection * A.ordinaryWindow) * A.collision * (A.ordinaryWindow * A.hardProjection)

theorem interaction_selfAdjoint (r : ℝ)
    (hSoft : IsSelfAdjoint A.soft) (hUpper : IsSelfAdjoint A.upper)
    (hInter : IsSelfAdjoint A.intermediate) (hCollision : IsSelfAdjoint A.collision)
    (hU : IsSelfAdjoint A.strongGuard) (hD : IsSelfAdjoint A.massGate)
    (hGa : IsSelfAdjoint A.upperGuard) (hGi : IsSelfAdjoint A.intermediateGuard)
    (hX : IsSelfAdjoint A.intermediateAngle) (hP : IsSelfAdjoint A.hardProjection)
    (hF : IsSelfAdjoint A.ordinaryWindow) :
    IsSelfAdjoint (A.interaction r) := by
  change star (A.interaction r) = A.interaction r
  simp only [interaction,ordinary,star_add,star_mul,star_smul,star_trivial,
    hSoft.star_eq,hUpper.star_eq,hInter.star_eq,hCollision.star_eq,
    hU.star_eq,hD.star_eq,hGa.star_eq,hGi.star_eq,hX.star_eq,hP.star_eq,hF.star_eq]
  noncomm_ring

/-- The physical dyadic shell support follows from the mass gate on
the first line and the hard projection on the collision line. -/
theorem interaction_support (r : ℝ) (P : Op H)
    (hU : Commute P A.strongGuard)
    (hD₁ : P * A.massGate = A.massGate) (hD₂ : A.massGate * P = A.massGate)
    (hP₁ : P * A.hardProjection = A.hardProjection)
    (hP₂ : A.hardProjection * P = A.hardProjection) :
    P * A.interaction r = A.interaction r ∧ A.interaction r * P = A.interaction r := by
  have hUD : P * (A.strongGuard * A.massGate) = A.strongGuard * A.massGate := by
    rw [← mul_assoc,hU.eq,mul_assoc,hD₁]
  have hDU : (A.massGate * A.strongGuard) * P = A.massGate * A.strongGuard := by
    rw [mul_assoc,← hU.eq,← mul_assoc,hD₂]
  constructor
  · simp only [interaction,mul_add,← mul_assoc,hP₁]
    rw [mul_assoc P A.strongGuard A.massGate,hUD]
  · simp only [interaction,add_mul]
    rw [mul_assoc _ _ P,hDU,mul_assoc _ _ P,mul_assoc A.ordinaryWindow _ P,hP₂]

private theorem sandwich_norm (L B R : Op H) : ‖L * B * R‖ ≤ ‖L‖*‖B‖*‖R‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The two active-energy prices enter independently. The count-limited
collision adds its own price and never multiplies a one-body price. -/
theorem interaction_norm {r : ℝ} (hr : 0 ≤ r) :
    ‖A.interaction r‖ ≤
      (‖A.strongGuard‖*‖A.massGate‖)^2 *
        (r*‖A.soft‖ + ‖A.upperGuard‖^2*‖A.upper‖ +
          (‖A.intermediateAngle‖*‖A.intermediateGuard‖)^2*‖A.intermediate‖) +
      (‖A.hardProjection‖*‖A.ordinaryWindow‖)^2*‖A.collision‖ := by
  have hOrd : ‖A.ordinary r‖ ≤
      r*‖A.soft‖ + ‖A.upperGuard‖^2*‖A.upper‖ +
        (‖A.intermediateAngle‖*‖A.intermediateGuard‖)^2*‖A.intermediate‖ := by
    unfold ordinary
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_of_nonneg hr]
      · exact (sandwich_norm _ _ _).trans_eq (by ring)
    · calc
        _ ≤ ‖A.intermediateAngle * A.intermediateGuard‖ * ‖A.intermediate‖ *
              ‖A.intermediateGuard * A.intermediateAngle‖ := sandwich_norm _ _ _
        _ ≤ (‖A.intermediateAngle‖*‖A.intermediateGuard‖) * ‖A.intermediate‖ *
              (‖A.intermediateGuard‖*‖A.intermediateAngle‖) := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
        _ = _ := by ring
  unfold interaction
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ‖A.strongGuard * A.massGate‖ * ‖A.ordinary r‖ *
          ‖A.massGate * A.strongGuard‖ := sandwich_norm _ _ _
      _ ≤ (‖A.strongGuard‖*‖A.massGate‖) *
           (r*‖A.soft‖ + ‖A.upperGuard‖^2*‖A.upper‖ +
            (‖A.intermediateAngle‖*‖A.intermediateGuard‖)^2*‖A.intermediate‖) *
           (‖A.massGate‖*‖A.strongGuard‖) := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_mul_le _ _
      _ = _ := by ring
  · calc
      _ ≤ ‖A.hardProjection * A.ordinaryWindow‖ * ‖A.collision‖ *
          ‖A.ordinaryWindow * A.hardProjection‖ := sandwich_norm _ _ _
      _ ≤ (‖A.hardProjection‖*‖A.ordinaryWindow‖) * ‖A.collision‖ *
          (‖A.ordinaryWindow‖*‖A.hardProjection‖) := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_mul_le _ _
      _ = _ := by ring

end MovingOrderedWaitShell

end QG.Scalar.Fields
