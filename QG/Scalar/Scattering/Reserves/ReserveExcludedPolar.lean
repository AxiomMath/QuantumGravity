import QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

/-! The retained polar after removing the common radial reserve from both
upper-cell projections. -/

noncomputable section
open QG.ScalarModel QG.Canonical

namespace QG.Canonical.UpperClock
open private fittedOverlap_source from QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

variable {H : Hilbert}

private theorem starProjection_cell {T : Op H} (hT : IsStarProjection T) :
    CellFrame.IsProjection T := ⟨hT.isSelfAdjoint, hT.isIdempotentElem.eq⟩

/-- The cell projection after removing its common subprojection. -/
theorem reserveExcludedProjection {T R : Op H}
    (hT : IsStarProjection T) (hR : IsStarProjection R) (hTR : T * R = R) :
    CellFrame.IsProjection (T - R) :=
  starProjection_cell (hR.sub_of_mul_eq_right hT hTR)

private theorem reserve_mul_cell {T R : Op H}
    (hT : IsStarProjection T) (hR : IsStarProjection R) (hTR : T * R = R) :
    R * T = R := by
  simpa only [star_mul, hT.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq] using congrArg star hTR

/-- The measured retained polar and its initial space supply the identities
required before the two unused reserve halves complete the cell map. -/
theorem reserveExcludedPolar_spec (X₁ X₂ R : Op H)
    (h₁ : IsStarProjection X₁) (h₂ : IsStarProjection X₂) (hR : IsStarProjection R)
    (h₁R : X₁ * R = R) (h₂R : X₂ * R = R) {a : ℝ} (ha : 0 < a) :
    let X := X₁ - R
    let Z := X₂ - R
    let hX := reserveExcludedProjection h₁ hR h₁R
    let hZ := reserveExcludedProjection h₂ hR h₂R
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    IsStarProjection Q ∧ X₁ * Q = Q ∧ Q * R = 0 ∧
      L.adjoint * L = Q ∧ X₂ * L = L ∧ R * L = 0 := by
  dsimp only
  let X := X₁ - R
  let Z := X₂ - R
  let hX := reserveExcludedProjection h₁ hR h₁R
  let hZ := reserveExcludedProjection h₂ hR h₂R
  let Q := goodOverlap X Z hX hZ a
  let L := fittedPartial X Z hX hZ a
  have hq : CellFrame.IsProjection Q := goodOverlap_projection X Z hX hZ a
  have hXQ : X * Q = Q := fittedOverlap_source X Z hX hZ ha
  have hZL : Z * L = L := fittedPartial_final_le X Z hX hZ a
  have hRR : R * R = R := hR.isIdempotentElem.eq
  have hRX : R * X = 0 := by
    simp only [X, mul_sub, reserve_mul_cell h₁ hR h₁R, hRR, sub_self]
  have hRZ : R * Z = 0 := by
    simp only [Z, mul_sub, reserve_mul_cell h₂ hR h₂R, hRR, sub_self]
  have hRQ : R * Q = 0 := by
    rw [← hXQ, ← mul_assoc, hRX, zero_mul]
  have hRL : R * L = 0 := by
    rw [← hZL, ← mul_assoc, hRZ, zero_mul]
  have hQR : Q * R = 0 := by
    simpa only [star_mul, hq.1.star_eq, hR.isSelfAdjoint.star_eq, star_zero] using congrArg star hRQ
  exact ⟨⟨hq.2, hq.1⟩,
    by simpa only [X, sub_mul, hRQ, sub_zero] using hXQ,
    hQR, fittedPartial_initial X Z hX hZ ha,
    by simpa only [Z, sub_mul, hRL, sub_zero] using hZL, hRL⟩

/-- Class reduction holds after the common subtraction for the same physical
class that reduces the trial, free and reserve projections. -/
theorem reserveExcludedPolar_commutes_class (X₁ X₂ R : Op H)
    (h₁ : IsStarProjection X₁) (h₂ : IsStarProjection X₂) (hR : IsStarProjection R)
    (h₁R : X₁ * R = R) (h₂R : X₂ * R = R) {a : ℝ} (ha : 0 < a)
    (C : Op H) (hC : IsStarProjection C)
    (hX₁C : Commute X₁ C) (hX₂C : Commute X₂ C) (hRC : Commute R C) :
    let X := X₁ - R
    let Z := X₂ - R
    let hX := reserveExcludedProjection h₁ hR h₁R
    let hZ := reserveExcludedProjection h₂ hR h₂R
    Commute (goodOverlap X Z hX hZ a) C ∧ Commute (fittedPartial X Z hX hZ a) C :=
  fittedPartial_commutes_class _ _ _ _ C hC (hX₁C.sub_left hRC) (hX₂C.sub_left hRC) ha

end QG.Canonical.UpperClock
