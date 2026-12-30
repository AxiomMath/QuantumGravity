import QG.Scalar.Laboratory.Communication.Apertures.BandReader
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference

/-! Comparison tests for a laboratory row and its adjoint. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants}

/-- An intermediate contraction compares the actual physical row with the
ordinary row, and its pullback commutes with the exterior displacement. -/
def RowTest (x : Realized c) (S : Sectors x.H) (j k : ℕ) (δ : ℝ) (W Q : Op x.H) : Prop :=
  ∃ W' : Op x.H, BandCommutes S (lowRegion x) (pullOp x.J W') ∧ ‖W'‖ ≤ 1 ∧
    RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) k δ W W' ∧
    RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) k δ W'
      (pullOp (S.scaling (physicalS j)) Q)

/-- Require the same graph order and error price for the primal and adjoint
comparisons. Each comparison supplies its own commuting contraction. -/
def RowTests (x : Realized c) (S : Sectors x.H) (j k : ℕ) (δ : ℝ) (W Q : Op x.H) : Prop :=
  RowTest x S j k δ W Q ∧ RowTest x S j k δ W.adjoint Q.adjoint

end QG.Scalar.Measurements.Laboratory
