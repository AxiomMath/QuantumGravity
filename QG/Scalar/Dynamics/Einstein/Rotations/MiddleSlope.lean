import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion

/-! Middle-band estimate as in `response_of_physical_insertions`. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion
open private responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private responseWordInsertionBound_of_suffixes from QG.Scalar.Fields.Probes.Moments.ResponseGraphCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

theorem response_mid_slope
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : FactorBounds f)
    (s : TestsAtMarks) (hs : FixedList s) :
    ∃ q C : ℝ, 0 ≤ q ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ v y : x.H.E,
      Graph (x.F.energy.power q) (x.F.scaling L v) y →
      ResponseWordInsertionBound w v (C * L ^ (3 / 2 : ℝ) * ‖y‖)
        (responseExperimentLetters w L s) := by
  obtain ⟨m, C, hC, hLab⟩ := response_mid_laboratory w a S B hx hF h hFactors s hs
  refine ⟨m, C, Nat.cast_nonneg m, hC, fun L hL v y hy => ?_⟩
  apply responseWordInsertionBound_of_suffixes
  intro front rear g hWord
  obtain ⟨front', rear', hActual, hRear⟩ := response_labSuffix w L s hWord
  rw [hRear, responseWordUnitary_append]
  exact hLab L hL front' rear' g hActual _ _ hy

end QG.Scalar.Fields
