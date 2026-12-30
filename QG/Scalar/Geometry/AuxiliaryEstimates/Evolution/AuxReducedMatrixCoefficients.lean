import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedSymmetrizer

/-! Entrywise coefficients of the real symmetrized reduced wave system. -/

noncomputable section
open Matrix QG.ScalarModel

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Entries of the time matrix on the velocity and three gradient rates. -/
def reducedTimeCoefficient (z : ReducedComponent → ℝ) (a b : Index) : ℝ :=
  Fin.cases (Fin.cases (-reducedInverse z 0 0) (fun _ => 0) b)
    (fun i => Fin.cases 0 (fun j => reducedInverse z i.succ j.succ) b) a

/-- Entries of the symmetric principal matrix after multiplication by the
original time matrix. -/
def reducedUndividedPrincipal (z : ReducedComponent → ℝ) (i : Axis) (a b : Index) : ℝ :=
  Fin.cases (Fin.cases (reducedInverse z i.succ 0 + reducedInverse z 0 i.succ)
    (fun j => reducedInverse z i.succ j.succ) b)
    (fun j => Fin.cases (reducedInverse z j.succ i.succ) (fun _ => 0) b) a

theorem analyticAt_reducedTimeCoefficient (a b : Index) :
    AnalyticAt ℝ (fun z => reducedTimeCoefficient z a b) 0 := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [reducedTimeCoefficient, Fin.cases_zero, Fin.cases_succ]
  · exact (analyticAt_reducedInverse 0 0).fun_neg
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_reducedInverse _ _

theorem analyticAt_reducedUndividedPrincipal (i : Axis) (a b : Index) :
    AnalyticAt ℝ (fun z => reducedUndividedPrincipal z i a b) 0 := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [reducedUndividedPrincipal, Fin.cases_zero, Fin.cases_succ]
  · exact (analyticAt_reducedInverse i.succ 0).fun_add (analyticAt_reducedInverse 0 i.succ)
  · exact analyticAt_reducedInverse _ _
  · exact analyticAt_reducedInverse _ _
  · exact analyticAt_const

theorem reducedTimeCoefficient_symm (z : ReducedComponent → ℝ)
    (hz : (reducedInverse z).IsSymm) (a b : Index) :
    reducedTimeCoefficient z a b = reducedTimeCoefficient z b a := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [reducedTimeCoefficient, Fin.cases_zero, Fin.cases_succ]
  exact hz.apply _ _

theorem reducedUndividedPrincipal_symm (z : ReducedComponent → ℝ)
    (hz : (reducedInverse z).IsSymm) (i : Axis) (a b : Index) :
    reducedUndividedPrincipal z i a b = reducedUndividedPrincipal z i b a := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [reducedUndividedPrincipal, Fin.cases_zero, Fin.cases_succ]
  · exact hz.apply _ _
  · exact hz.apply _ _

theorem reducedTimeCoefficient_flat (a b : Index) :
    reducedTimeCoefficient 0 a b = if a = b then 1 else 0 := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp [reducedTimeCoefficient, reducedInverse_zero, Matrix.diagonal_apply]
  exact Ne.symm (Fin.succ_ne_zero _)

theorem reducedUndividedPrincipal_time_row (z : ReducedComponent → ℝ)
    (ht : reducedInverse z 0 0 ≠ 0) (i : Axis) (v : WaveRates) :
    (∑ b, reducedUndividedPrincipal z i 0 b * Fin.cases v.1 v.2 b) =
      -reducedInverse z 0 0 * (reducedSpaceAction z i v).1 := by
  unfold reducedSpaceAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  induction b using Fin.cases <;>
    simp only [reducedUndividedPrincipal, reducedPrincipal, Fin.cases_zero, Fin.cases_succ] <;>
      field_simp

theorem reducedUndividedPrincipal_gradient_row (z : ReducedComponent → ℝ) (i a : Axis)
    (v : WaveRates) :
    (∑ b, reducedUndividedPrincipal z i a.succ b * Fin.cases v.1 v.2 b) =
      ∑ b : Axis, reducedTimeCoefficient z a.succ b.succ * (reducedSpaceAction z i v).2 b := by
  rw [Fin.sum_univ_succ]
  simp [reducedUndividedPrincipal, reducedTimeCoefficient, reducedSpaceAction, mul_ite,
    Finset.sum_ite_eq']

end QG.Scalar.Geometry.AuxiliaryPrice
