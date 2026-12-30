import QG.Scalar.Dynamics.Einstein.MarkedWords.SquareMoment
import QG.Scalar.Dynamics.Einstein.MarkedWords.UnderShell

/-! `sp:II:letters`. For synthesis and the two-removal estimate the upper bounds can be
taken at the maximal ordinary dyad A^(5/3) allowed by the price A. -/

noncomputable section
open Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

def SquareCap (c : Constants) (A : ℝ) (v : completedHilbert.E) : Prop :=
  (clippedSquareSpectrum completedSectors c.hbar).P (Iic A) v = v

def ClippedCaps (c : Constants) (K A : ℝ) (v : completedHilbert.E) : Prop :=
  ShiftCap c (K*A^(5/3 : ℝ)) v ∧ SquareCap c (K*A^(17/12 : ℝ)) v

end QG.Scalar.Dynamics.Radiation
