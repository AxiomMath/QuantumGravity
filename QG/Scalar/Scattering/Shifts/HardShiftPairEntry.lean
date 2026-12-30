import QG.Scalar.Scattering.Shifts.HardShiftPairOperator
import QG.Canonical.LowerClock

/-! Exact matrix entries of the two-to-three block and its skew
adjoint insertion in the realized Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {B : ℝ}

theorem hardShiftPairOperator_inner (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    (u v : x.H.E) :
    ⟪v, hardShiftPairOperator p hB hsmall u⟫_ℂ =
      LowerClock.shiftPair (hardShiftData c hB hsmall)
        (invariant c (x.F.wave 2 u)) (invariant c (x.F.wave 3 v)) := by
  rw [← (x.F.inner v (hardShiftPairOperator p hB hsmall u)).tsum_eq, tsum_eq_single 3]
  · exact Boson.sectorInner_congr (ae_cartesian_invariant c (x.F.wave 3 v)).symm
      (hardShiftPairOperator_wave p hB hsmall u)
  · intro m hm
    rw [Boson.sectorInner_congr EventuallyEq.rfl (hardShiftPairOperator_other p hB hsmall hm.symm u)]
    simp [sectorInner]

def hardShiftPairSkew (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2) : Op x.H :=
  let T := hardShiftPairOperator p hB hsmall
  T - T.adjoint

theorem hardShiftPairSkew_adjoint (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2) :
    (hardShiftPairSkew p hB hsmall).adjoint = -hardShiftPairSkew p hB hsmall := by
  simp [hardShiftPairSkew, neg_sub]

theorem hardShiftPairSkew_inner (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    (u v : x.H.E) :
    let b := LowerClock.shiftPair (hardShiftData c hB hsmall)
    ⟪v, hardShiftPairSkew p hB hsmall u⟫_ℂ =
      b (invariant c (x.F.wave 2 u)) (invariant c (x.F.wave 3 v)) -
        conj (b (invariant c (x.F.wave 2 v)) (invariant c (x.F.wave 3 u))) := by
  dsimp only
  rw [hardShiftPairSkew, sub_apply, inner_sub_right,
    (hardShiftPairOperator p hB hsmall).adjoint_inner_right, ← inner_conj_symm (hardShiftPairOperator p hB hsmall v) u,
    hardShiftPairOperator_inner, hardShiftPairOperator_inner]

end QG.Scalar.Scattering
