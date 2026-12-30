import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockColumn
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveFree
import QG.Scalar.Scattering.Delay.DelayQuarticFree
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts

/-! The labelled hard Fock column and its adjoint use the original
field packets and free phase. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Scattering
open private fieldTrialPort_actions from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
open private collisionOriginalFree_symm from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveFree
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option autoImplicit false

variable {c : Constants}

/-- The physical sector column and its adjoint carry the split field
families to and from their labelled momentum packets. -/
theorem hardFockColumn_actions (x : Realized c) (k : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldTrialPackets (dm k) c measurable_fst)
      (hardFockColumn x.F k) ∧
    FieldAction out (fieldTrialPackets (dm k) c measurable_fst) (fieldFamilies x)
      (hardFockColumn x.F k).adjoint := by
  apply fieldTrialPort_actions x measurable_fst (hardFockColumn x.F k) (Equiv.refl (Fin k)) out
  · intro E hm he t v
    have hWave := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins k)))).ae
      (fieldSectorPhase_wave x hm he t v).1
    filter_upwards [hardFockColumn_ae x.F k (fieldSectorPhase x hm t v),
      hardFockColumn_ae x.F k v, hWave] with p hIn hOut hPhase
    rw [hIn, hOut, hPhase, Pi.smul_apply, smul_eq_mul]
    rfl
  · intro n hn e v t
    apply Lp.ext
    have hWave := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins k)))).ae
      (e.other x v t hn.symm)
    filter_upwards [hardFockColumn_ae x.F k (e.family x v t), Lp.coeFn_zero ℂ 2 (dm k),
      hWave] with p hColumn hZero hOther
    rw [hColumn, hZero]
    exact congrFun hOther p.2

/-- Adjunction sends the labelled singleton free orbit to the physical
free orbit at the same signed time. -/
theorem hardFockColumn_adjoint_free (x : Realized c) (k : ℕ) (t : ℝ) (u : Lp ℂ 2 (dm k)) :
    (hardFockColumn x.F k).adjoint (hardSpectatorOriginalFree c k t u) =
      x.F.free t ((hardFockColumn x.F k).adjoint u) := by
  let A := hardFockColumn x.F k
  let W := hardSpectatorOriginalFree c k (-t)
  have h : A.comp (x.F.free (-t)) = W.toLinearIsometry.toContinuousLinearMap.comp A :=
    ContinuousLinearMap.ext (hardFockColumn_free k c x.F (-t))
  have hAdj := congrArg ContinuousLinearMap.adjoint h
  have hW : W.toLinearIsometry.toContinuousLinearMap.adjoint =
      W.symm.toLinearIsometry.toContinuousLinearMap := W.adjoint_eq_symm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    delay_free_adjoint (x := x), neg_neg, hW] at hAdj
  have hu := DFunLike.congr_fun hAdj u
  change x.F.free t (A.adjoint u) =
    A.adjoint ((hardSpectatorOriginalFree c k (-t)).symm u) at hu
  rw [collisionOriginalFree_symm, neg_neg] at hu
  exact hu.symm

end QG.Scalar.Integration.RegisteredSplitting
