import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Integration.Splitting.RegisteredSpeciesCompression

/-! The signed species Hamiltonian acts from the field families into the group families. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields Scattering RegisteredSpeciesConversion
open RegisteredSpeciesCompression (PairDyads)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The paired actions of the two species' screened rows give the action of
the physical signed Hamiltonian with the original finite spectator sum. -/
theorem groupHamiltonian_of_rows {c : Constants} (x : Realized c) (D : PairDyads)
    {a : ℝ} (ha : 0 < a) (B : ℝ) (out : Bool)
    (hTT : ∀ n,
      FieldAction out (fieldFamilies x) (groupFamilies x)
        (hardFockCollision x.F (pairSpectatorTransfer D c a B n)) ∧
      FieldAction out (fieldFamilies x) (groupFamilies x)
        (hardFockCollision x.F (pairSpectatorTransfer D c a B n).adjoint))
    (hScalar : ∀ n,
      FieldAction out (fieldFamilies x) (groupFamilies x)
        (hardFockCollision x.F (ScalarConversion.stageSpectatorTransfer c ha B n)) ∧
      FieldAction out (fieldFamilies x) (groupFamilies x)
        (hardFockCollision x.F (ScalarConversion.stageSpectatorTransfer c ha B n).adjoint)) :
    FieldAction out (fieldFamilies x) (groupFamilies x)
      (stageFockHamiltonian D c x.F ha B) := by
  let act := FieldAction out (fieldFamilies x) (groupFamilies x)
  have hPair : act (pairFockTransfer D c x.F a B) := by
    unfold pairFockTransfer
    exact FieldAction.sum _ _ fun n _ => (hTT n).1.smul (pairBoseCoefficient n : ℂ)
  have hPairAdj : act (pairFockTransfer D c x.F a B).adjoint := by
    rw [pairFockTransfer_adjoint]
    exact FieldAction.sum _ _ fun n _ => (hTT n).2.smul (pairBoseCoefficient n : ℂ)
  have hTriple : act (ScalarConversion.stageFockTransfer c x.F ha B) := by
    unfold ScalarConversion.stageFockTransfer
    exact FieldAction.sum _ _ fun n _ => (hScalar n).1.smul (ScalarConversion.boseCoefficient n : ℂ)
  have hTripleAdj : act (ScalarConversion.stageFockTransfer c x.F ha B).adjoint := by
    rw [ScalarConversion.stageFockTransfer, map_sum]
    refine FieldAction.sum _ _ fun n _ => ?_
    rw [ScalarConversion.stageFockRow_adjoint]
    exact (hScalar n).2.smul (ScalarConversion.boseCoefficient n : ℂ)
  rw [stageFockHamiltonian, stageFockTransfer_adjoint, stageFockTransfer]
  exact (((hPair.add hTriple).sub (hPairAdj.add hTripleAdj)).smul Complex.I).smul
    (c.hbar * Real.pi / 2 : ℝ)


end QG.Scalar.Integration.RegisteredSplitting
