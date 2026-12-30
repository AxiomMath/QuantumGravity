import QG.Scalar.Laboratory.NewtonPairSoft
import QG.Scalar.Laboratory.Newton.Localizers.NewtonScalarSoft
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSpectatorSoft

/-! Both signed Fock conversion rows on the simultaneous soft subspace. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields QG.Scalar.Integration.RegisteredSpeciesConversion

set_option autoImplicit false

/-- Include the original multiplicities, count cap, scalar and tensor
rows and their adjoints. The supplied tensor transfer is arbitrary. -/
theorem newton_soft_generator {H : Hilbert}
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    {c : Constants} {a B : ℝ} (ha : 0 < a) {S : Sectors H} {v : H.E}
    (hv : NewtonSoftLegs c B S v) :
    stageFockHamiltonian D c (S.fock c.hbar) ha B v = 0 := by
  have hPair (n : ℕ) := newton_spectator_soft (newton_pair_soft D c a B)
    (n := n) (pairSpectatorTransfer_read D c a B n) hv
  have hScalar (n : ℕ) := newton_spectator_soft (newton_scalar_soft c ha B)
    (n := n) (ScalarConversion.stageSpectatorTransfer_read c ha B n) hv
  have hForward : stageFockTransfer D c (S.fock c.hbar) ha B v = 0 := by
    simp only [stageFockTransfer, pairFockTransfer, ScalarConversion.stageFockTransfer,
      _root_.sum_apply, add_apply, pairFockRow, ScalarConversion.stageFockRow,
      _root_.smul_apply, fun n => (hPair n).1, fun n => (hScalar n).1, smul_zero,
      Finset.sum_const_zero, zero_add]
  have hReverse : (stageFockTransfer D c (S.fock c.hbar) ha B).adjoint v = 0 := by
    simp only [stageFockTransfer_adjoint, pairFockTransfer_adjoint,
      ScalarConversion.stageFockTransfer, _root_.map_sum, ScalarConversion.stageFockRow_adjoint,
      _root_.sum_apply, add_apply, _root_.smul_apply, ← hardFockCollision_adjoint,
      fun n => (hPair n).2, fun n => (hScalar n).2, smul_zero, Finset.sum_const_zero, zero_add]
  simp only [stageFockHamiltonian, _root_.smul_apply, sub_apply, hForward, hReverse,
    sub_zero, smul_zero]

end QG.Scalar.Laboratory
