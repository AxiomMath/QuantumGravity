import QG.Scalar.Scattering.Trees.Recoil.RecoilArithmetic
import QG.Scalar.Scattering.Trees.Recoil.RecoilValue

namespace QG.Scalar.Scattering.RecoilCertificate
open RecoilArithmetic ScalarModel

/-- A coefficient comparison in the executable polynomial ring implies the
recoil law throughout the real parameter interval. -/
theorem recoil_of_dense_comparison
    (h : DensePoly.checkEq
      (recoilClearedValue DensePoly.variableX (DensePoly.const (1 / 2)) (DensePoly.const (1 / 4)))
      (recoilClearedTarget DensePoly.variableX (DensePoly.const (1 / 4))) = true)
    (c : Constants) : Recoil c := by
  apply recoil_of_cleared _ c
  intro r _
  let φ : DensePoly →+* ℝ := DensePoly.evalHom (Rat.castHom ℝ) r
  have hx : φ DensePoly.variableX = r := by
    simp [φ, DensePoly.eval_eq_eval₂]
  have hc (a : ℚ) : φ (DensePoly.const a) = (a : ℝ) := by
    simp [φ, DensePoly.eval_eq_eval₂]
  have he := congrArg φ (DensePoly.interpret_injective ((DensePoly.checkEq_eq_true _ _).mp h))
  simpa only [map_recoilClearedValue, map_recoilClearedTarget, hx, hc, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_one] using he

end QG.Scalar.Scattering.RecoilCertificate
