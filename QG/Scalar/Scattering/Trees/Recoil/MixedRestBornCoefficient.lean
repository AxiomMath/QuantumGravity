import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialTransfer
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialPlusPlus
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialPlusCross
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialCrossPlus
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialCrossCross

/-! The unnormalized polynomial and normalized real common-plane coefficients. -/
namespace QG.Scalar.Scattering.MixedRestBornJet
open ScalarModel MixedRestBornPolynomial

theorem common_plane_value (r : ℝ) (p q : Bool) :
    value r (1 / 2) p q = target r p q := by
  apply real_value_of_dense
  cases p <;> cases q
  · exact CrossCross.value_eq_target
  · exact CrossPlus.value_eq_target
  · exact PlusCross.value_eq_target
  · exact PlusPlus.value_eq_target

/-- The unit-invariant-mass mixed scalar–tensor coefficient at the canonical
common-plane momenta for every positive real half-angle parameter. -/
theorem common_plane_coefficient (c : Constants) {r : ℝ} (hr : 0 < r) (p q : Bool) :
    tree c ((2 * diameter r)⁻¹ • momenta r) (normalizedMode r p q) =
      ((c.vertex ^ 2 * sign p q / (4 * r ^ 2) : ℝ) : ℂ) :=
  unit_mass_coefficient_of_value c hr p q (common_plane_value r p q)

end QG.Scalar.Scattering.MixedRestBornJet
