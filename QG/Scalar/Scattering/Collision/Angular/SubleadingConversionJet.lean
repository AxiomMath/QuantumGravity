import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionPlusPlus
import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionPlusCross
import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionCrossPlus
import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionCrossCross

/-! Exact quartic conversion between the two-tensor and two-scalar channels. -/

namespace QG.Scalar.Scattering.SubleadingConversionJet
open ScalarModel SubleadingConversionPolynomial
open MixedRestBornJet (diameter momenta sign)

theorem common_plane_value (r : ℝ) (p q : Bool) :
    value r (1 / 2) p q = target r p q := by
  apply real_value_of_dense
  cases p <;> cases q
  · exact CrossCross.value_eq_target
  · exact CrossPlus.value_eq_target
  · exact PlusCross.value_eq_target
  · exact PlusPlus.value_eq_target

/-- The common-plane conversion at unit vertex and with unnormalized tensor inputs. -/
theorem common_plane_raw_tree {r : ℝ} (hr : 0 < r) (p q : Bool) :
    tree unitVertexConstants (momenta r) (fun a => jetModeMap Complex.ofRealHom (rawMode p q a)) =
      ((2 * r ^ 2 * sign p q : ℝ) : ℂ) :=
  raw_tree_of_value hr p q (common_plane_value r p q)

/-- At unit invariant mass, with both tensor inputs normalized in their
common screen, the exact two-tensor to two-scalar tree coefficient. -/
theorem common_plane_coefficient (c : Constants) {r : ℝ} (hr : 0 < r) (p q : Bool) :
    tree c ((2 * diameter r)⁻¹ • momenta r) (normalizedMode p q) =
      ((c.vertex ^ 2 * (r ^ 2 / diameter r ^ 2) * sign p q / 4 : ℝ) : ℂ) :=
  unit_mass_coefficient_of_value c hr p q (common_plane_value r p q)

end QG.Scalar.Scattering.SubleadingConversionJet
