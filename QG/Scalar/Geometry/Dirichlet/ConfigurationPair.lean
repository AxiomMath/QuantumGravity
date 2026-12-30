import QG.Scalar.Geometry.Dirichlet.MomentumPair
import QG.Scalar.Geometry.Dirichlet.SpatialSpeed

/-! Pairing with a configuration test is the negative of the corresponding
momentum test applied to the Hamiltonian vector. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson.Labels

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem vectorField_smoothEnergy {g : Amp} (hg : SmoothEnergy g) :
    SmoothEnergy (vectorField g) :=
  fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hg (m + 1))).1)).1

private theorem configuration_vectorField (c : Constants) (q : Slice) :
    energyData c (q, 0) = vectorField (energyData c (0, q)) := by
  funext k i
  have hz : fourierSlice 0 k i = 0 := by
    rw [fourierSlice_component, map_zero, map_zero]
    rfl
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, Complex.real_smul,
    vectorField, hz, mul_zero, zero_add, add_zero, div_eq_mul_inv]
  linear_combination ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * ‖k‖ * fourierSlice q k i *
    (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ)⁻¹) * Complex.I_sq

private theorem configuration_pair_skew (c : Constants) (g : Amp) (q : Slice) :
    2 * (pairAmp g (energyData c (q, 0))).re =
      -(2 * (pairAmp (vectorField g) (energyData c (0, q))).re) := by
  rw [configuration_vectorField, vectorField_pair_skew]
  have hc := congrArg Complex.re (QG.Boson.pair_conj (vectorField g) (energyData c (0, q)))
  rw [Complex.conj_re] at hc
  rw [← hc, mul_neg]

/-- Configuration tests on every component are paired with the negative of
the tested velocity of the Hamiltonian vector. -/
theorem configuration_pair (c : Constants) {g : Amp} (hg : SmoothEnergy g) (q : Slice) :
    2 * (pairAmp g (energyData c (q, 0))).re =
      -(∑ i : Component, ∫ x, velocity (vectorField g) i x * sliceComponent i q x) := by
  rw [configuration_pair_skew, momentum_pair c (vectorField_smoothEnergy hg)]

/-- A pure scalar configuration label tests the scalar Hamiltonian force. -/
theorem scalar_configuration_pair (c : Constants) {g : Amp} (hg : SmoothEnergy g) (q : Test) :
    2 * (pairAmp g (energyData c ((0, q), (0, 0)))).re =
      -(∫ x, velocity (vectorField g) sc x * q x) := by
  change 2 * (pairAmp g (energyData c ((0, q), 0))).re = _
  rw [configuration_pair_skew]
  exact congrArg Neg.neg (scalar_momentum_pair c (vectorField_smoothEnergy hg) q)

end QG.Scalar.Geometry.Dirichlet
