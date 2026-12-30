import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.InverseForm
import QG.Scalar.Geometry.Dirichlet.PerturbNearby

/-! The flat density pairing on strong rates and its realization on tests. -/

noncomputable section
open Filter Matrix MeasureTheory
namespace QG.Scalar.Geometry
open QG.Geometry QG.Geometry.Hamiltonian QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

def flatValues : DensityValues := ⟨1, 0, 0⟩

def flatRateForm (c : Constants) (D E : DensityRates) : ℝ :=
  densityRatePair c flatValues D E + densityRatePair c flatValues E D

theorem flatConnection (v : Aux) (x : Space3) :
    connectionOfRates 1 (densityRatesDirection v x) = gradGamma v.1.1 x := by
  funext a i j
  simp [connectionOfRates, densityRatesDirection, gradGamma, Matrix.one_apply]
  ring

private theorem gradGamma_connPair (u v : Function3) (x : Space3) :
    connectionPair 1 (gradGamma u x) (gradGamma v x) = flatScalarPair u v x / 2 := by
  norm_num [connectionPair, gradGamma, flatScalarPair, Matrix.one_apply, kr, Axis, Fin.sum_univ_succ]
  ring

private theorem flatMomentum_trace (v : Aux) (x : Space3) :
    dot3 1 (densityRatesDirection v x).momentum = 0 := by
  norm_num [dot3, densityRatesDirection, longitudinal, divergence, Matrix.one_apply, kr, Axis,
    Fin.sum_univ_succ]
  ring

private theorem flatLie_pair (v w : Aux) (x : Space3) :
    dot3 (metricLieOfRates flatValues (densityRatesDirection v x))
      (densityRatesDirection w x).momentum = flatVectorPair v.2.2 w.1.2 x := by
  norm_num [dot3, metricLieOfRates, flatValues, densityRatesDirection, flatVectorPair,
    longitudinal, divergence, Matrix.one_apply, kr, Axis, Fin.sum_univ_succ]
  ring

private theorem flatFlux_pair (v w : Aux) (x : Space3) :
    (∑ i, connFlux 1 (gradGamma v.1.1 x) i * (densityRatesDirection w x).lapseGrad i) =
      -2 * flatScalarPair v.1.1 w.2.1 x := by
  simp only [gradGamma_connFlux, densityRatesDirection, flatScalarPair, Finset.mul_sum, mul_assoc]

private theorem flatRatePair (c : Constants) (v w : Aux) (x : Space3) :
    densityRatePair c flatValues (densityRatesDirection v x) (densityRatesDirection w x) =
      c.gamma * flatVectorPair v.1.2 w.1.2 x - flatScalarPair v.1.1 w.1.1 x / (2 * c.gamma) -
      (2 / c.gamma) * flatScalarPair v.1.1 w.2.1 x + flatVectorPair v.2.2 w.1.2 x := by
  have hP : dot3 (densityRatesDirection v x).momentum (densityRatesDirection w x).momentum =
      flatVectorPair v.1.2 w.1.2 x := rfl
  unfold densityRatePair
  simp only [show flatValues.metric = (1 : Mat3) from rfl, Matrix.det_one, Real.sqrt_one,
    inv_one, one_smul, show flatValues.lapseCorrection = 0 from rfl,
    show flatValues.shift = 0 from rfl, div_one, add_zero, one_mul,
    Matrix.mul_one, flatMomentum_trace, mul_zero, zero_div, sub_zero, flatConnection,
    gradGamma_connPair, hP, flatFlux_pair, flatLie_pair, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero]
  have hs (a : Aux) : (densityRatesDirection a x).scalarMomentum = 0 := rfl
  have hg (a : Aux) (i : Axis) : (densityRatesDirection a x).scalarGrad i = 0 := rfl
  simp only [hs, hg, mul_zero, zero_div, add_zero, Finset.sum_const_zero]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The symmetric flat rate pairing on the auxiliary jets is the actual
mixed vacuum density at every spatial point. -/
theorem flatRateForm_auxiliaryJets (c : Constants) (v w : Aux) (x : Space3) :
    flatRateForm c (ratesOfJet (auxiliaryJetAt v x)) (ratesOfJet (auxiliaryJetAt w x)) =
      flatMixedDensity c v w x := by
  have hs (u n : Function3) : flatScalarPair u n x = flatScalarPair n u x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hv (Y V : Vector3) : flatVectorPair Y V x = flatVectorPair V Y x :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [flatRateForm, ratesOfJet_at, flatRatePair, flatMixedDensity]
  rw [hs w.1.1 v.1.1, hs w.1.1 v.2.1, hv w.1.2 v.1.2, hv w.2.2 v.1.2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem baseDensityRates_zero_free (c : Constants) (v : Aux) (x : Space3) :
    baseDensityRates c 0 v x = densityRatesDirection v x := by
  have hm (i j : Axis) : (fun y => (Energy.data 0).metric c (Energy.potentials v) y i j) =
      fun y => kr i j + (kr i j • v.1.1) y := by
    funext y
    simp only [energyData_zero_fields, Fields.metric, Energy.potentials, Matrix.of_apply,
      Pi.zero_apply, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    ring
  have hG (k i j : Axis) : entryD ((Energy.data 0).metric c (Energy.potentials v)) k i j x =
      partialD v.1.1 k x * kr i j := by
    rw [entryD, hm]
    have h (f : Function3) (s : ℝ) : partialD (fun y => s + f y) k x = partialD f k x := by
      simp only [partialD, fderiv_const_add]
    rw [h]
    change partialD (fun y => kr i j * v.1.1 y) k x = _
    rw [partialD_scale, mul_comm]
  have hP : (Energy.data 0).momentum c (Energy.potentials v) x =
      (densityRatesDirection v x).momentum := by
    ext i j
    simp [energyData_zero_fields, Fields.momentum, Energy.potentials, densityRatesDirection,
      longitudinal, divergence]
  unfold baseDensityRates densityRates
  simp only [hP, hG]
  rw [energyData_zero_fields]
  simp only [densityRatesDirection, Pi.zero_apply, partialD_zero]
  rfl

namespace Dirichlet

@[simp] theorem fieldValues_zero (c : Constants) (x : Space3) : fieldValues c 0 x = flatValues := by
  have h : Matrix.of (fun i j => kr i j) = (1 : Mat3) := by
    ext i j
    simp [kr, Matrix.one_apply]
  simp only [fieldValues, flatValues, map_zero, add_zero, h]
  rfl

/-- All strong rates of a differentiable auxiliary test agree almost
everywhere with the canonical vacuum jet rates. -/
theorem fieldRate_test_ae (c : Constants) (b : TestAux) :
    ∀ᵐ x ∂volume, ∀ i, rateValue (fieldRate c i (0, includeAux 2 b)) x =
      (ratesOfJet (auxiliaryJetAt (testAux b) x)).entry i := by
  refine ae_all_iff.mpr fun i => ?_
  have he := fieldRate_ae c (y := 0) x_zero (includeAux 2 b) i
  simp only [coordinates_zero, realizeAux_test, baseDensityRates_zero_free] at he
  filter_upwards [he] with x hx
  simpa only [ratesOfJet_at] using hx

end Dirichlet

end QG.Scalar.Geometry
