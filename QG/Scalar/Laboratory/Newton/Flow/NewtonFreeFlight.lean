import QG.Scalar.Fields.Peierls.WaitSecondVariation
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Exact free rotation in every weighted coordinate space. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X)
open private flightTwo flightTwo_hasDerivAt flightTwo_coordinates norm_flightSymbol
  from QG.Scalar.Fields.Peierls.WaitSecondVariation
open private coordinates_eq_of_xWeight_eq from QG.Scalar.Geometry.Flow.ScaleLimit

set_option autoImplicit false

private theorem weight_order_two (m : ℕ) (y : Amp) :
    xWeight 2 (xWeight m y) = xWeight (m + 2) y := by
  funext k
  simp only [xWeight, weightedAmp, smul_smul, pow_add, mul_comm]

private theorem coordinates_weight_zero (m : ℕ) (y : Amp) :
    coordinates 0 (xWeight m y) = coordinates m y := by
  apply coordinates_eq_of_xWeight_eq
  funext k
  simp [xWeight, weightedAmp]

private theorem weight_freeFlight (m : ℕ) (t : ℝ) (y : Amp) :
    xWeight m (freeFlight t y) = freeFlight t (xWeight m y) := by
  funext k i
  simp only [xWeight, weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul]
  ring

private theorem generator_weighted_flight (m : ℕ) (t : ℝ) (y : Amp) :
    freeFlight t (vectorField (xWeight m y)) = xWeight m (vectorField (freeFlight t y)) := by
  funext k i
  simp only [freeFlight, vectorField, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul]
  ring

/-- Free flight differentiates in every weighted coordinate space on smooth amplitudes. -/
theorem newton_free_flight_hasDerivAt {y : Amp} (hy : SmoothEnergy y) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => coordinates m (freeFlight s y))
      (coordinates m (vectorField (freeFlight t y))) t := by
  have hweight : X 2 (xWeight m y) := by
    rw [X, weight_order_two]
    exact hy (m + 2)
  have hcurve (s : ℝ) :
      flightTwo s (coordinates 2 (xWeight m y)) = coordinates m (freeFlight s y) := by
    rw [flightTwo_coordinates s hweight, phaseFreeFlight_coordinates s (lower_X (by decide) hweight).1,
      ← weight_freeFlight, coordinates_weight_zero]
  have hspeed :
      flightSpeed t (coordinates 2 (xWeight m y)) =
        coordinates m (vectorField (freeFlight t y)) := by
    rw [flightSpeed_coordinates t hweight, generator_weighted_flight, coordinates_weight_zero]
  have h := (flightTwo_hasDerivAt t).clm_apply (hasDerivAt_const t (coordinates 2 (xWeight m y)))
  simpa only [map_zero, add_zero, zero_add, hcurve, hspeed] using h

/-- The free rotation preserves each physical weighted norm. -/
theorem newton_free_flight_xNorm (m : ℕ) (t : ℝ) (y : Amp) :
    xNorm m (freeFlight t y) = xNorm m y := by
  rw [xNorm, weight_freeFlight, xNorm]
  generalize xWeight m y = v
  have hp : pairAmp (freeFlight t v) (freeFlight t v) = pairAmp v v := by
    apply integral_congr_ae
    refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
    let z := Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))
    have hz : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
      simp [show ‖z‖ = 1 from norm_flightSymbol t k]
    change conj (z * v k i) * (z * v k i) = _
    rw [map_mul, mul_mul_mul_comm, hz, one_mul]
  simp only [normAmp, hp]

end QG.Scalar.Laboratory
