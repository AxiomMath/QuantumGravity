import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourierScalar
import QG.Boson.PlaneSquare.Geometry
import QG.Geometry.Hamiltonian.KineticRay
import QG.Geometry.Hamiltonian.VertexFields
import QG.Scalar.Fields.Returns.Laws.MixedScalarFourier

/-! The two differentiated scalar legs in the mixed cubic term. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Geometry
open private transform_testD from QG.Scalar.Fields.Returns.Laws.MixedScalarFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The tensor and two scalar factors with the two angular derivatives
written as momentum coordinates. -/
def pulseFourierMixed (z : Label) (k : Shell 3) : ℂ :=
  (∑ i, ∑ j, fourierSlice z.1 (k 0) (tt i j) * ((k 1 i * k 2 j : ℝ) : ℂ)) *
    fourierSlice z.1 (k 1) sc * fourierSlice z.1 (k 2) sc

private def pulseMixedTest (z : Label) (i j : Axis) (p : Space3 × Space3) : ℂ :=
  transform (z.1.1.val i j) p.1 * transform (testD i z.1.2) p.2 *
    transform (testD j z.1.2) (-p.1-p.2)

private theorem pulseMixed_plane (z : Label) (p : Space3 × Space3) :
    (∑ i, ∑ j, pulseMixedTest z i j p) = -pulseFourierMixed z (planeTriple p) := by
  simp only [pulseMixedTest, pulseFourierMixed, transform_testD, Finset.sum_mul,
    ← Finset.sum_neg_distrib, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change transform (z.1.1.val i j) p.1 *
      (Complex.I * (p.2 i : ℂ) * transform z.1.2 p.2) *
      (Complex.I * ((-p.1-p.2) j : ℂ) * transform z.1.2 (-p.1-p.2)) =
    -(transform (z.1.1.val i j) p.1 * ((p.2 i : ℂ) * ((-p.1-p.2) j : ℂ)) *
      transform z.1.2 p.2 * transform z.1.2 (-p.1-p.2))
  linear_combination (transform (z.1.1.val i j) p.1 * (p.2 i : ℂ) * ((-p.1-p.2) j : ℂ) *
    transform z.1.2 p.2 * transform z.1.2 (-p.1-p.2)) * Complex.I_sq

/-- The two differentiated scalar legs contribute a minus sign to the
angular Fourier formula for the mixed vertex. -/
theorem pulseFourierMixed_integral (z : Label) :
    Integrable (fun x => gradPair (tensorAt z.1.1 x) (fun i => partialD z.1.2 i x)) ∧
      Integrable (fun p => pulseFourierMixed z (planeTriple p)) ∧
      ((∫ x, gradPair (tensorAt z.1.1 x) (fun i => partialD z.1.2 i x) : ℝ) : ℂ) =
        -(((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ) * ∫ p, pulseFourierMixed z (planeTriple p) := by
  let P (i j : Axis) (x : Space3) :=
    z.1.1.val i j x * testD i z.1.2 x * testD j z.1.2 x
  let Q := pulseMixedTest z
  let A : ℂ := (((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ)
  have hP (i j : Axis) : Integrable (P i j) :=
    (pulseFourier_triple (z.1.1.val i j) (testD i z.1.2) (testD j z.1.2)).1
  have hQ (i j : Axis) : Integrable (Q i j) :=
    (pulseFourier_triple (z.1.1.val i j) (testD i z.1.2) (testD j z.1.2)).2.1
  have hPQ (i j : Axis) : ((∫ x, P i j x : ℝ) : ℂ) = A * ∫ p, Q i j p :=
    (pulseFourier_triple (z.1.1.val i j) (testD i z.1.2) (testD j z.1.2)).2.2
  have hPlane : (fun p => ∑ i, ∑ j, Q i j p) = fun p => -pulseFourierMixed z (planeTriple p) :=
    funext (pulseMixed_plane z)
  have hQsum : Integrable (fun p => ∑ i, ∑ j, Q i j p) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hQ i j
  rw [hPlane] at hQsum
  change Integrable (fun x => ∑ i, ∑ j, P i j x) ∧ _ ∧
    ((∫ x, ∑ i, ∑ j, P i j x : ℝ) : ℂ) = -A * ∫ p, pulseFourierMixed z (planeTriple p)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hP i j,
    hQsum.neg.congr (Filter.Eventually.of_forall fun _ => neg_neg _), ?_⟩
  calc
    _ = A * ∫ p, ∑ i, ∑ j, Q i j p := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hP i j),
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hQ i j),
        Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hP i j),
        integral_finsetSum _ (fun j _ => hQ i j), Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hPQ i j)
    _ = _ := by
      rw [hPlane, integral_neg]
      ring

end QG.Scalar.Dynamics.Radiation
