import QG.Scalar.Fields.Flight.Columns.FlightFrameTestParts
import QG.Scalar.Geometry.Dirichlet.PerturbNearby

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped SchwartzMap

local notation "TestRow" => 𝓢(Space3, ℝ)

def flightFrameGauge (t : TestRow) (a : Axis → TestRow) (b : Axis → Axis → TestRow) :
    Component → Function3
  | .inl (i,j) => fun x => kr i j * t x + partialD (a j) i x + (b i j x - b j i x)
  | .inr _ => 0

open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby

theorem flight_frame_gauge {w : Amp} (hw : SmoothEnergy w)
    {p : Component → Function3} (hp : p = position w ∨ p = velocity w)
    (t : TestRow) (a : Axis → TestRow) (b : Axis → Axis → TestRow) :
    let f := fun x => ∑ i, flightFrameGauge t a b i x * p i x
    Integrable f ∧ (∫ x, f x) = 0 := by
  intro f
  have hZero : compactAux (0 : TestAux) := by
    change QG.ScalarModel.variation (0 : Aux)
    exact variation_zero
  have hTest (i j : Axis) :=
    flight_frame_test_parts hw (0 : TestAux) hZero (u := p (tt i j))
      (.inl ⟨tt i j, hp.elim (fun h => .inl (congrFun h _)) (fun h => .inr (congrFun h _))⟩)
      i (a j)
  have hGrad (i j : Axis) := (hTest i j).2.2.1
  have hFlux (i j : Axis) := (hTest i j).2.1
  have hSym : ∀ i j, p (tt i j) = p (tt j i) := by
    rcases hp with rfl | rfl
    · exact fun i j => (Energy.tensor_fields_symm hw i j).1
    · exact fun i j => (Energy.tensor_fields_symm hw i j).2
  have hTrace : ∀ x, ∑ i, p (tt i i) x = 0 := by
    rcases hp with rfl | rfl
    · exact position_tt_trace hw
    · exact (free_transverse hw).2.2.1
  have hDiv : ∀ j x, ∑ i, partialD (p (tt i j)) i x = 0 := by
    rcases hp with rfl | rfl
    · exact (free_transverse hw).2.1
    · exact (free_transverse hw).2.2.2
  have hTracePart (x : Space3) : (∑ i, ∑ j, kr i j * t x * p (tt i j) x) = 0 := by
    calc
      _ = t x * (∑ i, p (tt i i) x) := by simp [kr, ite_mul, Finset.mul_sum]
      _ = 0 := by rw [hTrace x, mul_zero]
  have hSkewPart (x : Space3) :
      (∑ i, ∑ j, (b i j x - b j i x) * p (tt i j) x) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => b j i x * p (tt i j) x)]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hSym i j]
  have hF : f = fun x => ∑ j, ∑ i, partialD (a j) i x * p (tt i j) x := by
    funext x
    simp only [f, Fintype.sum_sum_type, Fintype.sum_prod_type, flightFrameGauge, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib]
    simp only [tt] at hTracePart hSkewPart ⊢
    rw [hTracePart, hSkewPart, zero_add, add_zero, Finset.sum_comm]
  have hParts (i j : Axis) : (∫ x, partialD (a j) i x * p (tt i j) x) =
      -(∫ x, a j x * partialD (p (tt i j)) i x) := by
    simpa only [neg_neg] using (congrArg Neg.neg (hTest i j).2.2.2).symm
  rw [hF]
  refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hGrad i j, ?_⟩
  calc
    _ = ∑ j, ∑ i, ∫ x, partialD (a j) i x * p (tt i j) x := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hGrad i j)]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => hGrad i j
    _ = -(∑ j, ∑ i, ∫ x, a j x * partialD (p (tt i j)) i x) := by
      simp_rw [hParts, Finset.sum_neg_distrib]
    _ = 0 := by
      have hFluxSum (j : Axis) : (∑ i, ∫ x, a j x * partialD (p (tt i j)) i x) = 0 := by
        rw [← integral_finsetSum _ (fun i _ => hFlux i j)]
        simp only [← Finset.mul_sum, hDiv, mul_zero, integral_zero]
      simp only [hFluxSum, Finset.sum_const_zero, neg_zero]

end QG.Scalar.Fields
