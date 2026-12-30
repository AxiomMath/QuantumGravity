import QG.Scalar.Fields.Flight.Columns.FlightFrameTestParts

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

theorem flight_frame_flux {ι : Type} [Fintype ι] {w : Amp} (hw : SmoothEnergy w)
    (d : TestAux) (hd : compactAux d) (p : ι → Function3)
    (hp : ∀ i, (∃ j : Component, p i = position w j ∨ p i = velocity w j) ∨
      ∃ q : AuxiliarySlot, p i = auxiliarySlot (testAux d) q)
    (a : ι → Axis → 𝓢(Space3, ℝ)) :
    let f := fun x => ∑ i, ((∑ k, partialD (a i k) k x) * p i x +
      ∑ k, a i k x * partialD (p i) k x)
    Integrable f ∧ (∫ x, f x) = 0 := by
  intro f
  let F (i : ι) (k : Axis) (x : Space3) :=
    partialD (a i k) k x * p i x + a i k x * partialD (p i) k x
  have hTest (i : ι) (k : Axis) := flight_frame_test_parts hw d hd (hp i) k (a i k)
  have hF (i : ι) (k : Axis) : Integrable (F i k) :=
    (hTest i k).2.2.1.add (hTest i k).2.1
  have hZero (i : ι) (k : Axis) : (∫ x, F i k x) = 0 := by
    simp only [F, integral_add (hTest i k).2.2.1 (hTest i k).2.1,
      (hTest i k).2.2.2, add_neg_cancel]
  have hEq : f = fun x => ∑ i, ∑ k, F i k x := by
    funext x
    simp only [f, F, Finset.sum_mul, Finset.sum_add_distrib]
  have hSum (i : ι) : Integrable (fun x => ∑ k, F i k x) :=
    integrable_finsetSum _ fun k _ => hF i k
  rw [hEq]
  refine ⟨integrable_finsetSum _ (fun i _ => hSum i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hSum i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hF i k)]
  exact Finset.sum_eq_zero fun k _ => hZero i k

end QG.Scalar.Fields
