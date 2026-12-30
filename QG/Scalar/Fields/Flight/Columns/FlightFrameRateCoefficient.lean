import QG.Scalar.Fields.Flight.Columns.FlightFrameSourceCoefficient
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientWord
import QG.Scalar.Geometry.Dirichlet.RateExpansion

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}


theorem FlightFrameCoefficient.sum {ι : Type*} (s : Finset ι)
    {a : ι → E → Function3} (h : ∀ i ∈ s, FlightFrameCoefficient I (a i)) :
    FlightFrameCoefficient I (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (FlightFrameCoefficient.zero (I := I))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem flight_frame_rate_coefficient {c : Constants} (B : StationaryEnergy c) (hI : IsOpen I)
    {y : E → Amp} (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : RateIndex) :
    FlightFrameCoefficient I (fun t x => (baseDensityRates c (y t) (B.lift (y t)) x).entry i) := by
  obtain ⟨hAux, hFree⟩ := flight_frame_source_coefficient B hI hy hcoords
  have hSpatial {v : E → Function3} (hv : FlightFrameCoefficient I v)
      (t : E) (ht : t ∈ I) : ContDiff ℝ ∞ (v t) :=
    contDiffOn_univ.mp (hv.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => show (t, z) ∈ I ×ˢ univ from ⟨ht, hz⟩))
  let a := fun t => B.lift (y t)
  have hU : FlightFrameCoefficient I (fun t => (a t).1.1) := hAux (false, none)
  have hY (j : Axis) : FlightFrameCoefficient I (fun t => (a t).1.2 j) :=
    hAux (false, some j)
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · refine (((hU.diff hI k).scale (kr i j)).add
      (((hFree (tt i j)).1.diff hI k).scale c.kappa)).congr ?_
    intro t ht
    funext x
    change partialD (fun z => (1 + (a t).1.1 z) * kr i j +
      c.kappa * position (y t) (tt i j) z) k x = _
    have hu := ((hSpatial hU t ht).differentiable (by simp) x).hasFDerivAt
    have hq := ((Energy.position_smooth (hy t ht).2 (tt i j)).differentiable
      (by norm_num) x).hasFDerivAt
    have hd := DFunLike.congr_fun
      ((((hu.const_add 1).mul_const (kr i j)).add (hq.const_mul c.kappa)).fderiv) (axis k)
    change partialD (fun z => (1 + (a t).1.1 z) * kr i j +
      c.kappa * position (y t) (tt i j) z) k x = _ at hd
    rw [hd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, smul_apply, partialD]
  · have hDiv : FlightFrameCoefficient I
        (∑ k : Axis, fun t => partialD ((a t).1.2 k) k) :=
      FlightFrameCoefficient.sum Finset.univ (fun k _ => (hY k).diff hI k)
    refine (((((hFree (tt i j)).2.scale c.kappa⁻¹).add ((hY j).diff hI i)).add
      ((hY i).diff hI j)).add (hDiv.scale (-(2 / 3 * kr i j)))).congr ?_
    intro t ht
    funext x
    change velocity (y t) (tt i j) x / c.kappa + partialD ((a t).1.2 j) i x +
      partialD ((a t).1.2 i) j x - 2 / 3 * kr i j * (∑ k, partialD ((a t).1.2 k) k x) = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_mul_inv,
      sub_eq_add_neg, neg_mul, mul_comm (c.kappa⁻¹)]
  · exact (hFree sc).2
  · exact (hFree sc).1.diff hI i
  · exact (hAux (true, none)).diff hI i
  · exact (hAux (true, some j)).diff hI i

end QG.Scalar.Fields
