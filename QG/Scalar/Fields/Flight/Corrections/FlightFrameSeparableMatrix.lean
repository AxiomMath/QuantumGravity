import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlockCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCoefficient

/-! The full principal matrix is a finite angular polynomial on
the stationary graph. Every spatial coefficient has a known flat
value, also for the cross terms of the quadratic polynomial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_separable_matrix {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let H := fun t x => baseDensityValues c (y t) (B.lift (y t)) x
      ∀ i j, FlightFrameSeparable I
        (fun t x k => (flightFramePlaneMatrix c (H t x) (fun a => k a) i j : ℂ))
        (fun k => (flightFramePlaneMatrix c flatValues (fun a => k a) i j : ℂ)) := by
  let D := fun i j k l H => flightFramePlaneBlock c H i j k l
  have h (i j k l) := flight_frame_block_coefficient c i j k l
  have hall := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l =>
      flight_frame_graph_coefficient (E := E) B (D i j k l) (h i j k l).1 (h i j k l).2
  filter_upwards [hall] with r hr
  intro I y hy hcoords H i j
  have hD (k l) : FlightFrameAtInfinity I (fun t x => D i j k l (H t x))
      (D i j k l flatValues) := hr i j k l hy hcoords
  have hN (k : Axis) : ContDiff ℝ ∞ (fun w : Space3 => (w k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj k : Space3 →L[ℝ] ℝ).contDiff
  have hP (k l) : FlightFrameSeparable I
      (fun t x w => (w k : ℂ) * (w l : ℂ) * (D i j k l (H t x) : ℂ))
      (fun w => (w k : ℂ) * (w l : ℂ) * (D i j k l flatValues : ℂ)) :=
    (FlightFrameSeparable.momentum ((hN k).mul (hN l)).contDiffOn).mul (.spatial (hD k l))
  have hSum : FlightFrameSeparable I
      (fun t x w => ∑ k, ∑ l, (w k : ℂ) * (w l : ℂ) * (D i j k l (H t x) : ℂ))
      (fun w => ∑ k, ∑ l, (w k : ℂ) * (w l : ℂ) * (D i j k l flatValues : ℂ)) :=
    .sum Finset.univ fun k _ => .sum Finset.univ fun l _ => hP k l
  apply hSum.congr <;> intros <;>
    simp only [flight_frame_plane_block,Complex.ofReal_sum,Complex.ofReal_mul,D]

end QG.Scalar.Fields
