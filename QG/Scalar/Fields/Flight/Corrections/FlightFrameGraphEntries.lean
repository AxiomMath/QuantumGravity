import QG.Scalar.Fields.Flight.Corrections.FlightFrameAtInfinity
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameValueDerivatives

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


open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_graph_entries {c : Constants} (B : StationaryEnergy c) (u v : ValueCoordinates) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      ∀ i j : RateIndex,
        let f := fun w => rateEntry c (DensityValues.ofCoords w) i j
        let H := fun t x => (baseDensityValues c (y t) (B.lift (y t)) x).coords
        FlightFrameAtInfinity I (fun t x => f (H t x)) (f flatValues.coords) ∧
        FlightFrameAtInfinity I (fun t x => fderiv ℝ f (H t x) u) (fderiv ℝ f flatValues.coords u) ∧
        FlightFrameAtInfinity I (fun t x => fderiv ℝ f (H t x) v) (fderiv ℝ f flatValues.coords v) ∧
        FlightFrameAtInfinity I (fun t x => fderiv ℝ (fderiv ℝ f) (H t x) u v)
          (fderiv ℝ (fderiv ℝ f) flatValues.coords u v) := by
  let Good (r : ℝ) (F : ValueCoordinates → ℝ) :=
    ∀ {J : Set E} {y : E → Amp},
      (∀ t ∈ J, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) J) →
      FlightFrameAtInfinity J (fun t x => F (baseDensityValues c (y t) (B.lift (y t)) x).coords)
        (F flatValues.coords)
  have hGraph (F : ValueCoordinates → ℝ)
      (hF : ContinuousAt F flatValues.coords ∧ Coefficient (fun z x => F (fieldValues c z x).coords)) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Good r F := by
    have hCoords (w : ValueCoordinates) : (DensityValues.ofCoords w).coords = w := by
      rcases w with ⟨a, b, d⟩
      rfl
    exact flight_frame_graph_coefficient (E := E) B (F ∘ DensityValues.coords)
      (by simpa only [Function.comp_apply, hCoords] using hF.1) hF.2
  have hAll : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : RateIndex,
      let f := fun w => rateEntry c (DensityValues.ofCoords w) i j
      Good r f ∧ Good r (fun z => fderiv ℝ f z u) ∧ Good r (fun z => fderiv ℝ f z v) ∧
        Good r (fun z => fderiv ℝ (fderiv ℝ f) z u v) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    let f (w : ValueCoordinates) := rateEntry c (DensityValues.ofCoords w) i j
    have h := flight_frame_value_derivatives c i j u v
    have hSwap := flight_frame_value_derivatives c i j v u
    exact (hGraph f (h f (by simp [f]))).and
      ((hGraph (fun z => fderiv ℝ f z u) (hSwap _ (by simp [f]))).and
        ((hGraph (fun z => fderiv ℝ f z v) (h _ (by simp [f]))).and
          (hGraph (fun z => fderiv ℝ (fderiv ℝ f) z u v) (h _ (by simp [f])))))
  filter_upwards [hAll] with r hr
  intro I y hy hcoords i j
  obtain ⟨h₀, hu, hv, huv⟩ := hr i j
  exact ⟨h₀ hy hcoords, hu hy hcoords, hv hy hcoords, huv hy hcoords⟩

end QG.Scalar.Fields
