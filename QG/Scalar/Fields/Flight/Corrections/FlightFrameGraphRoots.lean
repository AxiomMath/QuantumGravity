import QG.Scalar.Fields.Flight.Corrections.FlightFrameAtInfinity
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRootCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCoefficient

/-! The two powers of the spatial scale in the inverse, and
the reciprocal characteristic speed in the adjustment. -/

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

open QG.Geometry.Hamiltonian

def flightFrameRoot (H : DensityValues) : ℝ :=
  Real.sqrt (Real.sqrt (H.metric 0 0))

theorem flight_frame_graph_roots {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp},
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let H := fun t x => baseDensityValues c (y t) (B.lift (y t)) x
      let ψ := fun t x => flightFrameRoot (H t x)
      FlightFrameAtInfinity I ψ 1 ∧
      FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1 ∧
      FlightFrameAtInfinity I (fun t x => (ψ t x)^2 / (1+(H t x).lapseCorrection)) 1 := by
  let A := fun H => (flightFrameRoot H)⁻¹
  let L := fun H : DensityValues => (1+H.lapseCorrection)⁻¹
  have hc (F) (hF : F ∈ ({flightFrameRoot,A,L} : Set (DensityValues → ℝ))) :=
    flight_frame_root_coefficient c F hF
  have h (F) (hF : F ∈ ({flightFrameRoot,A,L} : Set (DensityValues → ℝ))) :=
    flight_frame_graph_coefficient (E := E) B F (hc F hF).1 (hc F hF).2
  filter_upwards [h flightFrameRoot (by simp),h A (by simp),h L (by simp)] with r hψ hA hL
  intro I y hy hcoords H ψ
  have h₀ : flightFrameRoot flatValues = 1 := by
    change Real.sqrt (Real.sqrt 1) = 1
    simp
  have hd : FlightFrameAtInfinity I ψ 1 := by
    rw [← h₀]
    exact hψ hy hcoords
  have hi : FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1 := by
    have h₁ : A flatValues = 1 := by simp [A,h₀]
    rw [← h₁]
    exact hA hy hcoords
  have hl : FlightFrameAtInfinity I (fun t x => L (H t x)) 1 := by
    have h₁ : L flatValues = 1 := by simp [L,flatValues]
    rw [← h₁]
    exact hL hy hcoords
  refine ⟨hd,hi,((hd.mul hd).mul hl).congr ?_ (by simp)⟩
  intro t _
  funext x
  simp only [div_eq_mul_inv,pow_two,L]

end QG.Scalar.Fields
