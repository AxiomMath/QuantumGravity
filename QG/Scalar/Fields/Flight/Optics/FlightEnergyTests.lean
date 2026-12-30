import QG.Scalar.Fields.Flight.Optics.FlightEquatorCarrier
import QG.Scalar.Fields.Flight.Optics.FlightEquatorContinuous
import QG.Scalar.Fields.Flight.Optics.FlightSmoothEquator
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeFlux

/-! Continuous realizations of compact-source readings on the smooth energy completion. -/

noncomputable section

open Filter Set
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Boson Canonical.Null QG.Scalar.Measurements.Stations
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- All compact-source readings extend to order two. For any smooth test
direction a single Green pair evaluates these extensions simultaneously. -/
theorem flight_energy_tests {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ δ : ℝ} {D : Diamond e b z}
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ)
    (W : StationEnergyFamily D true) :
    ∃ T : StationCompactSource D → Phase → ℝ, (∀ J, Continuous (T J)) ∧
      (∀ J w, T J (coordinates 2 (energyData c w)) =
        (pairAmp (amplitude c.hbar w) (W.incident J)).im) ∧
      ∀ v : Amp, SmoothEnergy v →
        ∃ K R A, Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
          ∀ J, 2*c.hbar*T J (coordinates 2 v) =
            stationEquatorForm D (A-R) (W.A J.slab-W.R J.slab) := by
  let U (J : StationCompactSource D) (y : Space3) :=
    boundaryLegendreDirection c D.g D.field (W.A J.slab-W.R J.slab) (0,y)
  have hStep (J : StationCompactSource D) :
      ∃ A : Phase → ℝ, Continuous A ∧ ∀ v : Amp, SmoothEnergy v →
        A (coordinates 2 v) = fullCanonicalForm
          (candidateRayVelocity c v (stationarySliceChartDirection B (energyData c z) v).2) (U J) := by
    obtain ⟨hg,hp,hφ,hπ,hK⟩ := flight_equator_carrier hτ hSlab hd W J
    exact flight_equator_continuous B _ (U J) hg hp hφ hπ hK
  choose F hc hF using hStep
  let T (J : StationCompactSource D) (q : Phase) := F J q / (2*c.hbar)
  have hEq (J : StationCompactSource D) {v : Amp} (hv : SmoothEnergy v) (Y : Source)
      (hY : ∀ r, boundaryLegendreDirection c D.g D.field Y (0,r) =
        candidateRayVelocity c v (stationarySliceChartDirection B (energyData c z) v).2 r) :
      2*c.hbar*T J (coordinates 2 v) = stationEquatorForm D Y (W.A J.slab-W.R J.slab) := by
    rw [show T J (coordinates 2 v) = F J (coordinates 2 v) / (2*c.hbar) from rfl,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero c.quantum.ne'), hF J v hv,
      stationEquatorForm, funext hY]
  refine ⟨T,fun J => (hc J).div_const _,?_,?_⟩
  · intro J w
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero c.quantum.ne')
      ((hEq J (Canonical.CarrierLabels.smoothLabels c w) _
        (stationEquator_label D B hLift hRadius w)).trans (stationEquatorForm_probe hτ hSlab hd W J w))
  · intro v hv
    obtain ⟨K,R,A,hR,hA,hY⟩ := flight_smooth_equator D B hLift hRadius hSlab hδ htime hsize hv
    exact ⟨K,R,A,hR,hA,fun J => hEq J hv (A-R) hY⟩

end QG.Scalar.Fields
