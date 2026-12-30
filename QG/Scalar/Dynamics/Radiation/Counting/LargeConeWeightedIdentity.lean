import QG.Scalar.Dynamics.Radiation.Counting.LargeConeWeightedFields
import QG.Geometry.Constraints.WittenFlux

/-! The Witten integral on a weighted Einstein solution with test spinor correction. -/

noncomputable section

open Matrix Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem cone_weighted_identity {c : Constants} (A : ConeFrame c) {z : Label} {p : Auxiliary 2}
    (hp : realizeAux p = weightedLift c z)
    (hc : Constraints c z (einsteinSolve c z)) (hr : RegularPotential (einsteinSolve c z))
    (hn : potentialNorm (einsteinSolve c z) < ∞)
    (u : Spinor) (f : SpinIndex → Test) :
    let q : FieldInput := (coordinates 2 (energyData c z), p)
    let v : ConeInput := ((q,u), fun r => includeScalar 2 (f r))
    FrameAtEnd (metric c z (einsteinSolve c z)) (A.F q) (A.e q) (piTensor c z (einsteinSolve c z)) →
    Integrable (A.density v) →
    (∫ x, A.density v x) = c.gamma / 4 * (adm c (einsteinSolve c z) * (u ⬝ᵥ u) -
      ∑ i, momentum3 z i * spinPair u (pauli i) u) := by
  intro q v H hDensity
  have hSpin : SpinEnd (coneSpinor v) u := by
    have hEq : coneSpinor v = spinAtEnd u (fun r => includeTest 8 0 (f r)) := by
      funext x r
      change u r + scalarValue x (includeScalar 2 (f r)) =
        u r + sobValue 7 0 (includeTest 8 0 (f r)) x
      rw [scalarValue_test, congrFun (sobValue_test 7 0 (f r)) x]
    rw [hEq]
    exact spinAtEnd_end u _
  have hWeighted : coneMetric c q = metric c z (einsteinSolve c z) ∧
      ∀ᵐ x ∂volume, coneMomentum c q x = piTensor c z (einsteinSolve c z) x ∧
        conePi c q x = z.2.2 x ∧ ∀ i : Axis, coneGrad c q i x = partialD z.1.2 i x :=
    cone_weighted_fields hp
  obtain ⟨hMetric, hFields⟩ := hWeighted
  let J := witCurrent c (metric c z (einsteinSolve c z)) (A.F q) (A.e q)
    (piTensor c z (einsteinSolve c z)) (coneSpinor v)
  have hDiv : A.density v =ᵐ[volume] divergence J := by
    filter_upwards [hFields] with x hx
    obtain ⟨hMomentum, hPi, hGradient⟩ := hx
    dsimp only [J]
    rw [wit_divergence hc H.toOrthoFrame H.volumeSmooth H.momentumSmooth hSpin.smooth x]
    simp only [ConeFrame.density, ConeFrame.U, ConeFrame.matter, show v.1.1 = q from rfl,
      witDerivative, frameStress, hMetric, hMomentum, hPi, hGradient]
    rfl
  have hFlux := wit_limit hc hr hn H hSpin
  calc
    (∫ x, A.density v x) = ∫ x, divergence J x := integral_congr_ae hDiv
    _ = _ := tendsto_nhds_unique (surface_limit hFlux.smooth (hDensity.congr hDiv)) hFlux.limit

end QG.Scalar.Dynamics.Radiation
