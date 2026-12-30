import QG.Scalar.Measurements.Stations.Variation.StationChangeInvariant
import QG.Scalar.Measurements.Stations.Variation.StationChangeVelocity
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeWard

/-! Read the first optical derivative in the original gauge, on the equator. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The Bondi move is used just to evaluate the field equation. Both
slots in the resulting radial expression are from the original variation. -/
theorem stationChange_original {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D →
    ∀ (w : Label) (H : Harmonics) (m : ModeIndex), m.type = .odd →
      let h := (faceWardVariation D w).1
      let T := fun y => seedProjectedOddShear D H m h y / y.2^2
      ∀ {p : QuotientPoint} {Q : QuotientPoint → QuotientPoint} {ρ : ℝ}
        {Y : QuotientPoint → ℝ}, Q p ∈ D.patch → DifferentiableAt ℝ Q p →
        fderiv ℝ Q p (1,0) = (-ρ,0) →
        fderiv ℝ Q p (0,1) = (-ρ,ρ * (D.V (Q p) / (Q p).2)) →
        Y =ᶠ[𝓝 p] (stationProbeCurl D H m h) ∘ Q →
        let a := Q p
        let u := fderiv ℝ Q p (0,1)
        DifferentiableAt ℝ T a ∧
        stationWaveTime Y 1 p =
          -(Real.sqrt (angular m / (angular m-2)) / Real.sqrt (c.gamma*c.hbar)) *
            (angular m-2) * a.2 * (stationProbeMixed D H m h u a - fderiv ℝ T a u) := by
  intro D E w H m hm h T p Q ρ Y ha hQ hs hr he a u
  obtain ⟨J,R,A,hR,hA,hW⟩ := E.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  let v := movePoints D.g D.field (A-R) V.ξ
  let Z := seedMasterOddField D H m v.1
  let B := fun q => seedProjectedOddShear D H m (A-R).1 q / q.2^2
  let X := fun q => seedProjectedOddShear D H m v.1 q / q.2^2
  let U := seedMasterReadOddShift D H m v.1
  have hEq : (A-R).1 = h := congrArg Prod.fst hW
  have hT : T = B := by dsimp only [T,B]; rw [hEq]
  have hLeaf := P.stationProbeLeaf hχ hz hR hA V H m hm
  have hNear : Y =ᶠ[𝓝 p] Z ∘ Q := by
    apply he.trans
    rw [← hEq]
    filter_upwards [hQ.continuousAt.eventually (D.chart.1.eventually_mem ha)] with q hq
    exact hLeaf hq
  have hVel : stationWaveTime Y 1 p = stationWaveTime (Z ∘ Q) 1 p := by
    have hLine : Tendsto (fun s => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).continuousAt
    rw [stationWaveTime_succ,stationWaveTime_succ,stationWaveTime_zero,stationWaveTime_zero]
    exact (hNear.comp_tendsto hLine).deriv_eq
  obtain ⟨hB,hK⟩ := stationChange_invariant P hχ hz hR hA V H m hm a ha
  have hForm : stationProbeMixed D H m h u a - fderiv ℝ T a u =
      ρ * U a - fderiv ℝ X a u := by
    rw [hT,← hEq,hK]
    have h₁ : u.1 = -ρ := congrArg Prod.fst hr
    rw [h₁, neg_mul,neg_neg]
  have hReg := (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge ha H m).2.2.2.2.2
  have hX : DifferentiableAt ℝ X a := hReg.1.differentiableAt (by decide)
  have hU : ContDiffAt ℝ 3 U a := hReg.2
  have hRad := P.signedGreen_seedMasterOddMixed hχ hz hR hA V.gauge V.bondi ha H m hm
  have hDef := ((P.signedGreen_seedMasterOddField hχ hz hR hA V.gauge V.bondi
    V.metricSmooth V.metric H m hm).2.1 a ha).1
  refine ⟨hT.symm ▸ hB,?_⟩
  rw [hVel,hForm]
  exact stationChange_velocity D ha hQ hs hr hX hU hRad hDef

end QG.Scalar.Measurements.Stations
