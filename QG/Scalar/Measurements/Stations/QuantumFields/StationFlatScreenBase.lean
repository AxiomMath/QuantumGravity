import QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight
import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiPullback
import QG.Scalar.Measurements.Area.Traces.TensorTrace
import QG.Scalar.Measurements.Area.Traces.ScalarTrace
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut

/-! Free first variations on the original vacuum face. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock tangentMix)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private freeVariationTensor flatBlock_pair from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private seedBondi_pair_lie from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiPullback
open private flatFaceVacuum_pair flatFaceMetricPair_add from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {θ : ℝ} {z : Amp}

private theorem stationFlatScreen_position (w : Label)
    (hw : amplitude c.hbar w =ᵐ[volume] z) (p : Four) (i : Component) :
    position (freeFlight p.1 (energyData c w)) i p.2 =
      position (freeFlight p.1 (toEnergy c z)) i p.2 := by
  have he : freeFlight p.1 (energyData c w) =ᵐ[volume] freeFlight p.1 (toEnergy c z) := by
    filter_upwards [hw] with k hk
    funext a
    simp only [freeFlight, energyData, toEnergy, weightedAmp, hk]
  have hn := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae he
  unfold position inverseReal
  congr 2
  apply integral_congr_ae
  filter_upwards [he, hn] with k hk hm
  change freeFlight p.1 (energyData c w) (-k) = freeFlight p.1 (toEnergy c z) (-k) at hm
  simp only [realMate, hk, hm]

private theorem stationFlatScreen_ward_metric (B : StationaryEnergy c) (hB : e.lift = B.lift)
    (D : Diamond e b 0) (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z) :
    (faceWardVariation D w).1 = freeVariationTensor c z := by
  funext p
  change deriv (fun a => metricPath c e.lift (e.flow (energyData c (0 + a • w))) p) 0 = _
  have h := (flatMark_metricFlight e B hB w p).deriv
  simp_rw [stationFlatScreen_position w hw] at h
  exact h

private theorem stationFlatScreen_ward_scalar (D : Diamond e b 0)
    (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z) (p : Four) :
    (faceWardVariation D w).2 p = position (freeFlight p.1 (toEnergy c z)) sc p.2 := by
  change deriv (fun a => scalarPath (e.flow (energyData c (0 + a • w))) p) 0 = _
  rw [(flatMark_scalarFlight e w p).deriv, stationFlatScreen_position w hw]

private theorem stationFlatScreen_moved_pair
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (D : Diamond e b 0)
    (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z) {ξ : Four → Four}
    {p : Four} (hξ : DifferentiableAt ℝ ξ p) (v u : Four) :
    metricPair ((movePoints D.g D.field (faceWardVariation D w) ξ).1 p) v u =
      metricPair (freeVariationTensor c z p) v u +
        minkowski (fderiv ℝ ξ p v) u + minkowski v (fderiv ℝ ξ p u) := by
  have hg := (seedVacuum_diamondFields D rfl).1
  change metricPair ((faceWardVariation D w).1 p + lie D.g ξ p) v u = _
  rw [stationFlatScreen_ward_metric B hB D w hw, flatFaceMetricPair_add, hg,
    seedBondi_pair_lie hξ, flatFaceVacuum_pair, flatFaceVacuum_pair]
  simp [metricPair,add_assoc]

private theorem stationFlatScreen_chart (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,θ) 0) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioc 0 b, (0,r) ∈ D.patch ∧
      ∀ n : Space3, radialMap D.q (0,r) n = (b-r,r • n) ∧
        polarFrame D.q (0,r) n (0,1) 0 = (-1,n) ∧
        ∀ i : Axis, polarFrame D.q (0,r) n 0 (axis i) =
          r • ((0, axis i - n i • n) : Four) := by
  intro D r hr
  have hVac := P.vacuum_face hχ hz
  have ha := D.chart.2.1 (hVac.rim.symm ▸ hr)
  refine ⟨ha, fun n => ⟨?_, ?_, fun i => ?_⟩⟩
  · unfold radialMap
    rw [(hVac.incoming r (Ioc_subset_Icc_self hr)).1]
  · simpa using P.vacuum_patch_frame hχ hz (0,r) ha n (0,1) 0
  · rw [P.vacuum_patch_frame hχ hz (0,r) ha n 0 (axis i)]
    simp [EuclideanSpace.inner_eq_star_dotProduct, axis, dotProduct]

end QG.Scalar.Laboratory
