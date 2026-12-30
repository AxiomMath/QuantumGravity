import QG.Scalar.Measurements.Stations.Variation.StationMomentumGenerator
import QG.Scalar.Measurements.Stations.Variation.StationMomentumTransverse
import QG.Scalar.Fields.Peierls.WaitChartConstraintPair
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

/-! The actual momentum row on the scalar seed. No restriction on the label
is used in passing from gauge orthogonality to the longitudinal equation. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.Geometry (longitudinal partialD_continuous)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Measurements.Stations

open Fields (stationarySliceChartDirection stationarySlice_compactGaugePair)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin (rimSeed_stationary_radial)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

variable {c : Constants} {χ : Test} {θ : Param} {z : Label}

/-- The momentum of the label ray at the equator of the seed. -/
def stationMomentumRate (E : StationaryEnergy c) (z w : Label) : Metric3 :=
  candidateRayMomentumRate c (energyData c w)
    (stationarySliceChartDirection E (energyData c z) (energyData c w)).2

theorem stationMomentum_decomposition (v : Amp) (p : Auxiliary 2) (x : Space3) (i j : Axis) :
    candidateRayMomentumRate c v p x i j =
      velocity v (tt i j) x / c.kappa + radialLongitudinal (realizeAux p).1.2 x i j := by
  simp only [candidateRayMomentumRate, Canonical.Energy.data, Matrix.of_apply, longitudinal,
    radialLongitudinal, QG.Geometry.divergence]
  ring

private theorem momentumLongitudinal_continuous (p : Auxiliary 2) (i j : Axis) :
    Continuous (fun x => radialLongitudinal (realizeAux p).1.2 x i j) := by
  have hd (a b : Axis) : Continuous (partialD ((realizeAux p).1.2 a) b) :=
    partialD_continuous (realizeAux_contDiff_one p _ (auxiliarySlot_mem _ (false,some a))) b
  exact ((hd i j).add (hd j i)).sub (continuous_const.mul
    (continuous_finsetSum _ fun a _ => hd a a))

theorem stationMomentum_continuous (E : StationaryEnergy c) (z w : Label) (i j : Axis) :
    Continuous (fun x => stationMomentumRate E z w x i j) := by
  simp only [stationMomentumRate, stationMomentum_decomposition]
  exact ((Canonical.Energy.velocity_smooth (Canonical.CarrierLabels.smoothLabels c w) _).continuous.div_const
    c.kappa).add (momentumLongitudinal_continuous _ _ _)

private theorem momentumRay_trace {v : Amp} (hy : SmoothEnergy v)
    (p : Auxiliary 2) (x : Space3) :
    (candidateRayMomentumRate c v p x).IsSymm ∧ (candidateRayMomentumRate c v p x).trace = 0 := by
  let T := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
  have hT : SpatialTT T := velocity_spatialTT hy _
  have he : candidateRayMomentumRate c v p x = T x + radialLongitudinal (realizeAux p).1.2 x := by
    ext i j
    rw [stationMomentum_decomposition, Matrix.add_apply]
    simp only [T,Matrix.of_apply,div_eq_inv_mul]
  rw [he,Matrix.trace_add,hT.trace,radialLongitudinal_trace,zero_add]
  exact ⟨(hT.symmetric x).add (radialLongitudinal_symm _ _),rfl⟩

theorem stationMomentum_metric (hz : Seed c χ θ z) (a : Aux) :
    spatialMetric c (energyData c z) a = fun x => (1 + a.1.1 x) • (1 : Mat3) := by
  rw [← Canonical.Energy.metric_data,Canonical.Energy.data_energyData]
  ext x i j
  simp [QG.Geometry.Fields.metric, Canonical.Energy.potentials, QG.Geometry.fields, hz.1,
    kr, Matrix.one_apply]

/-- Test the genuine stationary chart tangent by a compact shift. The two
terms of the load are the free transverse tensor and the scalar source. -/
theorem stationMomentum_constraint (E : StationaryEnergy c) (hχ : Completion χ)
    (hz : Seed c χ θ z) (hy : inBall E.radius (energyData c z)) (w : Label) :
    let y := energyData c z
    let k := fun x => 1 + (E.lift y).1.1 x
    let p := (stationarySliceChartDirection E y (energyData c w)).2
    let A := radialLongitudinal (realizeAux p).1.2
    ∀ (i : Axis) (f : Test), HasCompactSupport ⇑f →
      (∫ x : Space3, ∑ j, partialD f j x * (k x * A x i j)) =
        stationMomentumLoad c w (velocity y sc) (partialD k) i f := by
  intro y k p A i f hf
  have hyS := Canonical.CarrierLabels.smoothLabels c z
  have hw := Canonical.CarrierLabels.smoothLabels c w
  have hs : Canonical.Energy.Stationary c y 0 (E.lift y) := (E.constrained _ hy hyS).1
  have hk : ContDiff ℝ 1 k := contDiff_const.add
    ((hs.regular (E.lift y).1.1 (by simp [auxFields])).1 1)
  have hG : (Canonical.Energy.data y).metric c (Canonical.Energy.potentials (E.lift y)) =
      fun x => k x • (1 : Mat3) := stationMomentum_metric hz (E.lift y)
  have hP : (Canonical.Energy.data y).momentum c (Canonical.Energy.potentials (E.lift y)) = 0 := by
    rw [Canonical.Energy.momentum_data]
    exact (rimSeed_stationary_radial E.stationaryBranch hχ hz hy hs).2.2.1
  have hφ : (Canonical.Energy.data y).phi = 0 := by
    rw [show y = energyData c z from rfl,Canonical.Energy.data_energyData]
    simp [QG.Geometry.fields,hz.1]
  let U := candidateRayVelocity c (energyData c w) p
  have hEq := stationMomentum_generator k hk hG hP hφ (Canonical.Energy.velocity_smooth hyS sc)
    U (momentumRay_trace hw p) (stationMomentum_continuous E z w)
    ((Canonical.Energy.position_smooth hw sc).of_le (by decide))
    (fun V hV hVK => (stationarySlice_compactGaugePair E hy hyS hw
      (m := 0) contDiff_const HasCompactSupport.zero hV hVK).2) i f hf
  refine stationMomentum_transverse c w _ k hk A (momentumLongitudinal_continuous p) i f hf ?_
  simp only [U,candidateRayVelocity,stationMomentum_decomposition] at hEq
  exact hEq

end QG.Scalar.Measurements.Stations
