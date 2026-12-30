import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
import QG.Scalar.Measurements.NullFaces.Charts.FacePastStationaryRotation
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedDiamond

/-! Actual seed spherical readings at the equator of the singleton. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open PilotGrazingNewtonMargin
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}

/-- The four spherical field identities at one slice of the actual
singleton. -/
def FacePastSphericalSlice (e : QG.Canonical.Background x) (z : Label) (t : ℝ) : Prop :=
  let w := Canonical.segment e [(z,0)] 0 t
  let a := e.lift w
  (∀ (i j : Axis) (y : Space3), position w (tt i j) y = 0) ∧
  (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), a.1.1 (U y) = a.1.1 y) ∧
  (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), a.2.1 (U y) = a.2.1 y) ∧
  (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3),
    (WithLp.toLp 2 (fun i : Axis => a.2.2 i (U y)) : Space3) =
      U (WithLp.toLp 2 (fun i : Axis => a.2.2 i y)))

/-- At the actual equator, the literal singleton inherits all four
spherical readings from its prescribed stationary seed. -/
theorem facePast_sphericalSlice_zero (D : Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) (hp : 0 ≤ p.1) :
    FacePastSphericalSlice e z 0 := by
  let y := energyData c z
  let w := Canonical.segment e [(z,0)] 0 0
  let a := e.lift y
  have h0 : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  obtain ⟨d,hd,hs,hsize,_⟩ := diamond_regular_date h0
  have hStart : Canonical.restart e [(z,0)] 0 = y := by
    simp [Canonical.restart, Canonical.follow, y]
  rw [hStart] at hs hsize
  have hE := (e.evolution y d hs hsize hd).1
  have hT := (div_pos e.positive.2.2.1 hd.1).le
  obtain ⟨hb,hw,_⟩ := hE.2 0 ⟨neg_nonpos.mpr hT,hT⟩
  have hwy : w =ᵐ[volume] y := by
    simpa only [w, Canonical.segment, hStart] using hE.1
  have hbW : inBall e.radius w := by simpa only [w, Canonical.segment, hStart] using hb
  have hsW : SmoothEnergy w := by simpa only [w, Canonical.segment, hStart] using hw
  have hy := (RegularSlices.inBall_congr hwy).mp hbW
  have hLift : e.lift w = a := e.liftDescends _ _ hbW hy hsW hs hwy
  have hStat := (e.constrained y hy hs).1
  obtain ⟨hConf,hNonneg,hMom,hShift⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hz hy hStat
  have hLapse := (rimStationary_seed_shells hχ hz hp hStat hConf hNonneg hMom).1
  have hPosition := (RegularSlices.fields_congr hwy).1
  change (∀ i j v, position w (tt i j) v = 0) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j v
    rw [hPosition]
    exact congrFun (scalar_tensor_fields (rimSeed_energy_scalar hz) i j).1 v
  · intro U v
    change (e.lift w).1.1 (U v) = (e.lift w).1.1 v
    rw [hLift,hConf,hConf,U.norm_map]
  · intro U v
    change (e.lift w).2.1 (U v) = (e.lift w).2.1 v
    rw [hLift]
    have h := (hLapse (U v)).trans (by rw [U.norm_map, ← hLapse v])
    exact add_left_cancel h
  · intro U v
    change (WithLp.toLp 2 (fun i : Axis => (e.lift w).2.2 i (U v)) : Space3) =
      U (WithLp.toLp 2 (fun i : Axis => (e.lift w).2.2 i v))
    rw [hLift,show a.2.2 = 0 from hShift]
    change (0 : Space3) = U 0
    rw [map_zero]

/-- The only free-data inputs needed at each evolved date are the absence
of TT amplitude and rotational invariance of the two reconstructed scalar
Cauchy fields. The actual stationary branch supplies every auxiliary row. -/
theorem facePast_sphericalFields_of_radialFreeData (D : Canonical.Null.Diamond e b z)
    (hFree : ∀ t ∈ D.slab,
      let w := Canonical.segment e [(z,0)] 0 t
      ScalarOnly w ∧
        (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) y, position w sc (U y) = position w sc y) ∧
        (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) y, velocity w sc (U y) = velocity w sc y)) :
    FacePastSphericalFields D := by
  have hAt (t : ℝ) (ht : t ∈ D.slab) : FacePastSphericalSlice e z t := by
    obtain ⟨d,hd,hs,hsize,hEnd⟩ := diamond_regular_date ht
    obtain ⟨hb,hw,_⟩ := (e.evolution _ d hs hsize hd).1.2 t (abs_le.mp hEnd)
    let w := Canonical.segment e [(z,0)] 0 t
    obtain ⟨hScalar,hPosition,hVelocity⟩ := hFree t ht
    obtain ⟨hC,hN,hV⟩ := smallStationaryClass_orthogonal_readings
      e.stationaryBranch hb hw hScalar (e.constrained w hb hw).1 hPosition hVelocity
    exact ⟨fun i j v => congrFun (scalar_tensor_fields hScalar i j).1 v,hC,hN,hV⟩
  exact ⟨fun t ht => (hAt t ht).1,fun t ht => (hAt t ht).2.1,
    fun t ht => (hAt t ht).2.2.1,fun t ht => (hAt t ht).2.2.2⟩

end QG.Scalar.Laboratory
