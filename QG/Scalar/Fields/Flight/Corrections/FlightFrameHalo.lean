import QG.Scalar.Fields.Flight.Columns.FlightFrameEntrance

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private singleton_spatial_block from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

theorem flight_frame_halo {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (θ : Param) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    let y := e.flow (energyData c (B.z θ)) t
    let a := e.lift y
    (∀ z, spatialMetric c y a z = (1+a.1.1 z) • (1:Mat3)) ∧
    (∀ z, 0 < 1+a.1.1 z ∧ 0 < 1+a.2.1 z) ∧
    ∀ z : Space3, z ≠ 0 →
      1+a.1.1 z = (B.A θ).ψ (t,‖z‖)^4 ∧
      1+a.2.1 z = (B.A θ).lapse (t,‖z‖) ∧
      (WithLp.toLp 2 (fun i : Axis => a.2.2 i z) : Space3) =
        (B.A θ).shift (t,‖z‖) • (‖z‖⁻¹ • z) := by

  intro y a
  obtain ⟨S, _⟩ := B.spherical θ
  have htD : t ∈ (B.D θ).slab := B.slab θ ▸ ht
  have hRestart : Canonical.restart e [(B.z θ, 0)] 0 = energyData c (B.z θ) := by
    simp [Canonical.restart, Canonical.follow]
  have hSegment : Canonical.segment e [(B.z θ, 0)] 0 t = y := by
    rw [Canonical.segment, hRestart]
  have hSpatial (z : Space3) : spatialMetric c y a z = (1 + a.1.1 z) • (1 : Mat3) := by
    simpa only [hSegment] using singleton_spatial_block S htD z
  obtain ⟨d, hd, hy, hsize, htime⟩ := diamond_regular_date htD
  rw [hRestart] at hy hsize
  obtain ⟨hball, hsmooth, _⟩ := (e.evolution _ d hy hsize hd).1.2 t (abs_le.mp htime)
  have hMargins (z : Space3) := (e.constrained y hball hsmooth).1.margins z
  have hPos (z : Space3) : 0 < 1 + a.1.1 z ∧ 0 < 1 + a.2.1 z := by
    refine ⟨?_, (hMargins z).2.1⟩
    have hBlock := (hMargins z).1
    rw [hSpatial z] at hBlock
    simpa using hBlock.diag_pos (i := (0 : Axis))
  refine ⟨hSpatial, hPos, ?_⟩
  intro z hz
  have hRegion : (t, ‖z‖) ∈ (B.A θ).region := by
    rw [B.pilot_region]
    exact ⟨ht, mem_univ _⟩
  have hMetric := (B.A θ).metric t z hRegion (norm_pos_iff.mpr hz)
  change liftMetric c (Canonical.segment e [(B.z θ, 0)] 0 t)
    (e.lift (Canonical.segment e [(B.z θ, 0)] 0 t)) z = _ at hMetric
  rw [hSegment] at hMetric
  have hBlock := congrArg spatialBlock hMetric
  rw [liftMetric, pilotRadialADM, Energy.spatialBlock_assemble,
    Energy.spatialBlock_assemble] at hBlock
  have hRadialPos : ((B.A θ).ψ (t, ‖z‖) ^ 4 • (1 : Mat3)).PosDef :=
    hBlock ▸ (hMargins z).1
  have hLapse := congrArg lapseOf hMetric
  rw [liftMetric, pilotRadialADM,
    Energy.lapseOf_assemble _ _ _ (hMargins z).1 (hPos z).2,
    Energy.lapseOf_assemble _ _ _ hRadialPos ((B.A θ).lapse_pos _ hRegion)] at hLapse
  have hShift := congrArg shiftOf hMetric
  rw [liftMetric, pilotRadialADM,
    Energy.shiftOf_assemble _ _ _ (hMargins z).1,
    Energy.shiftOf_assemble _ _ _ hRadialPos] at hShift
  refine ⟨?_, hLapse, ?_⟩
  · simpa using congrArg (fun H : Mat3 => H 0 0) ((hSpatial z).symm.trans hBlock)
  · apply PiLp.ext
    intro i
    simpa only [PiLp.smul_apply, smul_eq_mul, grazingUnitRadius] using congrFun hShift i

end QG.Scalar.Fields
