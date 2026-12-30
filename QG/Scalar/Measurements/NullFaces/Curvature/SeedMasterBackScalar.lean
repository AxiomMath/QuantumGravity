import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackScalarCharacteristic
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackScalarSphere
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicRead
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereCurl

/-! The scalar Euler equation for a single reconstructed physical harmonic. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterAnnularPiece_slices_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece
open private seedMasterReduced_radial_const seedMasterReduced_mixed_const
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private metric_gradient_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
open private flatFaceSpherePartial_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private seedMaster_backScalar_div_eq_on_sphere seedMaster_backScalar_lap_eq_on_sphere
  seedMaster_backScalar_div_scale seedMaster_backScalar_partial_diff
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackScalarSphere

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scalar-wave variation of a single reconstructed harmonic vanishes
on every unit direction of a cut where its amplitude obeys the scalar row. -/
theorem metric_scalarWaveVariation (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (positive : Bool) {a : QuotientPoint} {n : Space3} :
    let D := P.realize hχ hz
    a ∈ D.patch → ‖n‖ = 1 → (∀ᶠ q in 𝓝 a, v.SmoothAt q) →
    (if j.type = .odd then v.OddAt D (angular j) a else v.EvenAt P positive j a) →
    scalarWaveVariation D.g (v.metric P H j).1 D.field (v.metric P H j).2
      (radialMap D.q a n) = 0 := by
  intro D ha hn hSmooth hRow
  have hNear : ∀ᶠ q in 𝓝 a, q ∈ D.patch ∧ v.SmoothAt q := by
    filter_upwards [D.chart.1.mem_nhds ha,hSmooth] with q hq hs
    exact ⟨hq,hs⟩
  obtain ⟨U,hUSub,hU,haU⟩ := mem_nhds_iff.mp hNear
  have hPatch : U ⊆ D.patch := fun _ hq => (hUSub hq).1
  have hSmoothU {q : QuotientPoint} (hq : q ∈ U) : v.SmoothAt q := (hUSub hq).2
  let F := v.metric P H j
  have hReg (q : QuotientPoint) (hq : q ∈ U) (y : Space3) (hy : ‖y‖ = 1) :
      ContDiffAt ℝ 3 F.1 (radialMap D.q q y) ∧ ContDiffAt ℝ 3 F.2 (radialMap D.q q y) := by
    obtain ⟨hm,hψ⟩ := v.metric_smoothAt P hχ hz H j (hPatch hq) hy (hSmoothU hq)
    exact ⟨hm.of_le (by simp),hψ.of_le (by simp)⟩
  refine P.seedMaster_backScalar_of_characteristic hχ hz F U hU hPatch
    (v.metric_bondi P hχ hz H j) (fun q hq y hy => v.metric_symmetric P hχ hz H j hq hy)
    hReg haU hn ?_
  let ψ (q : QuotientPoint) := F.2 (radialMap D.q q n)
  let w (q : QuotientPoint) := seedRicciClock D F.1 (q,n)
  let ψSphere (y : Space3) := F.2 (radialMap D.q a y)
  let m (i : Axis) (y : Space3) := seedSphereShift D F.1 i (a,y)
  change 2*a.2*radialSliceDeriv (angularSliceDeriv (fun q : QuotientPoint => q.2*ψ q)) a =
    radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv ψ q) a +
      D.k a * flatFaceSphereDiv (flatFaceSpherePartial ψSphere) n +
      radialSliceDeriv (fun q => q.2*w q*radialSliceDeriv D.φ q) a -
      radialSliceDeriv D.φ a * flatFaceSphereDiv m n
  let Y := H.atMode j
  let h := Y n
  let M (i : Axis) (y : Space3) :=
    if j.type = .odd then oddCurl Y y i else sphereGradient Y y i
  let s := a.2^2 * v.shift a
  have hY : ContDiff ℝ ∞ Y := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hY₂ : ContDiff ℝ 2 Y := hY.of_le (by simp)
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hGradDiff (i : Axis) : DifferentiableAt ℝ (fun y => sphereGradient Y y i) n :=
    (metric_gradient_contDiffAt hY hn₀ i).differentiableAt (by simp)
  have hψNear : ψ =ᶠ[𝓝 a] fun q => h * v.scalar q := by
    filter_upwards [hU.mem_nhds haU] with q hq
    exact (v.metric_reads P hχ hz H j (hPatch hq) hn).1.trans (mul_comm _ _)
  have hwNear : w =ᶠ[𝓝 a] fun q => h * v.clock q := by
    filter_upwards [hU.mem_nhds haU] with q hq
    exact (v.metric_reads P hχ hz H j (hPatch hq) hn).2.2.2.1.trans (mul_comm _ _)
  have hTimeEq : (fun q : QuotientPoint => q.2*ψ q) =ᶠ[𝓝 a]
      fun q => h*(q.2*v.scalar q) :=
    hψNear.mono fun _ hq => by dsimp only; rw [hq]; ring
  have hTimeNear : angularSliceDeriv (fun q : QuotientPoint => q.2*ψ q) =ᶠ[𝓝 a]
      angularSliceDeriv (fun q : QuotientPoint => h*(q.2*v.scalar q)) :=
    hTimeEq.eventuallyEq_nhds.mono fun _ hq => (seedMasterAnnularPiece_slices_congr hq).2
  have hTime : radialSliceDeriv (angularSliceDeriv (fun q : QuotientPoint => q.2*ψ q)) a =
      h*radialSliceDeriv (angularSliceDeriv (fun q : QuotientPoint => q.2*v.scalar q)) a :=
    (seedMasterAnnularPiece_slices_congr hTimeNear).1.trans (seedMasterReduced_mixed_const h)
  have hRadialNear : radialSliceDeriv ψ =ᶠ[𝓝 a] fun q => h*radialSliceDeriv v.scalar q :=
    hψNear.eventuallyEq_nhds.mono fun _ hq =>
      (seedMasterAnnularPiece_slices_congr hq).1.trans (seedMasterReduced_radial_const h)
  have hFlux : radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv ψ q) a =
      h*radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv v.scalar q) a := by
    have hEq : (fun q => q.2*D.V q*radialSliceDeriv ψ q) =ᶠ[𝓝 a]
        fun q => h*(q.2*D.V q*radialSliceDeriv v.scalar q) :=
      hRadialNear.mono fun _ hq => by dsimp only; rw [hq]; ring
    exact (seedMasterAnnularPiece_slices_congr hEq).1.trans (seedMasterReduced_radial_const h)
  have hClock : radialSliceDeriv (fun q => q.2*w q*radialSliceDeriv D.φ q) a =
      h*radialSliceDeriv (fun q => q.2*v.clock q*radialSliceDeriv D.φ q) a := by
    have hEq : (fun q => q.2*w q*radialSliceDeriv D.φ q) =ᶠ[𝓝 a]
        fun q => h*(q.2*v.clock q*radialSliceDeriv D.φ q) :=
      hwNear.mono fun _ hq => by dsimp only; rw [hq]; ring
    exact (seedMasterAnnularPiece_slices_congr hEq).1.trans (seedMasterReduced_radial_const h)
  have hMap (y : Space3) : ContDiffAt ℝ 2 (radialMap D.q a) y :=
    contDiffAt_const.prodMk (contDiffAt_id.const_smul (D.q a).2)
  have hψSphere (y : Space3) (hy : ‖y‖ = 1) : ContDiffAt ℝ 2 ψSphere y :=
    ((hReg a haU y hy).2.of_le (by norm_num)).comp y (hMap y)
  have hψRead (y : Space3) (hy : ‖y‖ = 1) : ψSphere y = v.scalar a * Y y :=
    (v.metric_reads P hχ hz H j ha hy).1
  have hLap : flatFaceSphereDiv (flatFaceSpherePartial ψSphere) n =
      v.scalar a * (-angular j * h) := by
    rw [seedMaster_backScalar_lap_eq_on_sphere hn hψSphere
        (fun _ _ => contDiffAt_const.mul hY₂.contDiffAt) hψRead]
    have hPart : flatFaceSpherePartial (fun y => v.scalar a * Y y) =
        fun i y => v.scalar a * flatFaceSpherePartial Y i y :=
      funext fun i => funext fun y => flatFaceSpherePartial_scale (v.scalar a) Y i y
    rw [hPart]
    rw [seedMaster_backScalar_div_scale,
      seedMaster_backScalar_div_eq_on_sphere hn (seedMaster_backScalar_partial_diff hY₂.contDiffAt)
        hGradDiff (fun i y hy => flatFaceSpherePartial_eq_gradient Y i hy),
      seedMaster_backScalar_div_gradient H j hn]
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 2
  have hShiftDiff (i : Axis) : DifferentiableAt ℝ (m i) n := by
    have hFields := seedSphere_fields_contDiffAt D F.1 (p := (a,n)) (k := 2) ha
      ((hReg a haU n hn).1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hV
    exact ((hFields.2.2 i).comp n (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero
  have hM (i : Axis) : DifferentiableAt ℝ (M i) n := by
    by_cases hj : j.type = .odd
    · simpa only [M,ite_eq_left hj] using (seedOddCurl_contDiffAt H j i n).differentiableAt
        (by norm_num : (3 : ℕ∞ω) ≠ 0)
    · simpa only [M,ite_eq_right hj] using hGradDiff i
  have hMRead (i : Axis) (y : Space3) (hy : ‖y‖ = 1) : m i y = s * M i y := by
    change seedSphereShift D F.1 i (a,y) = _
    rw [(v.metric_reads P hχ hz H j ha hy).2.2.2.2.1 i]
    by_cases hj : j.type = .odd <;> simp [metricShift,s,M,Y,hj,PiLp.smul_apply]
  have hShift : flatFaceSphereDiv m n = s * (if j.type = .odd then 0 else -angular j * h) := by
    rw [seedMaster_backScalar_div_eq_on_sphere hn hShiftDiff (fun i => (hM i).const_mul s) hMRead,
      seedMaster_backScalar_div_scale]
    by_cases hj : j.type = .odd
    · simp only [M,ite_eq_left hj,seedMaster_oddCurl_div hY₂ hn]
    · simp only [M,ite_eq_right hj]
      change s * flatFaceSphereDiv (fun i y => sphereGradient (H.atMode j) y i) n = _
      rw [seedMaster_backScalar_div_gradient H j hn]
  rw [hTime,hFlux,hClock,hLap,hShift]
  by_cases hj : j.type = .odd
  · rw [ite_eq_left hj] at hRow
    obtain ⟨hScalar,_,hW,_,_,_⟩ := hRow
    simp [hScalar,hW,hj,radialSliceDeriv,angularSliceDeriv]
  · rw [ite_eq_right hj] at hRow
    have hWave := hRow.1.2
    simp only [ite_eq_right hj]
    dsimp only [s]
    change 2*a.2*(h*radialSliceDeriv (angularSliceDeriv (fun q : QuotientPoint => q.2*v.scalar q)) a) =
      h*radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv v.scalar q) a +
        P.fields.k a*(v.scalar a*(-angular j*h)) +
        h*radialSliceDeriv (fun q => q.2*v.clock q*radialSliceDeriv P.fields.φ q) a -
        radialSliceDeriv P.fields.φ a*(a.2^2*v.shift a*(-angular j*h))
    linear_combination h*hWave

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
