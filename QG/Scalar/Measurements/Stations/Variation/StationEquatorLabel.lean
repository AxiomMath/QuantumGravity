import QG.Scalar.Measurements.Stations.Ward.WardRay
import QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
import QG.Scalar.Integration.Charts.CurrentMarkGenerator

/-! At the original equator the literal label ray has the stationary
canonical tangent. All four slots are computed on the buffered solution. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.TangentBuffer QG.Canonical.BH.RegularFlow
open private wardEnergy_ray wardChartRearrange wardChartRearrange_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private canonical_tangent_of_coordinate_ray from QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
open private direction_ext boundaryLegendreDirection_germ from QG.Scalar.Integration.Charts.CurrentMarkGenerator

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {b : ℝ} {z : Label}

private theorem equator_momenta (B : StationaryEnergy c) (hLift : e.lift = B.lift)
    (hRadius : e.radius ≤ B.radius) {q : Amp} {T : ℝ} (hT : 0 < T)
    (hsol : solves e.radius e.grad q (e.flow q) T)
    (hrec : Canonical.RegularSlices.Reconstructs c e.lift (e.flow q) T) (r : Space3) :
    let M := metricPath c e.lift (e.flow q)
    let Φ := scalarPath (e.flow q)
    let u := e.flow q 0
    densitized c M (0,r) = spatialMomentum c u (B.lift u) r ∧
      scalarPi (M,Φ) (0,r) = velocity u sc r := by
  obtain ⟨O,_,hO,hF⟩ := hrec.smooth
  have hsub := prod_mono (Ioo_subset_Icc_self.trans hO) (subset_refl (univ : Set Space3))
  have hs : Canonical.RegularSlices.SmoothFields e.lift (e.flow q) (Ioo (-T) T) :=
    ⟨fun j => (hF.position j).mono hsub, fun j => (hF.velocity j).mono hsub,
      hF.conformal.mono hsub, fun j => (hF.longitudinal j).mono hsub,
      hF.lapse.mono hsub, fun j => (hF.shift j).mono hsub⟩
  have hstat (u : ℝ) (hu : u ∈ Ioo (-T) T) :
      SmoothEnergy (e.flow q u) ∧
        Canonical.Energy.Stationary c (e.flow q u) 0 (e.lift (e.flow q u)) := by
    obtain ⟨hb,hy,_⟩ := hsol.2 u (Ioo_subset_Icc_self hu)
    rw [hLift]
    exact ⟨hy,(B.constrained _ ⟨hb.1,hb.2.trans_le hRadius⟩ hy).1⟩
  simpa only [hLift] using metricPath_legendre_eq isOpen_Ioo hs hstat
    (fun u hu => hrec.velocity u (Ioo_subset_Icc_self hu)) (t := 0) ⟨neg_lt_zero.mpr hT,hT⟩ r

/-- No restriction on the testing label. The initial datum of the solved
ray is identified in the strong coordinates before differentiating. -/
theorem stationEquator_label (D : Canonical.Null.Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (v : Label) (r : Space3) :
    boundaryLegendreDirection c D.g D.field (faceWardVariation D v) (0,r) =
      candidateRayVelocity c (energyData c v)
        (stationarySliceChartDirection B (energyData c z) (energyData c v)).2 r := by
  have h0 : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  obtain ⟨δ,hδ,_,hsize,hdate⟩ := diamond_regular_date h0
  let q (s : ℝ) := energyData c (z + s • v)
  have hv := Canonical.CarrierLabels.smoothLabels c v
  have hz := Canonical.CarrierLabels.smoothLabels c z
  have hq : SmoothFamily q univ := by
    simpa only [q,wardEnergy_ray,add_comm] using smoothFamily_kick (smoothFamily_ray hv) hz
  have hstart : Canonical.restart e [(z,0)] 0 = q 0 := by
    simp [q,Canonical.restart,Canonical.follow]
  rw [hstart] at hsize
  obtain ⟨N⟩ := familyBuffer e isOpen_univ (mem_univ (0 : ℝ)) hq hsize hδ
  let P := N.domain
  let I := Ioo (-N.horizon) N.horizon
  let S : Set Four := Prod.fst ⁻¹' I
  let Y (u : ℝ × ℝ) := e.flow (q u.1) u.2
  let M (s : ℝ) := metricPath c e.lift (e.flow (q s))
  let Φ (s : ℝ) := scalarPath (e.flow (q s))
  have hP : IsOpen P := N.openDomain
  have h₀ : (0 : ℝ) ∈ P := N.centre
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have ht : (0 : ℝ) ∈ I := N.publicTime hdate
  have hY (u : ℝ × ℝ) (hu : u ∈ P ×ˢ I) : inBall B.radius (Y u) ∧ SmoothEnergy (Y u) := by
    have h := (N.equation u.1 hu.1).2.2.1.2 u.2 (Ioo_subset_Icc_self hu.2)
    exact ⟨⟨h.1.1,h.1.2.trans_le hRadius⟩,h.2.1⟩
  obtain ⟨hMet,hSc⟩ := stationarySlice_family_contDiffOn B hY N.planes
  have hMap : MapsTo wardChartRearrange (P ×ˢ S) ((P ×ˢ I) ×ˢ univ) :=
    fun _ hp => ⟨⟨hp.1,hp.2⟩,mem_univ _⟩
  have hM (i j : Index) :
      ContDiffOn ℝ ∞ (fun u : ℝ × Four => M u.1 u.2 i j) (P ×ˢ S) := by
    simpa only [Function.comp_def,wardChartRearrange,M,Y,metricPath,hLift] using
      (hMet i j).comp wardChartRearrange_smooth.contDiffOn hMap
  have hΦ : ContDiffOn ℝ ∞ (fun u : ℝ × Four => Φ u.1 u.2) (P ×ˢ S) := by
    simpa only [Function.comp_def,wardChartRearrange,Φ,Y,scalarPath] using
      hSc.comp wardChartRearrange_smooth.contDiffOn hMap
  have hreg (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      (M s p).IsSymm ∧ (spatialBlock (M s p)).PosDef ∧ (M s p).det < 0 := by
    obtain ⟨hb,hu⟩ := hY (s,p.1) ⟨hs,hp⟩
    let u := Y (s,p.1)
    let H := spatialMetric c u (B.lift u) p.2
    let A := 1 + (B.lift u).2.1 p.2
    let V := fun i => (B.lift u).2.2 i p.2
    have h := Canonical.Energy.regularPoint_of_stationary (B.constrained u hb hu).1 hu
    have hH : H.PosDef := h.positive p.2
    have hA : 0 < A := h.lapse p.2
    have hsym := Matrix.isHermitian_iff_isSymm.mp hH.1
    dsimp only [M]
    rw [hLift]
    change (assemble H A V).IsSymm ∧ (spatialBlock (assemble H A V)).PosDef ∧
      (assemble H A V).det < 0
    rw [ADM.det_assemble _ _ _ hsym,Canonical.Energy.spatialBlock_assemble]
    exact ⟨ADM.assemble_symm _ _ _ hsym,hH,
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hA)) hH.det_pos⟩
  let U := solvedFamilyDirection M Φ
  have hMetric : (faceWardVariation D v).1 =ᶠ[𝓝 (0,r)] U.1 := by
    filter_upwards [hS.mem_nhds (show ((0 : ℝ),r) ∈ S from ht)] with p hp
    exact HasDerivAt.deriv (show HasDerivAt (fun s => M s p) (U.1 p) 0 from by
      apply tensor_hasDerivAt_of_entries
      intro i j
      exact (((hM i j).contDiffAt ((hP.prod hS).mem_nhds ⟨h₀,hp⟩)).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt)
  let y (s : ℝ) := e.flow (q s) 0
  have hnear : ∀ᶠ s in 𝓝 0, s ∈ P := hP.mem_nhds h₀
  have hys (s : ℝ) (hs : s ∈ P) : SmoothEnergy (y s) := (hY (s,0) ⟨hs,ht⟩).2
  have hcoord (s : ℝ) (hs : s ∈ P) : coordinates 2 (y s) =
      coordinates 2 (energyData c z) + s • coordinates 2 (energyData c v) := by
    rw [Canonical.SmallBranch.coordinates_congr (hys s hs 2) (hq.1 s (mem_univ _) 2)
      (N.equation s hs).2.2.1.1]
    dsimp only [q]
    rw [wardEnergy_ray,coordinates_add (hz 2) (x_smul s (hv 2)),coordinates_smul s (hv 2)]
  have hd : HasDerivAt (fun s => coordinates 2 (y s)) (coordinates 2 (energyData c v)) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 (energyData c v))).const_add
      (coordinates 2 (energyData c z))
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (hnear.mono hcoord)
  obtain ⟨hg,hp,hφ,hπ⟩ := canonical_tangent_of_coordinate_ray B (hnear.mono hys)
    (hY (0,0) ⟨h₀,ht⟩).1 hv hd r
  have hC (s : ℝ) (hs : s ∈ P) :=
    equator_momenta B hLift hRadius ht.2 (N.equation s hs).2.2.1 (N.equation s hs).2.2.2 r
  have hp' (i j : Axis) := (hp i j).congr_of_eventuallyEq (hnear.mono fun s hs =>
    congrArg (fun A : Mat3 => A i j) (hC s hs).1)
  have hπ' := hπ.congr_of_eventuallyEq (hnear.mono fun s hs => (hC s hs).2)
  obtain ⟨hLg,hLp,hLφ,hLπ⟩ := solvedFamilyDirection_legendre (c := c)
    hP h₀ hS hM hΦ (fun s hs p h => (hreg s hs p h).1)
    (show ((0 : ℝ),r) ∈ S from ht) (hreg 0 h₀ (0,r) ht).2.1 (hreg 0 h₀ (0,r) ht).2.2
  have hbase : coordinates 2 (y 0) = coordinates 2 (energyData c z) := by
    simpa using hcoord 0 h₀
  have hDg : D.g = M 0 := by rw [Canonical.Null.Diamond.g,Canonical.waitMetric,Canonical.segment,hstart]
  have hDφ : D.field = Φ 0 := by
    rw [Canonical.Null.Diamond.field,Canonical.waitScalar,Canonical.segment,hstart]
  rw [hDg,hDφ,boundaryLegendreDirection_germ c (U := faceWardVariation D v) (V := U)
    hMetric EventuallyEq.rfl,stationarySliceChartDirection,← hbase]
  rw [← hLift] at hg
  apply direction_ext
  · exact Matrix.ext fun i j => (hLg i j).trans (hg i j).deriv
  · exact Matrix.ext fun i j => (hLp i j).trans (hp' i j).deriv
  · exact hLφ.trans hφ.deriv
  · exact hLπ.trans hπ'.deriv

end QG.Scalar.Measurements.Stations
