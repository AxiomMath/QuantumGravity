import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGreen

/-! The smooth energy ray has the stationary canonical tangent at the equator. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.Null QG.Canonical.TangentBuffer QG.Canonical.BH.RegularFlow
open QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private wardChartRearrange wardChartRearrange_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
open private family_xNorm_continuousOn from QG.Scalar.Geometry.Flow.AffineBounds
open private canonical_tangent_of_coordinate_ray from QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
open private direction_ext from QG.Scalar.Integration.Charts.CurrentMarkGenerator
open private equator_momenta from QG.Scalar.Measurements.Stations.Variation.StationEquatorLabel
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private wardCarrier_invTime_ne wardCarrier_scalarDerivative
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCarrier

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

private theorem flightSmoothWard {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ δ : ℝ} (D : Canonical.Null.Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (hsize : xNorm 6 (energyData c z) < δ) {v : Amp} (hv : SmoothEnergy v) :
    ∃ W : Source,
      (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
        ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab)) ∧
      (∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
        HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0) ∧
      ∀ r : Space3, boundaryLegendreDirection c D.g D.field W (0,r) =
        candidateRayVelocity c v (stationarySliceChartDirection B (energyData c z) v).2 r := by
  let q (s : ℝ) := energyData c z + s • v
  have hz := Canonical.CarrierLabels.smoothLabels c z
  have hq : SmoothFamily q univ := by
    simpa only [q,add_comm] using smoothFamily_kick (smoothFamily_ray hv) hz
  have hq₀ : xNorm 6 (q 0) < δ := by simpa [q] using hsize
  obtain ⟨N⟩ := familyBuffer e isOpen_univ (mem_univ (0 : ℝ)) hq hq₀.le hδ
  let P := N.domain ∩ {a | xNorm 6 (q a) < δ}
  have hP : IsOpen P := N.openDomain.inter
    (isOpen_lt (continuousOn_univ.mp (family_xNorm_continuousOn hq 6)) continuous_const)
  have h₀ : 0 ∈ P := ⟨N.centre,hq₀⟩
  let S : Set Four := Prod.fst ⁻¹' D.slab
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hT (p : Four) (hp : p ∈ S) : |p.1| ≤ e.time / δ := by
    have hpt : p.1 ∈ D.slab := hp
    rw [hSlab] at hpt
    exact (abs_lt.mpr hpt).le.trans htime
  let Y (t : ℝ × ℝ) := e.flow (q t.1) t.2
  let M (s : ℝ) := metricPath c e.lift (e.flow (q s))
  let Φ (s : ℝ) := scalarPath (e.flow (q s))
  let O := N.domain ×ˢ Ioo (-N.horizon) N.horizon
  have hY (u : ℝ × ℝ) (hu : u ∈ O) : inBall B.radius (Y u) ∧ SmoothEnergy (Y u) := by
    have h := (N.equation u.1 hu.1).2.2.1.2 u.2 (Ioo_subset_Icc_self hu.2)
    exact ⟨⟨h.1.1,h.1.2.trans_le hRadius⟩,h.2.1⟩
  have hMap : MapsTo wardChartRearrange (P ×ˢ S) (O ×ˢ univ) :=
    fun p hp => ⟨⟨hp.1.1,N.publicTime (hT p.2 hp.2)⟩,mem_univ _⟩
  obtain ⟨hMet,hSc⟩ := stationarySlice_family_contDiffOn B hY N.planes
  have hM (i j : Index) :
      ContDiffOn ℝ ∞ (fun u : ℝ × Four => M u.1 u.2 i j) (P ×ˢ S) := by
    simpa only [Function.comp_def,wardChartRearrange,M,Y,metricPath,hLift] using
      (hMet i j).comp wardChartRearrange_smooth.contDiffOn hMap
  have hΦ : ContDiffOn ℝ ∞ (fun u : ℝ × Four => Φ u.1 u.2) (P ×ˢ S) := by
    simpa only [Function.comp_def,wardChartRearrange,Φ,Y,scalarPath] using
      hSc.comp wardChartRearrange_smooth.contDiffOn hMap
  have hreg (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      (M s p).IsSymm ∧ (spatialBlock (M s p)).PosDef ∧ (M s p).det < 0 := by
    obtain ⟨hb,hu⟩ := hY (s,p.1) ⟨hs.1,N.publicTime (hT p hp)⟩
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
  have hsol (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      fieldEq c (M s) (Φ s) p = 0 :=
    (e.evolution (q s) δ (hq.1 s (mem_univ _)) (le_of_lt hs.2) hδ).2.2
      p.1 (hT p hp) |>.2.2.2 p.2
  let W := solvedFamilyDirection M Φ
  obtain ⟨hm,hf,he⟩ := solvedFamilyDirection_homogeneous (c := c) (M := M) (F := Φ)
    hP h₀ hS hM hΦ (fun s hs p hp => ⟨(hreg s hs p hp).1,(hreg s hs p hp).2.2.ne⟩) hsol
  have hstart : Canonical.restart e [(z,0)] 0 = q 0 := by
    simp [q,Canonical.restart,Canonical.follow]
  have hDg : D.g = M 0 := by rw [Canonical.Null.Diamond.g,Canonical.waitMetric,Canonical.segment,hstart]
  have hDφ : D.field = Φ 0 := by
    rw [Canonical.Null.Diamond.field,Canonical.waitScalar,Canonical.segment,hstart]
  refine ⟨W,fun n => ⟨hm.of_le (by simp),hf.of_le (by simp)⟩,?_,?_⟩
  · rw [hDg,hDφ]
    exact he
  intro r
  have hr : ((0 : ℝ),r) ∈ S :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have ht := N.publicTime (hT (0,r) hr)
  let y (s : ℝ) := e.flow (q s) 0
  have hnear : ∀ᶠ s in 𝓝 0, s ∈ P := hP.mem_nhds h₀
  have hys (s : ℝ) (hs : s ∈ P) : SmoothEnergy (y s) := (hY (s,0) ⟨hs.1,ht⟩).2
  have hcoord (s : ℝ) (hs : s ∈ P) : coordinates 2 (y s) =
      coordinates 2 (energyData c z) + s • coordinates 2 (v) := by
    rw [Canonical.SmallBranch.coordinates_congr (hys s hs 2) (hq.1 s (mem_univ _) 2)
      (N.equation s hs.1).2.2.1.1]
    dsimp only [q]
    rw [coordinates_add (hz 2) (x_smul s (hv 2)),coordinates_smul s (hv 2)]
  have hd : HasDerivAt (fun s => coordinates 2 (y s)) (coordinates 2 (v)) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 (v))).const_add
      (coordinates 2 (energyData c z))
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (hnear.mono hcoord)
  obtain ⟨hg,hp,hφ,hπ⟩ := canonical_tangent_of_coordinate_ray B (hnear.mono hys)
    (hY (0,0) ⟨h₀.1,ht⟩).1 hv hd r
  have hC (s : ℝ) (hs : s ∈ P) :=
    equator_momenta B hLift hRadius ht.2 (N.equation s hs.1).2.2.1 (N.equation s hs.1).2.2.2 r
  have hp' (i j : Axis) := (hp i j).congr_of_eventuallyEq (hnear.mono fun s hs =>
    congrArg (fun A : Mat3 => A i j) (hC s hs).1)
  have hπ' := hπ.congr_of_eventuallyEq (hnear.mono fun s hs => (hC s hs).2)
  obtain ⟨hLg,hLp,hLφ,hLπ⟩ := solvedFamilyDirection_legendre (c := c)
    hP h₀ hS hM hΦ (fun s hs p h => (hreg s hs p h).1)
    hr (hreg 0 h₀ (0,r) hr).2.1 (hreg 0 h₀ (0,r) hr).2.2
  have hbase : coordinates 2 (y 0) = coordinates 2 (energyData c z) := by
    simpa using hcoord 0 h₀
  rw [hDg,hDφ,stationarySliceChartDirection,← hbase]
  rw [← hLift] at hg
  apply direction_ext
  · exact Matrix.ext fun i j => (hLg i j).trans (hg i j).deriv
  · exact Matrix.ext fun i j => (hLp i j).trans (hp' i j).deriv
  · exact hLφ.trans hφ.deriv
  · exact hLπ.trans hπ'.deriv

private theorem flightSmoothGreen {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} {D : Diamond e b z} (W : Source)
    (hW : ∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab))
    (hEq : ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0) :
    ∃ S R A, Green c D.g D.field D.slab S R true ∧
      Green c D.g D.field D.slab S A false ∧ A - R = W := by
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  obtain ⟨β,hSupp,hβ,_⟩ := hO.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,hBox⟩ := seedMaster_wardCarrier_box hβ (g := D.g)
    (fun p hp => wardCarrier_invTime_ne p (show p ∈ O by rwa [← hSupp]))
  let ψ (p : Four) := β p * Real.exp (a * p.1)
  let B : Source := (0,ψ)
  let S : Source := ((covariantEulerVariation c D.g D.field B).1,box D.g ψ)
  have hψ : ContDiff ℝ ∞ ψ := hβ.mul (by
    show ContDiff ℝ ∞ (fun p : Four => Real.exp (a * p.1))
    fun_prop)
  have hLocus : O ⊆ locus S := by
    rw [← hSupp]
    exact (subset_tsupport β).trans (hBox.trans subset_union_right)
  have hReg (n : ℕ) : ContDiffOn ℝ n B.1 O ∧ ContDiffOn ℝ n B.2 O :=
    ⟨contDiffOn_const, (hψ.of_le (by simp)).contDiffOn⟩
  have hg (p : Four) (hp : p ∈ O) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => D.g q i j) p :=
    ((wardBackground_smooth D i j).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hφ (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 2 D.field p :=
    ((station_scalar_smooth D).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hdet (p : Four) (hp : p ∈ O) : IsUnit (D.g p).det :=
    isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
  have hm (p : Four) (hp : p ∈ O) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => B.1 q i j) p :=
    contDiffAt_metric_iff.mp ((hReg 2).1.contDiffAt (hO.mem_nhds hp)) i j
  have hB (p : Four) (hp : p ∈ O) :
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • B.1) (D.field + s • B.2) p)
        (S.1 p,S.2 p) 0 := by
    have h := hasDerivAt_fieldEq_at_solution (hg p hp) (hm p hp) (hφ p hp)
      ((hReg 2).2.contDiffAt (hO.mem_nhds hp)) (hdet p hp) (original_symm (D := D) p hp)
      (facePast_originalFieldEq (D := D) hp)
    have hs := h.snd
    change HasDerivAt (fun s : ℝ => box (D.g + s • (0 : Metric4)) (D.field + s • ψ) p)
      (scalarWaveVariation D.g B.1 D.field B.2 p) 0 at hs
    simp only [smul_zero, add_zero] at hs
    have hM := congrArg Prod.fst h.deriv.symm
    have hS := hs.unique (wardCarrier_scalarDerivative hψ hp)
    exact h.congr_deriv (Prod.ext hM hS)
  refine ⟨S,B,B+W,⟨hReg,fun p hp =>
    ⟨Matrix.isSymm_zero,hB p hp,fun _ => ⟨p,hLocus hp,.refl⟩⟩⟩,
    ⟨fun n => ⟨(hReg n).1.add (hW n).1,(hReg n).2.add (hW n).2⟩,?_⟩,
    show B + W - B = W by abel⟩
  intro p hp
  have hNear := hO.mem_nhds (show p ∈ O from hp)
  have hEuler := seedMaster_hasDerivAt_fieldEq_add (hg p hp) (hφ p hp) (hdet p hp)
    (original_symm (D := D) p hp) (facePast_originalFieldEq (D := D) hp)
    (hm p hp) ((hReg 2).2.contDiffAt hNear)
    (fun i j => contDiffAt_metric_iff.mp ((hW 2).1.contDiffAt hNear) i j)
    ((hW 2).2.contDiffAt hNear) (hB p hp) (hEq p hp).2
  exact ⟨Matrix.isSymm_zero.add (hEq p hp).1,by simpa only [add_zero] using hEuler,
    fun _ => ⟨p,hLocus hp,.refl⟩⟩

/-- Every smooth energy direction has the equatorial canonical tangent
of a signed Green difference on the original slab. -/
theorem flight_smooth_equator {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ δ : ℝ} (D : Canonical.Null.Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (hsize : xNorm 6 (energyData c z) < δ) {v : Amp} (hv : SmoothEnergy v) :
    ∃ K R A, Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
      ∀ r : Space3, boundaryLegendreDirection c D.g D.field (A-R) (0,r) =
        candidateRayVelocity c v (stationarySliceChartDirection B (energyData c z) v).2 r := by
  obtain ⟨W,hW,hEq,hDirection⟩ := flightSmoothWard D B hLift hRadius hSlab hδ htime hsize hv
  obtain ⟨K,R,A,hR,hA,hDiff⟩ := flightSmoothGreen W hW hEq
  exact ⟨K,R,A,hR,hA,by rw [hDiff]; exact hDirection⟩

end QG.Scalar.Fields
