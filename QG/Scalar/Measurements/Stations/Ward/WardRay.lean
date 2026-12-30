import QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
import QG.Scalar.Geometry.Flow.AffineBounds
import QG.Scalar.Fields.Peierls.WaitSolvedVariation
import QG.Scalar.Integration.Charts.Proper

/-! The original two-field Ward variation satisfies the homogeneous
linearization on the whole signed slab, including the equator. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.TangentBuffer QG.Canonical.BH.RegularFlow
open private wardEnergy_ray wardChartRearrange wardChartRearrange_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
open private family_xNorm_continuousOn from QG.Scalar.Geometry.Flow.AffineBounds
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ δ : ℝ} {z : Label}

private theorem ray_metric_regular (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) {y : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y)
    (p : Space3) :
    (liftMetric c y (e.lift y) p).IsSymm ∧ (liftMetric c y (e.lift y) p).det ≠ 0 := by
  rw [hLift]
  let h := spatialMetric c y (B.lift y) p
  let N := 1 + (B.lift y).2.1 p
  let V := fun k => (B.lift y).2.2 k p
  have hreg := Canonical.Energy.regularPoint_of_stationary (B.constrained y hy hs).1 hs
  have hh : h.PosDef := hreg.positive p
  have hn : 0 < N := hreg.lapse p
  have hsym := Matrix.isHermitian_iff_isSymm.mp hh.1
  change (assemble h N V).IsSymm ∧ (assemble h N V).det ≠ 0
  rw [ADM.det_assemble _ _ _ hsym]
  exact ⟨ADM.assemble_symm _ _ _ hsym,
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hn)) hh.det_pos).ne⟩

/-- Strict room in the order-six norm allows a full two-sided ray at
each label. The time and size cap are independent of the variation. -/
theorem wardVariation_homogeneous (D : Canonical.Null.Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (hsize : xNorm 6 (energyData c z) < δ) (v : Label) :
    let W := faceWardVariation D v
    (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab)) ∧
    ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0 := by
  intro W
  let q (a : ℝ) := energyData c (z + a • v)
  have hq : SmoothFamily q univ := by
    simpa only [q,wardEnergy_ray,add_comm] using
      smoothFamily_kick (smoothFamily_ray (Canonical.CarrierLabels.smoothLabels c v))
        (Canonical.CarrierLabels.smoothLabels c z)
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
  let F (s : ℝ) := scalarPath (e.flow (q s))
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
  have hF : ContDiffOn ℝ ∞ (fun u : ℝ × Four => F u.1 u.2) (P ×ˢ S) := by
    simpa only [Function.comp_def,wardChartRearrange,F,Y,scalarPath] using
      hSc.comp wardChartRearrange_smooth.contDiffOn hMap
  have hreg (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      (M s p).IsSymm ∧ (M s p).det ≠ 0 := by
    obtain ⟨hi,hm⟩ := hY (s,p.1) ⟨hs.1,N.publicTime (hT p hp)⟩
    exact ray_metric_regular B hLift hi hm p.2
  have hsol (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      fieldEq c (M s) (F s) p = 0 :=
    (e.evolution (q s) δ (hq.1 s (mem_univ _)) (le_of_lt hs.2) hδ).2.2
      p.1 (hT p hp) |>.2.2.2 p.2
  let U := solvedFamilyDirection M F
  obtain ⟨hm,hf,he⟩ := solvedFamilyDirection_homogeneous (M := M) (F := F)
    hP h₀ hS hM hF hreg hsol
  have hMetric : EqOn W.1 U.1 S := by
    intro p hp
    exact HasDerivAt.deriv (show HasDerivAt (fun s => M s p) (U.1 p) 0 from by
      apply tensor_hasDerivAt_of_entries
      intro i j
      exact (((hM i j).contDiffAt ((hP.prod hS).mem_nhds ⟨h₀,hp⟩)).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt)
  refine ⟨fun n => ⟨(hm.of_le (by simp)).congr hMetric,hf.of_le (by simp)⟩,?_⟩
  intro p hp
  have hgp : W.1 =ᶠ[𝓝 p] U.1 :=
    mem_of_superset (hS.mem_nhds (show p ∈ S from hp)) fun _ h => hMetric h
  obtain ⟨hs,heq⟩ := he p hp
  have hstart : Canonical.restart e [(z,0)] 0 = q 0 := by
    simp [q,Canonical.restart,Canonical.follow]
  have hg : D.g = M 0 := by rw [Canonical.Null.Diamond.g,Canonical.waitMetric,Canonical.segment,hstart]
  have hφ : D.field = F 0 := by rw [Canonical.Null.Diamond.field,Canonical.waitScalar,Canonical.segment,hstart]
  rw [hg,hφ]
  refine ⟨hgp.eq_of_nhds.symm ▸ hs,?_⟩
  convert heq using 1
  funext s
  exact fieldEq_germ c (EventuallyEq.rfl.add (hgp.const_smul s)) EventuallyEq.rfl

end QG.Scalar.Measurements.Stations
