import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardDifferenceLinear
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardLate
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumGreen

/-! The advanced responses to a split compact Euler image. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Canonical.Null
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private launch_eq_smul from QG.Scalar.Measurements.Stations.Optics.StationLaunchSumGreen

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {D : Diamond e b z}

/-- The homogeneous difference is carried by the causal past of the three
compact loci. All statements concern the signed slab of the same diamond. -/
theorem seedMaster_wardDifference_fields (E : StationEquatorFamily D)
    {J K v : Source} (hJ : completeIn D J) (hK : completeIn D K)
    (hv : MetricSource v.1) (hvS : ∀ n : ℕ, ContDiff ℝ n v.2)
    (hEv : ∀ p : Four, p.1 ∈ D.slab →
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • v.1) (D.field + s • v.2) p)
        (J.1 p + K.1 p, J.2 p + K.2 p) 0) :
    let W := E.A ⟨J,hJ.1⟩ + E.A ⟨K,hK.1⟩ - v
    (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab)) ∧
    (∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0) ∧
    ∀ p : Four, p.1 ∈ D.slab → (W.1 p, W.2 p) ≠ 0 →
      ∃ q ∈ locus J ∪ (locus K ∪ locus v), Reaches D.g D.slab p q := by
  let U := E.A ⟨J, hJ.1⟩
  let V := E.A ⟨K, hK.1⟩
  let W := U + V - v
  have hU : Green c D.g D.field D.slab J U false := (E.green ⟨J, hJ.1⟩).2.1
  have hV : Green c D.g D.field D.slab K V false := (E.green ⟨K, hK.1⟩).2.1
  have hReg (n : ℕ) : ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab) :=
    ⟨((hU.1 n).1.add (hV.1 n).1).sub (hv.2.1 n).contDiffOn,
      ((hU.1 n).2.add (hV.1 n).2).sub (hvS n).contDiffOn⟩
  have hSol (p : Four) (hp : p.1 ∈ D.slab) : (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0 := by
    refine ⟨((hU.2 p hp).1.add (hV.2 p hp).1).sub (hv.2.2 p), ?_⟩
    have hOpen : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
    have hNear := hOpen.mem_nhds (show p ∈ Prod.fst ⁻¹' D.slab from hp)
    have hg (i j : Index) : ContDiffAt ℝ 2 (fun q => D.g q i j) p :=
      ((wardBackground_smooth D i j).contDiffAt hNear).of_le (by simp)
    have hφ : ContDiffAt ℝ 2 D.field p :=
      ((station_scalar_smooth D).contDiffAt hNear).of_le (by simp)
    have hdet := isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
    have hBg := original_symm (D := D) p hp
    have hBgEq := facePast_originalFieldEq (D := D) hp
    have hUm := contDiffAt_metric_iff.mp (((hU.1 2).1).contDiffAt hNear)
    have hVm := contDiffAt_metric_iff.mp (((hV.1 2).1).contDiffAt hNear)
    have hUs := (hU.1 2).2.contDiffAt hNear
    have hVs := (hV.1 2).2.contDiffAt hNear
    have hSum := seedMaster_hasDerivAt_fieldEq_add hg hφ hdet hBg hBgEq hUm hUs hVm hVs
      (hU.2 p hp).2.1 (hV.2 p hp).2.1
    have hvNeg := launch_eq_smul (-1) (hEv p hp)
    simp only [neg_one_smul] at hvNeg
    have hEq := seedMaster_hasDerivAt_fieldEq_add hg hφ hdet hBg hBgEq
      (fun i j => (hUm i j).add (hVm i j)) (hUs.add hVs)
      (fun i j => (contDiffAt_metric_iff.mp (hv.2.1 2).contDiffAt i j).neg)
      ((hvS 2).contDiffAt.neg) hSum hvNeg
    have hAdd : (J.1 p, J.2 p) + (K.1 p, K.2 p) = (J.1 p + K.1 p, J.2 p + K.2 p) := rfl
    simpa only [W, ← sub_eq_add_neg, hAdd, sub_self] using hEq
  refine ⟨hReg,hSol,?_⟩
  intro p hp hNe
  by_cases hvp : p ∈ locus v
  · exact ⟨p,Or.inr (Or.inr hvp),Relation.ReflTransGen.refl⟩
  by_cases hu : (U.1 p,U.2 p) ≠ 0
  · obtain ⟨q,hq,hreach⟩ := (hU.2 p hp).2.2 hu
    exact ⟨q,Or.inl hq,hreach⟩
  have hw : (V.1 p,V.2 p) ≠ 0 := by
    intro h
    obtain ⟨hm,hs⟩ := source_off_locus hvp
    apply hNe
    change (U.1 p,U.2 p) + (V.1 p,V.2 p) - (v.1 p,v.2 p) = 0
    rw [not_ne_iff.mp hu,h,hm,hs,zero_add,show (0,0) = (0 : Tensor × ℝ) from rfl,sub_zero]
  obtain ⟨q,hq,hreach⟩ := (hV.2 p hp).2.2 hw
  exact ⟨q,Or.inr (Or.inl hq),hreach⟩

/-- A compact variation and any two advanced responses whose sources add to its
Euler image differ by a homogeneous variation that pairs to zero. -/
theorem seedMaster_wardDifference (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ)) (E : StationEquatorFamily D)
    {J K v : Source} (hJ : completeIn D J) (hK : completeIn D K)
    (hv : MetricSource v.1) (hvC : HasCompactSupport v.2) (hvS : ∀ n : ℕ, ContDiff ℝ n v.2)
    (hSub : locus v ⊆ D.domain)
    (hEv : ∀ p : Four, p.1 ∈ D.slab →
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • v.1) (D.field + s • v.2) p)
        (J.1 p + K.1 p, J.2 p + K.2 p) 0)
    (S : StationSlabSource D) :
    sourcePair D.g S.val (E.A ⟨J, hJ.1⟩ + E.A ⟨K, hK.1⟩ - v) = 0 := by
  let U := E.A ⟨J, hJ.1⟩
  let V := E.A ⟨K, hK.1⟩
  let W := U + V - v
  obtain ⟨hReg,hSol,hPast⟩ := seedMaster_wardDifference_fields E hJ hK hv hvS hEv
  have hCv : IsCompact (locus v) := hv.1.union hvC
  let B := locus J ∪ (locus K ∪ locus v)
  let dates := insert 0 (Prod.fst '' B)
  have hBC : IsCompact B := (completeSource_locus_compact hJ.1).union
    ((completeSource_locus_compact hK.1).union hCv)
  have hDates : dates ⊆ D.slab := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ⟨p, hp, rfl⟩
    · rw [hSlab]
      exact ⟨neg_lt_zero.mpr hτ, hτ⟩
    · rcases hp with hp | hp
      · exact hJ.1.2.2.2.1 (mem_image_of_mem Prod.fst hp)
      rcases hp with hp | hp
      · exact hK.1.2.2.2.1 (mem_image_of_mem Prod.fst hp)
      · exact D.regular.2.1 (stationPrior_domain_dates D (subset_closure (hSub hp)))
  obtain ⟨t, ht, hmax⟩ := ((hBC.image continuous_fst).insert 0).exists_isGreatest
    (show dates.Nonempty from ⟨0, mem_insert _ _⟩)
  have hBound (p : Four) (hp : p ∈ B) : p.1 ≤ t :=
    hmax (mem_insert_of_mem _ (mem_image_of_mem Prod.fst hp))
  refine seedMaster_wardLate hτ hSlab hd E S W hReg hSol (hDates ht) ?_
  intro p hp htp
  have hzero : (W.1 p,W.2 p) = 0 := by
    by_contra h
    obtain ⟨q,hq,hreach⟩ := hPast p hp h
    exact (not_lt_of_ge ((reaches_time_le hreach).trans (hBound q hq))) htp
  exact ⟨congrArg Prod.fst hzero,congrArg Prod.snd hzero⟩

/-- Where the retarded response to J and the advanced response to K have
zero germs, the signed response to J has the germ of the compact variation
plus the homogeneous advanced difference. -/
theorem seedMaster_wardDifference_germ (E : StationEquatorFamily D) (J K : StationSlabSource D)
    (v : Source) {p : Four}
    (hR : ZeroPerturbationGerm (E.R J) p) (hA : ZeroPerturbationGerm (E.A K) p) :
    let W := E.A J + E.A K - v
    (E.A J - E.R J).1 =ᶠ[𝓝 p] (v + W).1 ∧
      (E.A J - E.R J).2 =ᶠ[𝓝 p] (v + W).2 := by
  intro W
  refine ⟨?_, ?_⟩
  · filter_upwards [hR.1, hA.1] with q hRq hAq
    change (E.A J).1 q - (E.R J).1 q = v.1 q + ((E.A J).1 q + (E.A K).1 q - v.1 q)
    rw [show (E.R J).1 q = 0 from hRq, show (E.A K).1 q = 0 from hAq, sub_zero, add_zero]
    abel
  · filter_upwards [hR.2, hA.2] with q hRq hAq
    change (E.A J).2 q - (E.R J).2 q = v.2 q + ((E.A J).2 q + (E.A K).2 q - v.2 q)
    rw [show (E.R J).2 q = 0 from hRq, show (E.A K).2 q = 0 from hAq, sub_zero, add_zero]
    abel

end QG.Scalar.Measurements.Stations
