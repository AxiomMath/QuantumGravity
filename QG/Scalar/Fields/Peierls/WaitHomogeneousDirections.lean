import QG.Scalar.Fields.Peierls.WaitChartFamily
import QG.Scalar.Fields.Peierls.WaitSolvedVariation
import QG.Scalar.Fields.Peierls.WaitSolvedLegendre
import QG.Scalar.Fields.Peierls.WaitPathLegendre
import QG.Scalar.Fields.Peierls.WaitMarkedTangent
import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection
import QG.Scalar.Geometry.Flow.EinsteinTensorEvolution
import QG.Scalar.Geometry.Flow.JointFlowRegularity

/-! Homogeneous Einstein variations on the actual wait from physical label rays. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet Canonical.BH.RegularFlow
open QG.Geometry (longitudinal divergence)
open private actualWaitRay abs_le_of_mem_signed from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private assembled_slice_chart_value from QG.Scalar.Fields.Slices.SliceSourcedSpacetime
open private conformalEvaluation longitudinalEvaluation longitudinalEvaluation_apply
  from QG.Scalar.Geometry.Flow.GraphTensorRates
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 2048

private theorem chart_tangent_of_coordinate_ray {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {v : Amp} (hY : ∀ᶠ s in 𝓝 0, SmoothEnergy (y s))
    (hy : inBall B.radius (y 0))
    (hD : HasDerivAt (fun s => coordinates 2 (y s)) (coordinates 2 v) 0)
    (r : Space3) :
    let p : FieldInput := (coordinates 2 (y 0), B.w (coordinates 2 (y 0)))
    let V := stationarySliceChartDirection B (y 0) v
    (∀ i j, HasDerivAt (fun s => liftMetric c (y s) (B.lift (y s)) r i j)
      (sliceChartMetricTangent c p V r i j) 0) ∧
    HasDerivAt (fun s => position (y s) sc r) (sliceChartScalarTangent V r) 0 := by
  dsimp only
  let P : FieldInput := (coordinates 2 (y 0), B.w (coordinates 2 (y 0)))
  let V := stationarySliceChartDirection B (y 0) v
  have hGraph :=
    (B.graph_analytic _ (reading_coordinates_ball B hy)).differentiableAt.hasFDerivAt
  have hP : HasDerivAt (fun s => (coordinates 2 (y s), B.w (coordinates 2 (y s)))) V 0 :=
    hD.prodMk (hGraph.comp_hasDerivAt 0 hD)
  refine ⟨fun i j => ?_,?_⟩
  · apply ((sliceChartMetric_hasFDerivAt c P r i j).comp_hasDerivAt 0 hP).congr_of_eventuallyEq
    filter_upwards [hY] with s hs
    exact (assembled_slice_chart_value c hs _ r i j).symm
  · let E := (BoundedContinuousFunction.evalCLM ℝ r).comp strongReadingScalar
    have hval := E.hasFDerivAt.comp_hasDerivAt 0 hD
    apply hval.congr_of_eventuallyEq
    filter_upwards [hY] with s hs
    exact (strongReadingScalar_eq hs r).symm

private theorem canonical_tangent_of_coordinate_ray {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {v : Amp} (hY : ∀ᶠ s in 𝓝 0, SmoothEnergy (y s))
    (hy : inBall B.radius (y 0)) (hv : SmoothEnergy v)
    (hD : HasDerivAt (fun s => coordinates 2 (y s)) (coordinates 2 v) 0)
    (r : Space3) :
    let W := (stationarySliceChartDirection B (y 0) v).2
    let Z := candidateRayVelocity c v W r
    (∀ i j, HasDerivAt (fun s => spatialMetric c (y s) (B.lift (y s)) r i j) (Z.metric i j) 0) ∧
    (∀ i j, HasDerivAt (fun s => spatialMomentum c (y s) (B.lift (y s)) r i j) (Z.momentum i j) 0) ∧
    HasDerivAt (fun s => position (y s) sc r) Z.phi 0 ∧
    HasDerivAt (fun s => velocity (y s) sc r) Z.pi 0 := by
  intro W Z
  have hGraph :=
    (B.graph_analytic _ (reading_coordinates_ball B hy)).differentiableAt.hasFDerivAt
  have hG : HasDerivAt (fun s => B.w (coordinates 2 (y s))) W 0 :=
    hGraph.comp_hasDerivAt 0 hD
  have hQ (a : Component) : HasDerivAt (fun s => position (y s) a r) (position v a r) 0 := by
    have h := (positionEvaluation 2 a r).hasFDerivAt.comp_hasDerivAt 0 hD
    rw [positionEvaluation_eq le_rfl (hv 2)] at h
    exact h.congr_of_eventuallyEq (hY.mono fun s hs => (positionEvaluation_eq le_rfl (hs 2) a r).symm)
  have hP (a : Component) : HasDerivAt (fun s => velocity (y s) a r) (velocity v a r) 0 := by
    have h := (velocityEvaluation 2 a r).hasFDerivAt.comp_hasDerivAt 0 hD
    rw [velocityEvaluation_eq le_rfl (hv 2)] at h
    exact h.congr_of_eventuallyEq (hY.mono fun s hs => (velocityEvaluation_eq le_rfl (hs 2) a r).symm)
  refine ⟨fun i j => ?_,fun i j => ?_,hQ sc,hP sc⟩
  · have h := (((conformalEvaluation r).hasFDerivAt.comp_hasDerivAt 0 hG).const_add 1).mul_const (kr i j)
    exact h.add ((hQ (tt i j)).const_mul c.kappa)
  · have h := (longitudinalEvaluation r i j).hasFDerivAt.comp_hasDerivAt 0 hG
    rw [longitudinalEvaluation_apply] at h
    have hrate := ((hP (tt i j)).div_const c.kappa).add h
    change HasDerivAt _ (Z.momentum i j) 0 at hrate
    apply hrate.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro s
    change spatialMomentum c (y s) (B.lift (y s)) r i j =
      velocity (y s) (tt i j) r / c.kappa + longitudinalEvaluation r i j (B.w (coordinates 2 (y s)))
    rw [longitudinalEvaluation_apply]
    simp only [spatialMomentum,StationaryEnergy.lift,Matrix.of_apply,longitudinal,divergence]
    ring

/-- The physical label rays at the opening of a matched wait supply
smooth homogeneous spacetime tests. At each interior slice the tests
are the stationary chart variation of the propagated free direction.
The size and time caps are chosen before the history and label. -/
theorem EinsteinFlow.wait_homogeneous_label_directions {c : Constants} (F : EinsteinFlow c) :
    ∃ δ₀ > 0, δ₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow →
        e.lift = F.base.lift → e.small ≤ δ₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ z : Label, ∃ u : Source,
          (∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
            ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i)) ∧
          (∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
            HasDerivAt (fun s : ℝ => fieldEq c
              (Canonical.waitMetric e d i + s • u.1) (Canonical.waitScalar e d i + s • u.2) p) 0 0) ∧
          ∀ t ∈ interior d i, ∃ v, AmpCore c v ∧
            toAmp c (F.tangent (Canonical.restart e d i) (energyData c z) t) =ᵐ[volume] toAmp c v ∧
            ∀ r : Space3,
              let y := Canonical.segment e d i t
              let P : FieldInput := (coordinates 2 y, F.base.w (coordinates 2 y))
              let V := stationarySliceChartDirection F.base y v
              u.1 (t,r) = sliceChartMetricTangent c P V r ∧
                u.2 (t,r) = sliceChartScalarTangent V r ∧
              boundaryLegendreDirection c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) u (t,r) =
                candidateRayVelocity c v V.2 r := by
  obtain ⟨δE,hδE,_,hRec,hE⟩ := F.geometric_evolution
  obtain ⟨δF,hδF,hδFF,τF,hτF,hτFF,hFamily⟩ := F.family_smooth_buffered_below hδE
  obtain ⟨δR,hδR,_,τR,hτR,_,hRay⟩ := actualWaitRay F
  refine ⟨min δF δR, lt_min hδF hδR, (min_le_left ..).trans hδFF,
    min τF τR, lt_min hτF hτR, (min_le_left ..).trans hτFF, ?_⟩
  intro x e hflow hlift hsmall htime d i hd hi z
  obtain ⟨hy,δ,hδ,hsize,hwait⟩ := regular_restart e hd hi
  let y := Canonical.restart e d i
  let w := energyData c z
  let q (s : ℝ) := y + s • w
  have hq₀ : q 0 = y := by simp [q]
  have hw := Canonical.CarrierLabels.smoothLabels c z
  have hq : Canonical.TangentBuffer.SmoothFamily q univ := by
    simpa only [q, add_comm] using smoothFamily_kick (smoothFamily_ray hw) hy
  have hqD : RayDerivative c q w := by
    simpa only [q, add_comm, w] using (rayDerivative_label c z).kick hy
  obtain ⟨ρ,hρ,_,T,hT,ε,_,hε,hεT,hData,hCoords,_⟩ := hFamily
    isOpen_univ (mem_univ (0 : ℝ)) hq (by rwa [hq₀])
    ⟨hδ.1,hδ.2.trans (hsmall.trans (min_le_left ..))⟩
  let I := interior d i
  let S : Set Four := Prod.fst ⁻¹' I
  let P := Metric.ball (0 : ℝ) ρ
  let Y (s : ℝ × ℝ) := F.flow (q s.1) s.2
  let M (s : ℝ) := metricPath c F.base.lift (F.flow (q s))
  let Φ (s : ℝ) := scalarPath (F.flow (q s))
  have htSmall (t : ℝ) (ht : t ∈ I) : |t| ≤ e.time / δ := by
    have ht' := uIoo_subset_uIcc_self ht
    exact (abs_le_of_mem_signed ht').trans hwait
  have hI (t : ℝ) (ht : t ∈ I) : t ∈ Ioo (-T) T :=
    abs_lt.mp ((htSmall t ht).trans_lt
      ((div_le_div_of_nonneg_right (htime.trans (min_le_left ..)) hδ.1.le).trans_lt hT))
  have hY (s : ℝ × ℝ) (hs : s ∈ P ×ˢ Ioo (-T) T) :
      inBall F.base.radius (Y s) ∧ SmoothEnergy (Y s) := by
    have H := (hData s.1 hs.1).2.2.2 s.2 (Ioo_subset_Icc_self hs.2)
    exact ⟨⟨H.1.1,H.1.2.trans_le (F.subset.trans F.gradient.subset)⟩, H.2.1⟩
  obtain ⟨hM,hΦ⟩ := stationarySlice_family_contDiffOn F.base hY hCoords
  let rearrange (p : ℝ × Four) : (ℝ × ℝ) × Space3 := ((p.1,p.2.1),p.2.2)
  have hr : ContDiff ℝ ∞ rearrange :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hrmap : MapsTo rearrange (P ×ˢ S) ((P ×ˢ Ioo (-T) T) ×ˢ univ) :=
    fun p hp => ⟨⟨hp.1,hI p.2.1 hp.2⟩, mem_univ _⟩
  have hrP : ContDiffOn ℝ ∞ rearrange (P ×ˢ S) := hr.contDiffOn
  have hMP (j k : Index) : ContDiffOn ℝ ∞ (fun p : ℝ × Four => M p.1 p.2 j k) (P ×ˢ S) :=
    by simpa only [Function.comp_def,rearrange,M,Y,metricPath] using
      (hM j k).comp (f := rearrange) hrP hrmap
  have hΦP : ContDiffOn ℝ ∞ (fun p : ℝ × Four => Φ p.1 p.2) (P ×ˢ S) :=
    by simpa only [Function.comp_def,rearrange,Φ,Y,scalarPath] using
      hΦ.comp (f := rearrange) hrP hrmap
  have hReg (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      (M s p).IsSymm ∧ (spatialBlock (M s p)).PosDef ∧ (M s p).det < 0 := by
    have h := hY (s,p.1) ⟨hs,hI p.1 hp⟩
    let u := Y (s,p.1)
    let h3 := spatialMetric c u (F.base.lift u) p.2
    let N := 1 + (F.base.lift u).2.1 p.2
    let V := fun k => (F.base.lift u).2.2 k p.2
    have hPt := Canonical.Energy.regularPoint_of_stationary (F.base.constrained u h.1 h.2).1 h.2
    have hH : h3.PosDef := hPt.positive p.2
    have hN : 0 < N := hPt.lapse p.2
    have hSym := Matrix.isHermitian_iff_isSymm.mp hH.1
    change (assemble h3 N V).IsSymm ∧ (spatialBlock (assemble h3 N V)).PosDef ∧
      (assemble h3 N V).det < 0
    rw [ADM.det_assemble _ _ _ hSym, Canonical.Energy.spatialBlock_assemble]
    exact ⟨ADM.assemble_symm _ _ _ hSym, hH, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hN)) hH.det_pos⟩
  have hEq (s : ℝ) (hs : s ∈ P) (p : Four) (hp : p ∈ S) :
      fieldEq c (M s) (Φ s) p = 0 := by
    have h := hData s hs
    have ht : |p.1| < T := abs_lt.mpr (hI p.1 hp)
    have hT' : T ≤ 4 * F.time / ε := by
      simpa only [mul_div_assoc] using hεT.trans (le_mul_of_one_le_left
        (div_pos F.sizes.2.1 hε.1).le (by norm_num : (1 : ℝ) ≤ 4))
    exact hE _ _ h.1 h.2.1 hε _ (abs_lt.mp (ht.trans_le hT')) p.2
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_fst
  obtain ⟨hUm,hUφ,hUE⟩ := solvedFamilyDirection_homogeneous (c := c)
    Metric.isOpen_ball (Metric.mem_ball_self hρ) hS hMP hΦP
    (fun s hs p hp => ⟨(hReg s hs p hp).1,(hReg s hs p hp).2.2.ne⟩) hEq
  let U := solvedFamilyDirection M Φ
  have hm : M 0 = Canonical.waitMetric e d i := by simp [M,q,y,Canonical.waitMetric,Canonical.segment,hflow,hlift]
  have hφ : Φ 0 = Canonical.waitScalar e d i := by simp [Φ,q,y,Canonical.waitScalar,Canonical.segment,hflow]
  refine ⟨U,fun n => ⟨hUm.of_le (by simp),hUφ.of_le (by simp)⟩, ?_, ?_⟩
  · intro p hp
    simpa only [hm,hφ] using hUE p hp
  · intro t ht
    obtain ⟨v,hv,hvAmp⟩ := hRay (t := t)
      ⟨hδ.1,hδ.2.trans (hsmall.trans (min_le_right ..))⟩
      (by rwa [hq₀]) (by rwa [hq₀])
      ((htSmall t ht).trans (div_le_div_of_nonneg_right (htime.trans (min_le_right ..)) hδ.1.le)) hqD
    have hCnear : ∀ᶠ s in 𝓝 0, s ∈ P := Metric.ball_mem_nhds 0 hρ
    have hnear : ∀ᶠ s in 𝓝 0, SmoothEnergy (F.flow (q s) t) :=
      hCnear.mono fun s hs => (hY (s,t) ⟨hs,hI t ht⟩).2
    have hcentral : inBall F.base.radius (F.flow (q 0) t) :=
      (hY (0,t) ⟨Metric.mem_ball_self hρ,hI t ht⟩).1
    have hyEq : F.flow (q 0) t = Canonical.segment e d i t := by
      rw [hq₀, Canonical.segment, hflow]
    refine ⟨v,hv.core,by rwa [hq₀] at hvAmp,fun r => ?_⟩
    obtain ⟨hMder,hΦder⟩ := chart_tangent_of_coordinate_ray F.base hnear hcentral
      (hv.strong 2) r
    obtain ⟨hHder,hPder,hQder,hPider⟩ := canonical_tangent_of_coordinate_ray F.base hnear hcentral
      hv.core.1 (hv.strong 2) r
    have h₀ : (0 : ℝ) ∈ P := Metric.mem_ball_self hρ
    have hC (s : ℝ) (hs : s ∈ P) :
        densitized c (M s) (t,r) = spatialMomentum c (Y (s,t)) (F.base.lift (Y (s,t))) r ∧
        scalarPi (M s,Φ s) (t,r) = velocity (Y (s,t)) sc r := by
      have h := hData s hs
      have hrec := hRec (q s) ε h.1 h.2.1 hε
      have hTmem : Ioo (-T) T ⊆ Icc (-(F.time / ε)) (F.time / ε) :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg hεT) hεT)
      obtain ⟨D,hD,hDI,hDf⟩ := hrec.smooth
      have hstat (u : ℝ) (hu : u ∈ Ioo (-T) T) :
          SmoothEnergy (Y (s,u)) ∧ Canonical.Energy.Stationary c (Y (s,u)) 0 (F.base.lift (Y (s,u))) := by
        have h := hY (s,u) ⟨hs,hu⟩
        exact ⟨h.2,(F.base.constrained _ h.1 h.2).1⟩
      have hDsub := prod_mono (hTmem.trans hDI) (subset_refl (univ : Set Space3))
      have hDf' : Canonical.RegularSlices.SmoothFields F.base.lift (F.flow (q s)) (Ioo (-T) T) :=
        ⟨fun j => (hDf.position j).mono hDsub, fun j => (hDf.velocity j).mono hDsub,
          hDf.conformal.mono hDsub, fun j => (hDf.longitudinal j).mono hDsub,
          hDf.lapse.mono hDsub, fun j => (hDf.shift j).mono hDsub⟩
      exact metricPath_legendre_eq isOpen_Ioo hDf' hstat
        (fun u hu => hrec.velocity u (hTmem hu)) (hI t ht) r
    obtain ⟨hLg,hLp,hLq,hLπ⟩ := solvedFamilyDirection_legendre (c := c)
      Metric.isOpen_ball h₀ hS hMP hΦP (fun s hs p hp => (hReg s hs p hp).1)
      (show (t,r) ∈ S from ht) (hReg 0 h₀ (t,r) ht).2.1 (hReg 0 h₀ (t,r) ht).2.2
    have hpder (j k : Axis) := (hPder j k).congr_of_eventuallyEq (hCnear.mono fun s hs =>
      congrArg (fun D : Mat3 => D j k) (hC s hs).1)
    have hπder := hPider.congr_of_eventuallyEq (hCnear.mono fun s hs => (hC s hs).2)
    rw [hyEq] at hMder hΦder
    refine ⟨Matrix.ext fun j k => (hMder j k).deriv, hΦder.deriv, ?_⟩
    rw [← hm, ← hφ, ← hyEq]
    apply direction_ext
    · exact Matrix.ext fun j k => (hLg j k).trans (hHder j k).deriv
    · exact Matrix.ext fun j k => (hLp j k).trans (hpder j k).deriv
    · exact hLq.trans hQder.deriv
    · exact hLπ.trans hπder.deriv

end QG.Scalar.Fields
