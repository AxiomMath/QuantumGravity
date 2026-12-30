import QG.Scalar.Geometry.Spacetime.HarmonicPatchSmooth
import QG.Scalar.Geometry.Spacetime.HarmonicComparisonWait
import QG.Scalar.Geometry.Spacetime.HarmonicWaitMetricJets

/-! A common harmonic coordinate patch for two matched canonical comparison
waits, with the exact metric and scalar slice data on the common target. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge

private theorem slice_derivative_equiv {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') {r : Space3} (hr : r ∈ O) :
    ∃ L : Space3 ≃L[ℝ] Space3,
      HasFDerivAt σ.toFun (L : Space3 →L[ℝ] Space3) r ∧
      HasFDerivAt σ.invFun (L.symm : Space3 →L[ℝ] Space3) (σ.toFun r) := by
  let s := σ.toFun r
  have hs : s ∈ O' := σ.maps hr
  have hF := ((σ.smooth 1).1.contDiffAt (hO.mem_nhds hr)).differentiableAt one_ne_zero
  have hG := ((σ.smooth 1).2.contDiffAt (hO'.mem_nhds hs)).differentiableAt one_ne_zero
  let D := fderiv ℝ σ.toFun r
  let E := fderiv ℝ σ.invFun s
  have hleft : σ.invFun ∘ σ.toFun =ᶠ[𝓝 r] id :=
    Filter.mem_of_superset (hO.mem_nhds hr) fun x hx => σ.leftInv hx
  have hright : σ.toFun ∘ σ.invFun =ᶠ[𝓝 s] id :=
    Filter.mem_of_superset (hO'.mem_nhds hs) fun x hx => σ.rightInv hx
  have hED : E.comp D = ContinuousLinearMap.id ℝ Space3 :=
    (hG.hasFDerivAt.comp r hF.hasFDerivAt).fderiv.symm.trans (hleft.fderiv_eq.trans fderiv_id)
  have hDE : D.comp E = ContinuousLinearMap.id ℝ Space3 := by
    have hF' : HasFDerivAt σ.toFun D (σ.invFun s) := (σ.leftInv hr).symm ▸ hF.hasFDerivAt
    exact (hF'.comp s hG.hasFDerivAt).fderiv.symm.trans (hright.fderiv_eq.trans fderiv_id)
  let L : Space3 ≃L[ℝ] Space3 :=
    { toLinearEquiv :=
        { D.toLinearMap with
          invFun := E
          left_inv := DFunLike.congr_fun hED
          right_inv := DFunLike.congr_fun hDE }
      continuous_toFun := D.continuous
      continuous_invFun := E.continuous }
  exact ⟨L,hF.hasFDerivAt,hG.hasFDerivAt⟩

private theorem comparisonWait_ADM_slice {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    (r : Space3) :
    let a := e.lift (e.flow y t)
    let A := comparisonWait e y δ t ht
    (A.cauchy.metric r).PosDef ∧ 0 < 1 + a.2.1 r := by
  intro a A
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hflow.2 t (Ioo_subset_Icc_self ht)
  obtain ⟨hh, hn, _, _⟩ := (e.constrained _ hb hs).1.margins r
  exact ⟨hh, hn⟩

private theorem comparisonWait_scalar_diff {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    (r : Space3) : DifferentiableAt ℝ (comparisonWait e y δ t ht).scalar (t,r) := by
  let A := comparisonWait e y δ t ht
  have hA := comparisonWait_solved e hy hsize hδ ht
  have hopen := hA.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hp : (t,r) ∈ A.times ×ˢ (univ : Set Space3) := ⟨ht,mem_univ _⟩
  exact (hA.scalar_smooth.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)

/-- The supplied coordinate functions on two canonical comparison waits
give smooth charts on a common open target patch. The metric values,
tangential jets, spatial metric velocities and scalar first jets match
on an open marked-slice neighborhood. -/
theorem comparisonWait_matched_harmonic_patch {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y z : Amp} {δ ε t s : ℝ}
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (hySize : xNorm 6 y ≤ δ) (hzSize : xNorm 6 z ≤ ε)
    (hδ : δ ∈ Ioc 0 e.small) (hε : ε ∈ Ioc 0 e.small)
    (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') (hM : σ.matches
      (comparisonWait e y δ t ht).cauchy (comparisonWait e z ε s hs).cauchy)
    {r : Space3} (hr : r ∈ O) {U U' : Set Four} (hU : IsOpen U) (hU' : IsOpen U')
    (hp : (t,r) ∈ U) (hp' : (s,σ.toFun r) ∈ U') {X Z : Index → Function4}
    (hX : ∀ i (n : ℕ), ContDiffOn ℝ n (X i) U)
    (hZ : ∀ i (n : ℕ), ContDiffOn ℝ n (Z i) U')
    (hXs : ∀ w ∈ O, coordinateMap X (t,w) = (0,w))
    (hZs : ∀ w ∈ O', coordinateMap Z (s,w) = (0,σ.invFun w))
    (hXn : ∀ w ∈ O, ∀ i,
      let a := e.lift (e.flow y t)
      fderiv ℝ (X i) (t,w)
        (admUnitNormal (1 + a.2.1 w) (WithLp.toLp 2 (fun j : Axis => a.2.2 j w))) = at4 (1,0) i)
    (hZn : ∀ w ∈ O', ∀ i,
      let a := e.lift (e.flow z s)
      fderiv ℝ (Z i) (s,w)
        (admUnitNormal (1 + a.2.1 w) (WithLp.toLp 2 (fun j : Axis => a.2.2 j w))) = at4 (1,0) i) :
    let A := comparisonWait e y δ t ht
    let B := comparisonWait e z ε s hs
    ∃ C D : OpenPartialHomeomorph Four Four, ∃ T : Set Space3,
      IsOpen T ∧ r ∈ T ∧ T ⊆ O ∧ C.source ⊆ U ∧ D.source ⊆ U' ∧
      (C : Four → Four) = coordinateMap X ∧ (D : Four → Four) = coordinateMap Z ∧
      (∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target ∧
        ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target) ∧
      ∀ w ∈ T, (0,w) ∈ C.target ∩ D.target ∧
        C.symm (0,w) = (t,w) ∧ D.symm (0,w) = (s,σ.toFun w) ∧
        pullMetric C.symm A.metric (0,w) = pullMetric D.symm B.metric (0,w) ∧
        (A.scalar ∘ C.symm) (0,w) = (B.scalar ∘ D.symm) (0,w) ∧
        fderiv ℝ (A.scalar ∘ C.symm) (0,w) = fderiv ℝ (B.scalar ∘ D.symm) (0,w) ∧
        (∀ i : Axis, matrixD (pullMetric C.symm A.metric) i.succ (0,w) =
          matrixD (pullMetric D.symm B.metric) i.succ (0,w)) ∧
        (∀ i j : Axis, matrixD (pullMetric C.symm A.metric) 0 (0,w) i.succ j.succ =
          matrixD (pullMetric D.symm B.metric) 0 (0,w) i.succ j.succ) ∧
        (A.cauchy.metric w).PosDef ∧
        pullMetric C.symm A.metric (0,w) = assemble (A.cauchy.metric w) 1 0 ∧
        0 < (fderiv ℝ C.symm (0,w) (1,0)).1 ∧
        0 < (fderiv ℝ D.symm (0,w) (1,0)).1 := by
  intro A B
  let a := e.lift (e.flow y t)
  let b := e.lift (e.flow z s)
  let N : Space3 → ℝ := fun w => 1 + a.2.1 w
  let P : Space3 → ℝ := fun w => 1 + b.2.1 w
  let V : Space3 → Space3 := fun w => WithLp.toLp 2 (fun j : Axis => a.2.2 j w)
  let W : Space3 → Space3 := fun w => WithLp.toLp 2 (fun j : Axis => b.2.2 j w)
  let I := ContinuousLinearEquiv.refl ℝ Space3
  have hId (w : Space3) : HasFDerivAt id (I : Space3 →L[ℝ] Space3) w := hasFDerivAt_id w
  obtain ⟨L, _, hInv⟩ := slice_derivative_equiv hO hO' σ hr
  have hr' := σ.maps hr
  have hN : 0 < N r := (comparisonWait_ADM_slice e hy hySize hδ ht r).2
  have hP : 0 < P (σ.toFun r) := (comparisonWait_ADM_slice e hz hzSize hε hs (σ.toFun r)).2
  obtain ⟨C, hpC, hsubC, hCX, hC, _, _⟩ := exists_smooth_ADM_coordinate_chart hU hO hr hp hX
    I (hId r) hXs hN (V r) (hXn r hr)
  obtain ⟨D, hpD, hsubD, hDZ, hD, _, _⟩ := exists_smooth_ADM_coordinate_chart hU' hO' hr' hp' hZ
    L.symm hInv hZs hP (W (σ.toFun r)) (hZn _ hr')
  let T₁ : Set Space3 := (fun w : Space3 => (t,w)) ⁻¹' C.source
  let G : Space3 → Four := fun w => (s,σ.toFun w)
  let T₂ : Set Space3 := O ∩ G ⁻¹' D.source
  have hT₁ : IsOpen T₁ := C.open_source.preimage (continuous_const.prodMk continuous_id)
  have hT₂ : IsOpen T₂ := (continuousOn_const.prodMk (σ.smooth 0).1.continuousOn)
    |>.isOpen_inter_preimage hO D.open_source
  let T : Set Space3 := T₁ ∩ T₂
  have hT : IsOpen T := hT₁.inter hT₂
  refine ⟨C, D, T, hT, ⟨hpC,hr,hpD⟩, fun _ h => h.2.1, hsubC,hsubD,hCX,hDZ,
    fun n => ⟨(hC n).1, (hC n).2, (hD n).1, (hD n).2⟩, ?_⟩
  suffices hData : ∀ w ∈ T, (0,w) ∈ C.target ∩ D.target ∧
      C.symm (0,w) = (t,w) ∧ D.symm (0,w) = (s,σ.toFun w) ∧
      fderiv ℝ C.symm (0,w) (1,0) = admUnitNormal (N w) (V w) ∧
      fderiv ℝ D.symm (0,w) (1,0) = admUnitNormal (P (σ.toFun w)) (W (σ.toFun w)) ∧
      pullMetric C.symm A.metric (0,w) = pullMetric D.symm B.metric (0,w) ∧
      (A.scalar ∘ C.symm) (0,w) = (B.scalar ∘ D.symm) (0,w) ∧
      fderiv ℝ (A.scalar ∘ C.symm) (0,w) = fderiv ℝ (B.scalar ∘ D.symm) (0,w) ∧
      (A.cauchy.metric w).PosDef ∧
      pullMetric C.symm A.metric (0,w) = assemble (A.cauchy.metric w) 1 0 by
    intro w hw
    obtain ⟨⟨hwC,hwD⟩,hYC,hYD,hCN₀,hDN₀,hMetric,hScalar,hScalarD,hPos,hNormal⟩ := hData w hw
    have hwO := hw.2.1
    have hσ := ((σ.smooth 1).1.contDiffAt (hO.mem_nhds hwO)).differentiableAt one_ne_zero
    have hCN := C.open_target.mem_nhds hwC
    have hDN := D.open_target.mem_nhds hwD
    have hCs := (hC 2).2.contDiffAt hCN
    have hDs := (hD 2).2.contDiffAt hDN
    have hA := comparisonWait_solved e hy hySize hδ ht
    have hB := comparisonWait_solved e hz hzSize hε hs
    have hAN := (hA.times_open.prod isOpen_univ).mem_nhds
      (show C.symm (0,w) ∈ A.times ×ˢ univ by rw [hYC]; exact ⟨ht,mem_univ _⟩)
    have hBN := (hB.times_open.prod isOpen_univ).mem_nhds
      (show D.symm (0,w) ∈ B.times ×ˢ univ by rw [hYD]; exact ⟨hs,mem_univ _⟩)
    have hDiffC := pullMetric_differentiableAt_entry hCs fun i j =>
      ((hA.metric_smooth i j).contDiffAt hAN).differentiableAt (by simp)
    have hDiffD := pullMetric_differentiableAt_entry hDs fun i j =>
      ((hB.metric_smooth i j).contDiffAt hBN).differentiableAt (by simp)
    refine ⟨⟨hwC,hwD⟩,hYC,hYD,hMetric,hScalar,hScalarD,fun i => ?_,fun i j => ?_,hPos,hNormal,?_,?_⟩
    · ext a b
      exact tangential_metric_jet_eq_on_slice hT
        (fun v hv => (hData v hv).2.2.2.2.2.1) hw hDiffC hDiffD i a b
    · have hEvC : (fun v : Space3 => C.symm (0,v)) =ᶠ[𝓝 w] fun v => (t,id v) :=
        Filter.mem_of_superset (hT.mem_nhds hw) fun v hv => (hData v hv).2.1
      have hEvD : (fun v : Space3 => D.symm (0,v)) =ᶠ[𝓝 w] fun v => (s,σ.toFun v) :=
        Filter.mem_of_superset (hT.mem_nhds hw) fun v hv => (hData v hv).2.2.1
      have hNormC : (fun v : Space3 => fderiv ℝ C.symm (0,v) (1,0)) =ᶠ[𝓝 w]
          fun v => admUnitNormal (N (id v)) (V (id v)) :=
        Filter.mem_of_superset (hT.mem_nhds hw) fun v hv => (hData v hv).2.2.2.1
      have hNormD : (fun v : Space3 => fderiv ℝ D.symm (0,v) (1,0)) =ᶠ[𝓝 w]
          fun v => admUnitNormal (P (σ.toFun v)) (W (σ.toFun v)) :=
        Filter.mem_of_superset (hT.mem_nhds hw) fun v hv => (hData v hv).2.2.2.2.1
      have hVelC := comparisonWait_pullMetric_spatial_time_jet e hy hySize hδ ht hCs
        (differentiableAt_id (x := w)) hEvC hNormC i j
      have hVelD := comparisonWait_pullMetric_spatial_time_jet e hz hzSize hε hs hDs
        hσ hEvD hNormD i j
      have hInc : HasDerivAt (fun v => ((v,w) : Four)) (1,0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w)
      have hJetC : HasDerivAt (fun v => pullMetric C.symm A.metric (v,w) i.succ j.succ)
          (matrixD (pullMetric C.symm A.metric) 0 (0,w) i.succ j.succ) 0 := by
        simpa only [Function.comp_def, matrixD_apply, d4, unit4, Fin.cases_zero] using
          (hDiffC i.succ j.succ).hasFDerivAt.comp_hasDerivAt 0 hInc
      have hJetD : HasDerivAt (fun v => pullMetric D.symm B.metric (v,w) i.succ j.succ)
          (matrixD (pullMetric D.symm B.metric) 0 (0,w) i.succ j.succ) 0 := by
        simpa only [Function.comp_def, matrixD_apply, d4, unit4, Fin.cases_zero] using
          (hDiffD i.succ j.succ).hasFDerivAt.comp_hasDerivAt 0 hInc
      rw [hJetC.unique hVelC, hJetD.unique hVelD, fderiv_id]
      exact congrArg (fun k : ℝ => 2*k) (((hM w hwO).2.2 (axis i) (axis j)).2)
    · rw [hCN₀]
      exact inv_pos.mpr (comparisonWait_ADM_slice e hy hySize hδ ht w).2
    · rw [hDN₀]
      exact inv_pos.mpr (comparisonWait_ADM_slice e hz hzSize hε hs (σ.toFun w)).2
  intro w hw
  have hwO := hw.2.1
  have hwO' := σ.maps hwO
  have hwC : (t,w) ∈ C.source := hw.1
  have hwD : (s,σ.toFun w) ∈ D.source := hw.2.2
  have hCq : C (t,w) = (0,w) := by
    rw [hCX]
    exact hXs w hwO
  have hDq : D (s,σ.toFun w) = (0,w) := by
    rw [hDZ, hZs _ hwO', σ.leftInv hwO]
  have hqC : (0,w) ∈ C.target := hCq ▸ C.map_source hwC
  have hqD : (0,w) ∈ D.target := hDq ▸ D.map_source hwD
  have hYC : C.symm (0,w) = (t,w) := hCq ▸ C.left_inv hwC
  have hYD : D.symm (0,w) = (s,σ.toFun w) := hDq ▸ D.left_inv hwD
  have hCS (v : Space3) (hv : v ∈ O) : C (t,v) = (0,v) := by
    rw [hCX]; exact hXs v hv
  have hDS (v : Space3) (hv : v ∈ O') : D (s,v) = (0,σ.invFun v) := by
    rw [hDZ]; exact hZs v hv
  have hXC : ∀ i, DifferentiableAt ℝ (X i) (t,w) := fun i =>
    ((hX i 1).contDiffAt (hU.mem_nhds (hsubC hwC))).differentiableAt (by simp)
  have hZD : ∀ i, DifferentiableAt ℝ (Z i) (s,σ.toFun w) := fun i =>
    ((hZ i 1).contDiffAt (hU'.mem_nhds (hsubD hwD))).differentiableAt (by simp)
  obtain ⟨M, hM₀, hM₁⟩ := slice_derivative_equiv hO hO' σ hwO
  obtain ⟨hh, hn⟩ := comparisonWait_ADM_slice e hy hySize hδ ht w
  obtain ⟨hk, hm⟩ := comparisonWait_ADM_slice e hz hzSize hε hs (σ.toFun w)
  have hF := hasFDerivAt_ADM_coordinateMap hO hwO
    (((hC 1).1.contDiffAt (C.open_source.mem_nhds hwC)).differentiableAt (by simp)) I (hId w) hCS
    hn (V w) (hCX.symm ▸ coordinateMap_fderiv_normal hXC (hXn w hwO))
  have hG := hasFDerivAt_ADM_coordinateMap hO' hwO'
    (((hD 1).1.contDiffAt (D.open_source.mem_nhds hwD)).differentiableAt (by simp)) M.symm hM₁ hDS
    hm (W (σ.toFun w)) (hDZ.symm ▸ coordinateMap_fderiv_normal hZD (hZn _ hwO'))
  have hF' := hasFDerivAt_inverse_ADM_coordinate hwC hCq
    (((hC 1).2.contDiffAt (C.open_target.mem_nhds hqC)).differentiableAt (by simp)) hn (V w) I hF
  have hG' := hasFDerivAt_inverse_ADM_coordinate hwD hDq
    (((hD 1).2.contDiffAt (D.open_target.mem_nhds hqD)).differentiableAt (by simp)) hm (W (σ.toFun w)) M.symm hG
  refine ⟨⟨hqC,hqD⟩,hYC,hYD, ?_, ?_,
    ?_⟩
  · rw [hF'.fderiv]
    exact admSliceJacobian_symm_time hn _ _
  · rw [hG'.fderiv]
    exact admSliceJacobian_symm_time hm _ _
  · have hhs := Matrix.isHermitian_iff_isSymm.mp hh.1
    have hks := Matrix.isHermitian_iff_isSymm.mp hk.1
    have hNormal := pullMetric_of_ADM_coordinate (g := A.metric) hYC hhs hn (V w) I rfl hF'
    have he : (Matrix.of fun i j => tensorPair (A.cauchy.metric w) (I.symm (axis i))
        (I.symm (axis j))) = A.cauchy.metric w := by
      ext i j
      simp [I, tensorPair, axis, PiLp.single_apply, mul_ite]
    rw [he] at hNormal
    obtain ⟨hMetric, hScalar, hScalarD⟩ :=
      matched_ADM_coordinate_data hO hM hwO hYC hYD hn hm (V w) (W (σ.toFun w)) I M.symm
        (fun v => by rw [hM₀.fderiv]; exact M.symm_apply_apply v) hhs hks rfl rfl hF' hG'
        (comparisonWait_scalar_diff e hy hySize hδ ht w)
        (comparisonWait_scalar_diff e hz hzSize hε hs (σ.toFun w))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (comparisonWait_scalar_normal_jet e hy hySize hδ ht w)
        (comparisonWait_scalar_normal_jet e hz hzSize hε hs (σ.toFun w))
    exact ⟨hMetric,hScalar,hScalarD,hh,hNormal⟩

end QG.Scalar.Geometry
