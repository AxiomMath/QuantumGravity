import QG.Scalar.Geometry.Spacetime.RestartChartTransition
import QG.Scalar.Geometry.Spacetime.BoundaryExtensionChart
import QG.Scalar.Geometry.Spacetime.BoundaryRestartMatch

/-! Harmonic continuation across a spacelike section of the comparison closure. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

theorem SolvedWait.einsteinScalarOn {c : Constants} {A : Wait} (hA : SolvedWait c A)
    (hSymm : ∀ p : Four, p.1 ∈ A.times → (A.metric p).IsSymm) :
    EinsteinScalarOn c A.metric A.scalar (A.times ×ˢ (univ : Set Space3)) :=
  ⟨hA.metric_smooth,hA.scalar_smooth,fun p hp => hSymm p hp.1,
    fun p hp => isUnit_iff_ne_zero.mpr (hA.margins p hp.1).2.2.ne,
    fun p hp => hA.equations p hp.1⟩

/-- A spacelike section in the relative comparison closure has a smooth
restart isometry. Its first jet on the section is that of the prescribed
smooth boundary extension. -/
theorem Identification.exists_spacelike_restart_isometry {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hSymA : ∀ p : Four, p.1 ∈ A.times → (A.metric p).IsSymm)
    (hSymB : ∀ p : Four, p.1 ∈ B.times → (B.metric p).IsSymm)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {W W' : Set Four} (hW : IsOpen W) (_hW' : IsOpen W')
    (hWA : W ⊆ A.times ×ˢ univ) (hWB : W' ⊆ B.times ×ˢ univ)
    {H : Four → Four} (hH : ContDiffOn ℝ ∞ H W) (hMap : MapsTo H W W')
    (hEq : EqOn H F.toFun (W ∩ F.source))
    {z : Four} (hz : z ∈ W) (hJ : IsUnit (jacobian H z).det)
    {S : Set Space3} (hS : IsOpen S) (hzS : z.2 ∈ S)
    {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f S) (hfz : f z.2 = z.1)
    (hSection : ∀ x ∈ S, (f x,x) ∈ W ∩ closure F.source ∧ ∀ v : Space3, v ≠ 0 →
      0 < metricPair (A.metric (f x,x)) (fderiv ℝ f x v,v) (fderiv ℝ f x v,v)) :
    ∃ E : OpenPartialHomeomorph Four Four, ∃ T : Set Space3,
      (∀ n : ℕ, ContDiffOn ℝ n E E.source ∧ ContDiffOn ℝ n E.symm E.target) ∧
      E.source ⊆ W ∧ E.target ⊆ W' ∧ IsOpen T ∧ z.2 ∈ T ∧
      (∀ p ∈ E.source, A.scalar p = B.scalar (E p)) ∧
      (∀ p ∈ E.source, ∀ v w, metricPair (A.metric p) v w =
        metricPair (B.metric (E p)) (fderiv ℝ E p v) (fderiv ℝ E p w)) ∧
      ∀ w ∈ T, (f w,w) ∈ E.source ∧ E (f w,w) = H (f w,w) ∧
        fderiv ℝ E (f w,w) = fderiv ℝ H (f w,w) := by
  obtain ⟨X,hzX,hXW,hXEq,hXF,hXB⟩ :=
    exists_boundary_extension_chart_order hW hz (by simp : (∞ : ℕ∞ω) ≠ 0) hH hJ
  let R₀ := restartGraphChart hS hf.continuousOn
  let R := (R₀.symm.restrOpen X.source X.open_source).symm
  let R' := R.trans X
  let q₀ : Four := (0,z.2)
  have hRz : R q₀ = z := by change (0 + f z.2,z.2) = z; simp [hfz]
  have hq₀ : q₀ ∈ R.source := ⟨⟨mem_univ _,hzS⟩,by change R₀ q₀ ∈ X.source; rwa [show R₀ q₀ = z from hRz]⟩
  have hRX : R.target ⊆ X.source := fun _ hp => hp.2
  have hRSource : R.source ⊆ R'.source := fun q hq => ⟨hq,hRX (R.map_source hq)⟩
  have hRW : R.target ⊆ W := hRX.trans hXW
  have hR'W : R'.target ⊆ W' := by
    intro p hp
    have he := hXEq (X.map_target hp.1)
    have hm := hMap (hXW (X.map_target hp.1))
    rw [← he, X.right_inv hp.1] at hm
    exact hm
  have hRdiff (n : ℕ) : ContDiffOn ℝ n R R.source ∧ ContDiffOn ℝ n R.symm R.target := by
    have h := restartGraphChart_contDiffOn hS (hf.of_le (by simp) : ContDiffOn ℝ n f S)
    exact ⟨h.1.mono inter_subset_left,h.2.mono inter_subset_left⟩
  have hXdiff (n : ℕ) : ContDiffOn ℝ n X X.source ∧ ContDiffOn ℝ n X.symm X.target :=
    ⟨hXF.of_le (by simp),hXB.of_le (by simp)⟩
  have hR'diff (n : ℕ) := smooth_openPartialHomeomorph_trans R X (hRdiff n) (hXdiff n)
  let g := pullMetric R A.metric
  let k := pullMetric R' B.metric
  let φ := A.scalar ∘ R
  let ψ := B.scalar ∘ R'
  have hg : EinsteinScalarOn c g φ R.source :=
    (hA.einsteinScalarOn hSymA).pullback R (hRW.trans hWA) hRdiff
  have hk : EinsteinScalarOn c k ψ R'.source :=
    (hB.einsteinScalarOn hSymB).pullback R' (hR'W.trans hWB) hR'diff
  let S₀ := S ∩ (fun w : Space3 => ((0,w) : Four)) ⁻¹' R.source
  have hS₀ : IsOpen S₀ := hS.inter (R.open_source.preimage (continuous_const.prodMk continuous_id))
  have hz₀ : z.2 ∈ S₀ := ⟨hzS,hq₀⟩
  have hRed (q : Four) (hq : q ∈ R.source) : R' =ᶠ[𝓝 q] H ∘ R := by
    filter_upwards [R.open_source.mem_nhds hq] with p hp
    exact hXEq (hRX (R.map_source hp))
  have hData (w : Space3) (hw : w ∈ S₀) : (0,w) ∈ R.source ∩ R'.source ∧
      g (0,w) = k (0,w) ∧
      (∀ i j, fderiv ℝ (fun p => g p i j) (0,w) = fderiv ℝ (fun p => k p i j) (0,w)) ∧
      φ (0,w) = ψ (0,w) ∧ fderiv ℝ φ (0,w) = fderiv ℝ ψ (0,w) := by
    have hR₂ := flattenRestartGraph_contDiffOn (hf.of_le (by norm_num) : ContDiffOn ℝ 2 f S)
    obtain ⟨hv,hD,hφ,hDφ⟩ := Identification.boundary_first_jets_after_flattening F hA hB
      hW R.open_source (hH.of_le (by simp)) (hR₂.mono inter_subset_left) hEq hWA (fun _ hp => hWB (hMap hp))
      (fun _ hp => hRW (R.map_source hp)) hw.2 (by
        change (0 + f w,w) ∈ closure F.source
        rw [zero_add]
        exact (hSection w hw.1).1.2)
    have hGerm : k =ᶠ[𝓝 (0,w)] pullMetric (H ∘ R) B.metric := by
      filter_upwards [R.open_source.mem_nhds (show (0,w) ∈ R.source from hw.2)] with q hq
      change pullMetric R' B.metric q = pullMetric (H ∘ R) B.metric q
      unfold pullMetric jacobian
      rw [(hRed q hq).eq_of_nhds,(hRed q hq).fderiv_eq]
    have hψ : ψ =ᶠ[𝓝 (0,w)] B.scalar ∘ H ∘ R :=
      (hRed _ hw.2).mono fun q hq => congrArg B.scalar hq
    refine ⟨⟨hw.2,hRSource hw.2⟩,hv.trans hGerm.eq_of_nhds.symm,fun i j => ?_,
      hφ.trans hψ.eq_of_nhds.symm, hDφ.trans hψ.fderiv_eq.symm⟩
    have hκ : (fun q => k q i j) =ᶠ[𝓝 ((0,w) : Four)]
        (fun q => pullMetric (H ∘ R) B.metric q i j) := hGerm.mono fun q hq => congrArg (fun M : Tensor => M i j) hq
    exact (hD i j).trans hκ.fderiv_eq.symm
  have hRf : DifferentiableAt ℝ R q₀ :=
    ((hRdiff 1).1.contDiffAt (R.open_source.mem_nhds hq₀)).differentiableAt one_ne_zero
  have hRv (v : Space3) : fderiv ℝ R q₀ (0,v) = (fderiv ℝ f z.2 v,v) := by
    let J : Space3 →L[ℝ] Four := ContinuousLinearMap.inr ℝ ℝ Space3
    have hInc : HasFDerivAt (fun w : Space3 => ((0,w) : Four)) J z.2 :=
      (hasFDerivAt_const (0 : ℝ) z.2).prodMk (hasFDerivAt_id z.2)
    have hF := (hf.contDiffAt (hS.mem_nhds hzS)).differentiableAt (by simp)
    have h := ((hRf.hasFDerivAt.comp z.2 hInc).fderiv).symm
    have he : (R : Four → Four) ∘ (fun w : Space3 => ((0,w) : Four)) =
        fun w : Space3 => (f w,w) := funext fun w => by change (0 + f w,w) = (f w,w); simp
    have hFD : HasFDerivAt (fun w : Space3 => (f w,w)) _ z.2 :=
      hF.hasFDerivAt.prodMk (hasFDerivAt_id z.2)
    rw [he, hFD.fderiv] at h
    exact DFunLike.congr_fun h v
  have hPos : (spatialBlock (g q₀)).PosDef :=
    spatialBlock_posDef_of_spacelike (hg.symmetric q₀ hq₀) fun v hv => by
      change 0 < metricPair (pullMetric R A.metric q₀) (0,v) (0,v)
      rw [metricPair_of_pullMetric,hRv,hRz]
      simpa only [hfz, Prod.eta] using (hSection z.2 hzS).2 v hv
  have hGt : g q₀ 0 0 < 0 := by
    have h := metricPair_of_pullMetric R A.metric q₀ (1,0) (1,0)
    have hRv' : fderiv ℝ R q₀ (1,0) = (1,0) :=
      flattenRestartGraph_fderiv_vertical
        (show DifferentiableAt ℝ (flattenRestartGraph f) q₀ from hRf)
    rw [hRv',hRz] at h
    have hUnit (G : Tensor) : metricPair G (1,0) (1,0) = G 0 0 := by
      simp [metricPair, Fin.sum_univ_succ, at4]
    rw [hUnit] at h
    exact h.trans_lt (hVert z (hWA hz).1)
  obtain ⟨C,D,U,hC,hD,hU,hqU,hUT,hGeom,hScalar⟩ :=
    exists_harmonic_restart_agreement R.open_source R'.open_source hg hk hS₀ hz₀
      hPos (blockLapseSq_pos_of_timelike_vertical hPos hGt) hData
  obtain ⟨E,hE,hER,hER',heφ,heG,heJet⟩ := restart_chart_transition R R' C D hRdiff hR'diff
    hC.smooth hD.smooth hC.source hD.source hU hUT hGeom hScalar
  let T := S₀ ∩ (fun w : Space3 => ((0,w) : Four)) ⁻¹' ((C.source ∩ D.source) ∩ U)
  have hT : IsOpen T := hS₀.inter (((C.open_source.inter D.open_source).inter hU).preimage
    (continuous_const.prodMk continuous_id))
  have hzT : z.2 ∈ T := ⟨hz₀,⟨hC.center,hD.center⟩,hqU⟩
  refine ⟨E,T,hE,hER.trans hRW,hER'.trans hR'W,hT,hzT,heφ,heG,fun w hw => ?_⟩
  let q : Four := (0,w)
  have ⟨hJval,hJet⟩ := matched_restart_transition_jet hC hD hT hw
    (fun u hu => hu.2.1) (fun u hu => (hData u hu.1).2.1)
  obtain ⟨hqE,hEVal,hEJet⟩ := heJet q hw.2.1 hw.2.2
    (hC.forward w hw.2.1.1) (hD.forward w hw.2.1.2) hJet
  have hRq : R q = (f w,w) := by change (0 + f w,w) = _; simp
  have hqS : q ∈ R.source := hw.1.2
  have hRDer := ((hRdiff 1).1.contDiffAt (R.open_source.mem_nhds hqS)).differentiableAt one_ne_zero
  have hHDer := ((hH.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
    (hW.mem_nhds (hRW (R.map_source hqS)))).differentiableAt one_ne_zero
  have hRH : fderiv ℝ R' q = (fderiv ℝ H (R q)).comp (fderiv ℝ R q) :=
    (hRed q hqS).fderiv_eq.trans (hHDer.hasFDerivAt.comp q hRDer.hasFDerivAt).fderiv
  have hEH : fderiv ℝ E (R q) = fderiv ℝ H (R q) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : fderiv ℝ R q (fderiv ℝ R.symm (R q) v) = v := by
      have h := jacobian_inverse_apply R.symm (hRdiff 1).2 (hRdiff 1).1 (R.map_source hqS) v
      rw [R.left_inv hqS] at h
      exact h
    simpa only [ContinuousLinearMap.comp_apply,hv] using
      DFunLike.congr_fun (hEJet.trans hRH) (fderiv ℝ R.symm (R q) v)
  exact ⟨hRq ▸ hqE, by rw [← hRq,hEVal,(hRed q hqS).eq_of_nhds]; rfl, hRq ▸ hEH⟩

end QG.Scalar.Geometry
