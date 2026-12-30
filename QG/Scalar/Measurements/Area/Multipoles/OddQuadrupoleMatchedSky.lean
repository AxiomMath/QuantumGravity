import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTipPrimitive

/-! The affine Gauss identity with the closed forward interval in `RaysAt`. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Fields QG.Scalar.Geometry
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

private theorem at4_injective' : Function.Injective at4 := by
  intro v w h
  apply Prod.ext
  · exact congrFun h 0
  · apply PiLp.ext
    exact fun i => congrFun h i.succ

private theorem geodesic_hasDerivAt_spray {g : Metric4} {x : ℝ → Four} {b t : ℝ}
    (hx : geodesic g x (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun u => (x u, deriv x u)) (geodesicSpray g (x t, deriv x t)) t := by
  have hcont (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) b) : ContDiffAt ℝ 2 x u :=
    ((hx.1 2).mono Ioo_subset_Icc_self).contDiffAt (Ioo_mem_nhds hu.1 hu.2)
  have hd : DifferentiableAt ℝ (deriv x) t :=
    ((hcont t ht).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : deriv (deriv x) t = -connectionAlong g (x t) (deriv x t) (deriv x t) := by
    apply at4_injective'
    funext i
    have hi := hx.2 t (Ioo_subset_Icc_self ht) i
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at hi
    change at4 (deriv (deriv x) t) i = at4 (-connectionAlong g (x t) (deriv x t) (deriv x t)) i
    have hneg (v : Four) : at4 (-v) i = -at4 v i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [hneg, connectionAlong_entries]
    linarith only [hi]
  exact ((hcont t ht).differentiableAt (by norm_num)).hasDerivAt.prodMk
    (he ▸ hd.hasDerivAt)

private theorem value_eq_of_continuousOn_deriv_zero {f : ℝ → ℝ} {b t : ℝ}
    (hb : 0 < b) (ht : t ∈ Ioo 0 b) (hc : ContinuousOn f (Icc 0 b))
    (hd : ∀ u ∈ Ioo 0 b, HasDerivAt f 0 u) : f t = f 0 := by
  have he : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => f t := by
    filter_upwards [Ioo_mem_nhdsGT hb] with u hu
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) hu ht
  have ht0 := (hc 0 ⟨le_rfl,hb.le⟩).mono_left
    (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT hb) Ioo_subset_Icc_self))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) ht0

/-- Angular Gauss orthogonality along a forward family with a common
vertex and null initial velocities. The derivative at the vertex is the
within-interval derivative. -/
theorem angularGauss_of_forward_geodesic {O : Set Four} {g : Metric4} (hO : IsOpen O)
    (hSym : ∀ x ∈ O, (g x)ᵀ = g x) (hDet : ∀ x ∈ O, IsUnit (g x).det)
    (hG : ∀ x ∈ O, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) x)
    {J : Set ℝ} (hJ : IsOpen J) (hJ₀ : (0 : ℝ) ∈ J) {b : ℝ} (hb : 0 < b)
    {X : ℝ × ℝ → Four} (hX : ContDiffOn ℝ 3 X (J ×ˢ Icc 0 b))
    {tip : Four} {W : ℝ → Four}
    (hIn : ∀ s ∈ J, ∀ t ∈ Icc (0 : ℝ) b, X (s,t) ∈ O)
    (hGeo : ∀ s ∈ J, geodesic g (fun u => X (s,u)) (Icc 0 b))
    (hTip : ∀ s ∈ J, X (s,0) = tip)
    (hInit : ∀ s ∈ J, HasDerivWithinAt (fun u => X (s,u)) (W s) (Icc 0 b) 0)
    (hInitNull : ∀ s ∈ J, metricPair (g tip) (W s) (W s) = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) b) :
    metricPair (g (X (0,t))) (deriv (fun u => X (0,u)) t)
      (deriv (fun s => X (s,t)) 0) = 0 := by
  let B := J ×ˢ Icc (0 : ℝ) b
  let V (p : ℝ × ℝ) := fderivWithin ℝ X B p (0,1)
  let A (p : ℝ × ℝ) := fderivWithin ℝ X B p (1,0)
  let Z (p : ℝ × ℝ) := (X p,V p)
  have hUD : UniqueDiffOn ℝ B := hJ.uniqueDiffOn.prod (uniqueDiffOn_Icc hb)
  have hDX : ContDiffOn ℝ 2 (fderivWithin ℝ X B) B := hX.fderivWithin hUD (by norm_num)
  have hV : ContDiffOn ℝ 2 V B := hDX.clm_apply contDiffOn_const
  have hA : ContDiffOn ℝ 2 A B := hDX.clm_apply contDiffOn_const
  have hZ : ContDiffOn ℝ 2 Z B := (hX.of_le (by norm_num)).prodMk hV
  have hVs (s : ℝ) (hs : s ∈ J) (u : ℝ) (hu : u ∈ Icc 0 b) :
      HasDerivWithinAt (fun r => X (s,r)) (V (s,u)) (Icc 0 b) u := by
    have hx := ((hX (s,u) ⟨hs,hu⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hline := (hasDerivAt_const u s).prodMk (hasDerivAt_id' u)
    exact hx.comp_hasDerivWithinAt u hline.hasDerivWithinAt (fun _ hr => ⟨hs,hr⟩)
  have hVi (s : ℝ) (hs : s ∈ J) (u : ℝ) (hu : u ∈ Ioo 0 b) :
      V (s,u) = deriv (fun r => X (s,r)) u :=
    ((hVs s hs u (Ioo_subset_Icc_self hu)).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Icc_self)).deriv.symm
  have hA0 : A (0,0) = 0 := by
    have hx := ((hX (0,0) ⟨hJ₀,le_rfl,hb.le⟩).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
    have hline : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1,0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have ha := hx.comp_hasDerivWithinAt (f := fun s : ℝ => (s,0)) (0 : ℝ) hline.hasDerivWithinAt
      (s := J) (fun _ hr => ⟨hr,le_rfl,hb.le⟩)
    have hconst := (hasDerivAt_const (0 : ℝ) tip).congr_of_eventuallyEq
      (Filter.mem_of_superset (hJ.mem_nhds hJ₀) hTip)
    exact (ha.hasDerivAt (hJ.mem_nhds hJ₀)).unique hconst
  have hZGeo (s : ℝ) (hs : s ∈ J) (u : ℝ) (hu : u ∈ Ioo 0 b) :
      HasDerivAt (fun r => Z (s,r)) (geodesicSpray g (Z (s,u))) u := by
    have he : (fun r => Z (s,r)) =ᶠ[𝓝 u] fun r => (X (s,r),deriv (fun v => X (s,v)) r) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
      exact Prod.ext rfl (hVi s hs r hr)
    rw [he.eq_of_nhds]
    exact (geodesic_hasDerivAt_spray (hGeo s hs) hu).congr_of_eventuallyEq he
  have hNull (s : ℝ) (hs : s ∈ J) (u : ℝ) (hu : u ∈ Ioo 0 b) :
      metricPair (g (X (s,u))) (V (s,u)) (V (s,u)) = 0 := by
    let F (v : ℝ) := metricPair (g (X (s,v))) (V (s,v)) (V (s,v))
    have hx : ContinuousOn (fun v => X (s,v)) (Icc 0 b) :=
      hX.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨hs,hv⟩)
    have hv : ContinuousOn (fun v => V (s,v)) (Icc 0 b) :=
      hV.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨hs,hv⟩)
    have hF : ContinuousOn F (Icc 0 b) := by
      unfold F metricPair
      have hg (i j : Index) : ContinuousOn (fun p => g p i j) O :=
        fun p hp => (hG p hp i j).continuousAt.continuousWithinAt
      apply continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hc (k : Index) : ContinuousOn (fun v => at4 (V (s,v)) k) (Icc 0 b) := by
        simpa only [Function.comp_def, Gauge.coordinate_apply] using
          (Gauge.coordinate k).continuous.comp_continuousOn hv
      exact (((hg i j).comp hx (hIn s hs)).mul (hc i)).mul (hc j)
    have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) b) : HasDerivAt F 0 v := by
      have hp := hIn s hs v (Ioo_subset_Icc_self hv)
      exact geodesicSpray_metric_derivative_zero hO hSym hp (hDet _ hp) (hG _ hp)
        (hZGeo s hs v hv)
    have h0 := uniqueDiffOn_Icc hb 0 ⟨le_rfl,hb.le⟩
    have hV₀ : V (s,0) = W s := ((hVs s hs 0 ⟨le_rfl,hb.le⟩).derivWithin h0).symm.trans
      ((hInit s hs).derivWithin h0)
    exact (value_eq_of_continuousOn_deriv_zero hb hu hF hd).trans
      (show F 0 = 0 by simp only [F,hTip s hs,hV₀,hInitNull s hs])
  have hTipLimit : Tendsto (fun u => metricPair (g (X (0,u))) (V (0,u))
      (fderiv ℝ X (0,u) (1,0))) (𝓝[>] 0) (𝓝 0) := by
    have he : (fun u => fderiv ℝ X (0,u) (1,0)) =ᶠ[𝓝[>] (0 : ℝ)] fun u => A (0,u) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with u hu
      unfold A
      have hB : B ∈ 𝓝 (0,u) := by
        rw [nhds_prod_eq]
        exact prod_mem_prod (hJ.mem_nhds hJ₀)
          (mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Icc_self)
      rw [fderivWithin_of_mem_nhds hB]
    have hl : Tendsto (fun u : ℝ => ((0 : ℝ),u)) (𝓝[>] 0) (𝓝[B] (0,0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_const.prodMk continuous_id).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · exact Filter.mem_of_superset (Ioo_mem_nhdsGT hb)
          fun u hu => ⟨hJ₀,Ioo_subset_Icc_self hu⟩
    have ha : Tendsto (fun u => A (0,u)) (𝓝[>] 0) (𝓝 0) := by
      rw [← hA0]
      exact (hA.continuousOn (0,0) ⟨hJ₀,le_rfl,hb.le⟩).tendsto.comp hl
    have hx := (hX.continuousOn (0,0) ⟨hJ₀,le_rfl,hb.le⟩).tendsto.comp hl
    have hv := (hV.continuousOn (0,0) ⟨hJ₀,le_rfl,hb.le⟩).tendsto.comp hl
    have hp := hIn 0 hJ₀ 0 ⟨le_rfl,hb.le⟩
    unfold metricPair
    have hf : Tendsto (fun u => ∑ i : Index, ∑ j : Index,
        g (X (0,u)) i j * at4 (V (0,u)) i * at4 (A (0,u)) j)
        (𝓝[>] 0) (𝓝 (∑ i : Index, ∑ j : Index,
          g (X (0,0)) i j * at4 (V (0,0)) i * at4 (0 : Four) j)) := by
      apply tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      simpa only [Function.comp_apply, Gauge.coordinate_apply] using
        (((hG _ hp i j).continuousAt.tendsto.comp hx).mul
        ((Gauge.coordinate i).continuous.continuousAt.tendsto.comp hv)).mul
        ((Gauge.coordinate j).continuous.continuousAt.tendsto.comp ha)
    simp only [show at4 (0 : Four) = 0 from funext (Fin.cases rfl fun _ => rfl),
      Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hf
    exact hf.congr' (he.symm.mono fun u hu => by
      change A (0,u) = fderiv ℝ X (0,u) (1,0) at hu
      simp only [hu])
  have hg := forwardNull_gauss_variation hO hSym hDet hG hJ hJ₀ hb
    (hZ.mono (prod_mono_right Ioo_subset_Icc_self))
    (fun s hs u hu => hIn s hs u (Ioo_subset_Icc_self hu)) hZGeo hNull hTipLimit ht
  simpa only [Z,V,hVi 0 hJ₀ t ht] using hg

/-- Angular Gauss orthogonality for a smooth unit-sphere curve through the
chosen angle of a signed matched cone. Metric regularity is supplied for
small signed amplitudes. The affine stop can be any positive radius. -/
theorem matchedSky_angularGauss_of_metric_regular {c : Constants} {I : Band}
    {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (hMetric : ∀ᶠ a in 𝓝 (0 : ℝ),
      ∀ p : Four, (Canonical.FlatCone.metric c z a p)ᵀ = Canonical.FlatCone.metric c z a p ∧
        IsUnit (Canonical.FlatCone.metric c z a p).det ∧
        ∀ i j, DifferentiableAt ℝ (fun q => Canonical.FlatCone.metric c z a q i j) p)
    {J : Set ℝ} (hJ : IsOpen J) (hJ₀ : (0 : ℝ) ∈ J)
    {γ : ℝ → Space3} (hγ : ContDiffOn ℝ 3 γ J) (hUnit : ∀ s ∈ J, ‖γ s‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝 (0 : ℝ), metricPair (Canonical.FlatCone.metric c z a (U a (γ 0) r))
      (deriv (U a (γ 0)) r) (deriv (fun s => U a (γ s) r) 0) = 0 := by
  let b := r + 1
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨E, _, _, hSky⟩ := hU.2.1
  obtain ⟨ε, hε, hSmooth, hMatch⟩ := hSky b hb
  filter_upwards [hMetric, hU.2.2 b hb,
    isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)]
    with a ha hGeo hSmall
  let X (p : ℝ × ℝ) := U a (γ p.1) p.2
  let D := J ×ˢ Icc (0 : ℝ) b
  have hγ' : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => γ p.1) D :=
    hγ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hMap : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (a,γ p.1,p.2)) D :=
    contDiffOn_const.prodMk (hγ'.prodMk contDiff_snd.contDiffOn)
  have hX : ContDiffOn ℝ 3 X D := (hSmooth 3).2.1.comp hMap (fun p hp =>
    ⟨hSmall, by simp only [mem_ofPred_eq,hUnit p.1 hp.1,zero_lt_one], hp.2⟩)
  have hData (s : ℝ) (hs : s ∈ J) := (hMatch a hSmall).2.2 (γ s) (hUnit s hs)
  have hNull (s : ℝ) (hs : s ∈ J) :
      metricPair (Canonical.FlatCone.metric c z a (2 * I.center,0))
        (E a (-1,γ s)) (E a (-1,γ s)) = 0 := by
    rw [(hMatch a hSmall).2.1, minkowski, real_inner_self_eq_norm_sq, hUnit s hs]
    norm_num
  exact angularGauss_of_forward_geodesic (O := univ) isOpen_univ (fun p _ => (ha p).1)
    (fun p _ => (ha p).2.1) (fun p _ => (ha p).2.2) hJ hJ₀ hb hX
    (fun _ _ _ _ => mem_univ _) (fun s hs => hGeo (γ s) (hUnit s hs))
    (fun s hs => (hData s hs).1) (fun s hs => (hData s hs).2.1)
    hNull ⟨hr,by dsimp [b]; linarith⟩

private theorem exists_unitCurve {n v : Space3} (hn : ‖n‖ = 1) (hv : ⟪n,v⟫_ℝ = 0) :
    ∃ γ : ℝ → Space3, ContDiff ℝ 3 γ ∧ γ 0 = n ∧ HasDerivAt γ v 0 ∧
      ∀ s, ‖γ s‖ = 1 := by
  by_cases h0 : v = 0
  · subst v
    exact ⟨fun _ => n,contDiff_const,rfl,hasDerivAt_const _ _,fun _ => hn⟩
  let w := ‖v‖
  have hw : w ≠ 0 := norm_ne_zero_iff.mpr h0
  let γ (s : ℝ) := Real.cos (w*s) • n + (Real.sin (w*s) / w) • v
  refine ⟨γ, by unfold γ; fun_prop, by simp [γ], ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ => w*s) w 0 := by simpa using (hasDerivAt_id 0).const_mul w
    simpa [γ,hw,Pi.add_def] using ((hd.cos.smul_const n).add ((hd.sin.div_const w).smul_const v))
  · intro s
    have he : ‖γ s‖ ^ 2 = 1 := by
      simp only [γ, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hn, mul_one, mul_pow, sq_abs]
      change Real.cos (w*s)^2 + (Real.sin (w*s) / w)^2 * w^2 = 1
      calc
        _ = Real.cos (w*s)^2 + Real.sin (w*s)^2 := by field_simp [hw]
        _ = 1 := Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg (γ s)]

/-- The mixed term vanishes for the angular Fréchet derivative used by
the canonical screen, applied to any vector tangent to its unit sphere. -/
theorem matchedSky_tangentGauss_of_metric_regular {c : Constants} {I : Band}
    {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (hMetric : ∀ᶠ a in 𝓝 (0 : ℝ),
      ∀ p : Four, (Canonical.FlatCone.metric c z a p)ᵀ = Canonical.FlatCone.metric c z a p ∧
        IsUnit (Canonical.FlatCone.metric c z a p).det ∧
        ∀ i j, DifferentiableAt ℝ (fun q => Canonical.FlatCone.metric c z a q i j) p)
    {n v : Space3} (hn : ‖n‖ = 1) (hv : ⟪n,v⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝 (0 : ℝ), metricPair (Canonical.FlatCone.metric c z a (U a n r))
      (deriv (U a n) r) (fderiv ℝ (fun m => U a m r) n v) = 0 := by
  obtain ⟨γ,hγ,hγ₀,hγ',hUnit⟩ := exists_unitCurve hn hv
  have hGauss := matchedSky_angularGauss_of_metric_regular hU hMetric isOpen_univ (mem_univ 0)
    hγ.contDiffOn (fun s _ => hUnit s) hr
  obtain ⟨_, _, _, hSky⟩ := hU.2.1
  obtain ⟨ε,hε,hSmooth,_⟩ := hSky (r+1) (by linarith)
  filter_upwards [hGauss,
    isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)]
    with a ha hSmall
  let O : Set Space3 := {m | 0 < ‖m‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hOn : n ∈ O := show 0 < ‖n‖ from hn.symm ▸ zero_lt_one
  have hMap : ContDiff ℝ 1 (fun m : Space3 => (a,m,r)) := by fun_prop
  have hR : ContDiffOn ℝ 1 (fun m => U a m r) O := (hSmooth 1).2.1.comp hMap.contDiffOn
    (fun m hm => ⟨hSmall,hm,hr.le,by linarith⟩)
  have hD := ((hR.contDiffAt (hO.mem_nhds hOn)).differentiableAt one_ne_zero).hasFDerivAt
  have hA : deriv (fun s => U a (γ s) r) 0 = fderiv ℝ (fun m => U a m r) n v :=
    (hD.comp_hasDerivAt_of_eq 0 hγ' hγ₀.symm).deriv
  rw [hγ₀,hA] at ha
  exact ha


end QG.Scalar.Laboratory
