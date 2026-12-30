import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

/-! Compact-uniform signed existence of the grazing Gaussian width. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Matrix Metric Set QG.Scalar.Laboratory
open scoped Matrix ContDiff Topology Matrix.Norms.Elementwise
open private gaussianSymmetricPart gaussianSymmetricPart_transpose gaussianSymmetricPart_eq
  grazingGaussianRate_transpose grazingGaussianImag_initial grazingGaussianImag_smul gaussianEntry
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false
set_option maxHeartbeats 1100000

private abbrev WidthMatrix := Matrix (Fin 3) (Fin 3) ℂ

private theorem grazingWidth_positive_near_start {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∃ V : Set (Matrix ι ι ℂ), IsOpen V ∧ Complex.I • (1 : Matrix ι ι ℂ) ∈ V ∧
      ∀ Z ∈ V, ∀ v, (1/2 : ℝ) * ‖v‖^2 ≤ grazingGaussianImag Z v := by
  let Q (p : EuclideanSpace ℝ ι × Matrix ι ι ℂ) := grazingGaussianImag p.2 p.1
  have hQ : Continuous Q := by
    unfold Q grazingGaussianImag
    apply continuous_finsetSum _
    intro i _
    apply continuous_finsetSum _
    intro j _
    have hi : Continuous (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℂ => p.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_fst
    have hj : Continuous (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℂ => p.1 j) :=
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).comp continuous_fst
    have hZ : Continuous (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℂ => (p.2 i j).im) :=
      Complex.continuous_im.comp ((gaussianEntry i j).continuous.comp continuous_snd)
    exact (hi.mul hZ).mul hj
  let z₀ : Matrix ι ι ℂ := Complex.I • 1
  have hStart : sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ ({z₀} : Set (Matrix ι ι ℂ)) ⊆
      Q ⁻¹' Ioi (1/2 : ℝ) := by
    rintro ⟨v,Z⟩ ⟨hv,hZ⟩
    change Z = z₀ at hZ
    subst Z
    change (1/2 : ℝ) < grazingGaussianImag z₀ v
    rw [show z₀ = Complex.I • 1 from rfl, grazingGaussianImag_initial, mem_sphere_zero_iff_norm.mp hv]
    norm_num
  obtain ⟨S,V,_,hV,hS,hz,hRect⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1) isCompact_singleton
    (isOpen_Ioi.preimage hQ) hStart
  refine ⟨V,hV,hz rfl,fun Z hZ v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,grazingGaussianImag]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hvn.le)]
    exact inv_mul_cancel₀ hvn.ne'
  have hInside : (u,Z) ∈ S ×ˢ V := ⟨hS hu,hZ⟩
  have hLower : (1/2 : ℝ) < grazingGaussianImag Z u := hRect hInside
  have hScale : ‖v‖ • u = v := by rw [smul_smul,mul_inv_cancel₀ hvn.ne',one_smul]
  have h := mul_le_mul_of_nonneg_right hLower.le (sq_nonneg ‖v‖)
  rwa [mul_comm (grazingGaussianImag Z u),← grazingGaussianImag_smul,hScale] at h

private theorem grazingWidth_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set (E × ℝ)} (hU : IsOpen U) {q₀ : E}
    (hq₀ : (q₀,(0 : ℝ)) ∈ U) {A B C : E × ℝ → WidthMatrix}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U)
    (hAs : ∀ x ∈ U, (A x)ᵀ = A x) (hCs : ∀ x ∈ U, (C x)ᵀ = C x) :
    ∃ δ > 0, ∃ R ≥ 1, ∀ q ∈ ball q₀ δ,
      ∃ Z : ℝ → WidthMatrix, Z 0 = Complex.I • 1 ∧
        ∀ t ∈ Ioo (-δ) δ, (q,t) ∈ U ∧ (Z t)ᵀ = Z t ∧
          (∀ i j, ‖B (q,t) i j‖ ≤ R ∧ ‖C (q,t) i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
          (∀ i j, HasDerivAt (fun s => Z s i j)
            (grazingGaussianRate (A (q,t)) (B (q,t)) (C (q,t)) (Z t) i j) t) ∧
          (∀ v, (1/2 : ℝ) * ‖v‖^2 ≤ grazingGaussianImag (Z t) v) := by
  let S := (E × ℝ) × WidthMatrix
  let z₀ : WidthMatrix := Complex.I • 1
  let start (q : E) : S := ((q,0),z₀)
  let field (p : S) : S :=
    ((0,1),grazingGaussianRate (A p.1) (B p.1) (C p.1) (gaussianSymmetricPart p.2))
  have hSmooth : ContDiffOn ℝ ∞ field (U ×ˢ (univ : Set WidthMatrix)) := by
    apply contDiffOn_const.prodMk
    have hEntry {F : E × ℝ → WidthMatrix} (hF : ContDiffOn ℝ ∞ F U) (i j : Fin 3) :
        ContDiffOn ℝ ∞ (fun p : S => F p.1 i j) (U ×ˢ (univ : Set WidthMatrix)) :=
      (gaussianEntry i j).contDiff.comp_contDiffOn (hF.comp contDiffOn_fst fun p hp => hp.1)
    have hZ' (i j : Fin 3) : ContDiffOn ℝ ∞ (fun p : S => gaussianSymmetricPart p.2 i j)
        (U ×ˢ (univ : Set WidthMatrix)) := by
      change ContDiffOn ℝ ∞ (fun p : S => (2 : ℂ)⁻¹ * (p.2 i j + p.2 j i)) _
      exact contDiffOn_const.mul (((gaussianEntry i j).contDiff.comp_contDiffOn contDiffOn_snd).add
        ((gaussianEntry j i).contDiff.comp_contDiffOn contDiffOn_snd))
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [grazingGaussianRate, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact (((hEntry hA i j).add (ContDiffOn.sum fun k _ => (hEntry hB i k).mul (hZ' k j))).add
      (ContDiffOn.sum fun k _ => (hZ' i k).mul (hEntry hB j k))).add
      (ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hZ' i l).mul (hEntry hC l k)).mul
        (hZ' k j)) |>.neg
  obtain ⟨ρ,hρ,Φ,hΦ,hInit,hFlow⟩ := QG.Scalar.Geometry.exists_smooth_local_flow
    (hU.prod isOpen_univ) hSmooth (show start q₀ ∈ U ×ˢ univ from ⟨hq₀,mem_univ _⟩)
  let input (p : E × ℝ) : S × ℝ := (start p.1,p.2)
  let width (p : E × ℝ) := (Φ (input p)).2
  have hInput : Continuous input :=
    ((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd
  have hρ₀ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
  have hDom : input (q₀,0) ∈ ball (start q₀) ρ ×ˢ Ioo (-ρ) ρ :=
    ⟨mem_ball_self hρ,hρ₀⟩
  have hWidth : ContinuousAt width (q₀,0) :=
    ((hΦ.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hDom)).comp
      hInput.continuousAt).snd
  have hWidth₀ : width (q₀,0) = z₀ := congrArg Prod.snd (hInit (start q₀) (mem_ball_self hρ))
  obtain ⟨V,hV,hV₀,hPositive⟩ := grazingWidth_positive_near_start (ι := Fin 3)
  let R := 1 + ‖B (q₀,0)‖ + ‖C (q₀,0)‖ + ‖z₀‖
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (B (q₀,0)), norm_nonneg (C (q₀,0)), norm_nonneg z₀]
  have hNearDom : ∀ᶠ p in 𝓝 (q₀,0), input p ∈ ball (start q₀) ρ ×ˢ Ioo (-ρ) ρ :=
    hInput.continuousAt.tendsto.eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds hDom)
  have hNearB : ∀ᶠ p in 𝓝 (q₀,0), ‖B p‖ < R :=
    (hB.continuousOn.continuousAt (hU.mem_nhds hq₀)).norm.tendsto.eventually
      (gt_mem_nhds (show ‖B (q₀,0)‖ < R by
        dsimp only [R]
        linarith only [norm_nonneg (C (q₀,0)), norm_nonneg z₀]))
  have hNearC : ∀ᶠ p in 𝓝 (q₀,0), ‖C p‖ < R :=
    (hC.continuousOn.continuousAt (hU.mem_nhds hq₀)).norm.tendsto.eventually
      (gt_mem_nhds (show ‖C (q₀,0)‖ < R by
        dsimp only [R]
        linarith only [norm_nonneg (B (q₀,0)), norm_nonneg z₀]))
  have hNearZ : ∀ᶠ p in 𝓝 (q₀,0), width p ∈ V ∧ ‖width p‖ < R :=
    (hWidth.tendsto.eventually (hV.mem_nhds (hWidth₀.symm ▸ hV₀))).and
      (hWidth.norm.tendsto.eventually (gt_mem_nhds (show ‖width (q₀,0)‖ < R by
        rw [hWidth₀]
        dsimp only [R]
        linarith only [norm_nonneg (B (q₀,0)), norm_nonneg (C (q₀,0))])))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hNearDom.and (hNearB.and (hNearC.and hNearZ)))
  refine ⟨δ,hδ,R,hR,fun q hq => ?_⟩
  have hRect (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      input (q,t) ∈ ball (start q₀) ρ ×ˢ Ioo (-ρ) ρ ∧
      ‖B (q,t)‖ < R ∧ ‖C (q,t)‖ < R ∧ width (q,t) ∈ V ∧ ‖width (q,t)‖ < R := by
    apply hBall
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hq,by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr ht⟩
  have hStart : start q ∈ ball (start q₀) ρ :=
    (hRect 0 ⟨neg_lt_zero.mpr hδ,hδ⟩).1.1
  let Z (t : ℝ) := width (q,t)
  have hZ₀ : Z 0 = z₀ := congrArg Prod.snd (hInit (start q) hStart)
  have hProjection (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (Φ (start q,t)).1 = (q,t) := by
    let k (u : ℝ) := (Φ (start q,u)).1 - (q,u)
    have hk (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : HasDerivAt k 0 u := by
      let fstMap : S →L[ℝ] (E × ℝ) := ContinuousLinearMap.fst ℝ (E × ℝ) WidthMatrix
      have hf := fstMap.hasFDerivAt.comp_hasDerivAt u (hFlow (start q) hStart u hu).2
      change HasDerivAt (fun s => (Φ (start q,s)).1) (0,1) u at hf
      simpa only [sub_self] using! hf.sub ((hasDerivAt_const u q).prodMk (hasDerivAt_id u))
    have hId := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ρ) ρ).isPreconnected
      (fun u hu => (hk u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hk u hu).deriv) ht hρ₀
    have hZero : k 0 = 0 := by simp [k,hInit (start q) hStart,start]
    exact sub_eq_zero.mp (hId.trans hZero)
  have hTime (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (q,t) ∈ U := by
    have h := (hFlow (start q) hStart t ht).1.1
    exact hProjection t ht ▸ h
  have hRaw (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : HasDerivAt Z
      (grazingGaussianRate (A (q,t)) (B (q,t)) (C (q,t)) (gaussianSymmetricPart (Z t))) t := by
    let sndMap : S →L[ℝ] WidthMatrix := ContinuousLinearMap.snd ℝ (E × ℝ) WidthMatrix
    have h := sndMap.hasFDerivAt.comp_hasDerivAt t (hFlow (start q) hStart t ht).2
    change HasDerivAt Z
      (grazingGaussianRate (A (Φ (start q,t)).1) (B (Φ (start q,t)).1) (C (Φ (start q,t)).1)
        (gaussianSymmetricPart (Z t))) t at h
    rwa [hProjection t ht] at h
  have hSym (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (Z t)ᵀ = Z t := by
    ext i j
    let k : ℝ → ℂ := (fun u => Z u j i) - (fun u => Z u i j)
    have hk (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : HasDerivAt k 0 u := by
      let rate := grazingGaussianRate (A (q,u)) (B (q,u)) (C (q,u)) (gaussianSymmetricPart (Z u))
      have hRate : rate j i = rate i j := congrFun (congrFun
        (grazingGaussianRate_transpose (hAs (q,u) (hTime u hu)) (hCs (q,u) (hTime u hu))
          (gaussianSymmetricPart_transpose (Z u))) i) j
      have hji : HasDerivAt (fun u => Z u j i) (rate j i) u :=
        (gaussianEntry j i).hasFDerivAt.comp_hasDerivAt u (hRaw u hu)
      have hij : HasDerivAt (fun u => Z u i j) (rate i j) u :=
        (gaussianEntry i j).hasFDerivAt.comp_hasDerivAt u (hRaw u hu)
      simpa only [k,hRate,sub_self] using hji.sub hij
    have hId := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ρ) ρ).isPreconnected
      (fun u hu => (hk u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hk u hu).deriv) ht hρ₀
    have hZero : k 0 = 0 := by simp [k,Pi.sub_apply,hZ₀,z₀,Matrix.one_apply,eq_comm]
    exact sub_eq_zero.mp (hId.trans hZero)
  refine ⟨Z,hZ₀,fun t ht => ?_⟩
  obtain ⟨hDomt,hBnd,hCnd,hVt,hZnd⟩ := hRect t ht
  have hSymt := hSym t hDomt.2
  refine ⟨hTime t hDomt.2,hSymt,fun i j => ?_,fun i j => ?_,hPositive (Z t) hVt⟩
  · exact ⟨(norm_entry_le_entrywise_sup_norm (B (q,t))).trans hBnd.le,
      (norm_entry_le_entrywise_sup_norm (C (q,t))).trans hCnd.le,
      (norm_entry_le_entrywise_sup_norm (Z t)).trans hZnd.le⟩
  · have hRate := (gaussianEntry i j).hasFDerivAt.comp_hasDerivAt t (hRaw t hDomt.2)
    simpa only [gaussianSymmetricPart_eq hSymt] using! hRate

/-- A single signed interval and entry bound work for the entire compact parameter set. -/
theorem pilotGrazingWidth_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {U : Set (E × ℝ)} (hU : IsOpen U) (h0 : ∀ q ∈ K, (q,(0:ℝ)) ∈ U)
    {A B C : E × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U)
    (hAs : ∀ x ∈ U, (A x)ᵀ = A x) (hCs : ∀ x ∈ U, (C x)ᵀ = C x) :
    ∃ T > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ q ∈ K,
      ∃ Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ,
        Z 0 = Complex.I • 1 ∧
        ∀ t ∈ Icc (-T) T, (q,t) ∈ U ∧ (Z t)ᵀ = Z t ∧
          (∀ i j, ‖B (q,t) i j‖ ≤ R ∧ ‖C (q,t) i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
          (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A (q,t)) (B (q,t)) (C (q,t)) (Z t) i j) t) ∧
          (∀ v, (1/2:ℝ)*‖v‖^2 ≤ grazingGaussianImag (Z t) v) := by
  classical
  choose δ hδ R hR hLocal using fun q : K =>
    grazingWidth_local hU (h0 q q.property) hA hB hC hAs hCs
  have hCover : K ⊆ ⋃ q : K, ball (q : E) (δ q) := fun q hq =>
    mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (hδ ⟨q,hq⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun q : K => ball (q : E) (δ q))
    (fun _ => isOpen_ball) hCover
  let radii := insert 1 (s.image δ)
  have hRadii : radii.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let e := radii.min' hRadii
  have he : 0 < e := by
    change 0 < radii.min' hRadii
    rcases Finset.mem_insert.mp (Finset.min'_mem radii hRadii) with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨q,_,hq⟩ := Finset.mem_image.mp he
      exact hq ▸ hδ q
  let T := e / 2
  let R' := 1 + ∑ q ∈ s, R q
  have hT : 0 < T := by dsimp [T]; positivity
  have hR' : 1 ≤ R' := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => zero_le_one.trans (hR q))
  refine ⟨T,hT,R',hR',fun q hq => ?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hq)
  obtain ⟨haS,hqa⟩ := mem_iUnion.mp ha
  have hTa : T < δ a :=
    (by dsimp [T]; linarith only [he] : T < e).trans_le
      (Finset.min'_le radii _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ haS)))
  have hRa : R a ≤ R' := (Finset.single_le_sum (fun q _ => zero_le_one.trans (hR q)) haS).trans
    (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Z,hZ₀,hZ⟩ := hLocal a q hqa
  refine ⟨Z,hZ₀,fun t ht => ?_⟩
  obtain ⟨hUt,hSym,hBounds,hDeriv,hPos⟩ :=
    hZ t ⟨(neg_lt_neg hTa).trans_le ht.1,ht.2.trans_lt hTa⟩
  refine ⟨hUt,hSym,fun i j => ?_,hDeriv,hPos⟩
  obtain ⟨hBt,hCt,hZt⟩ := hBounds i j
  exact ⟨hBt.trans hRa,hCt.trans hRa,hZt.trans hRa⟩

end QG.Scalar.Measurements.Stations
