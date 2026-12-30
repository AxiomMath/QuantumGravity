import QG.Scalar.Measurements.Area.Focusing.AreaFocusingBoundedSlabFlow
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedRayFlow
import Mathlib.Topology.MetricSpace.Thickening

/-! A joint signed affine family of the physical geodesic spray on a finite slab. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry QG.Scalar.Fields
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 450000 in
private theorem compactTube_vectorField {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {m : ℕ} (hm : 1 ≤ m) {V K : Set X} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) {f : X → X} (hf : ContDiffOn ℝ m f V) :
    ∃ (O : Set X) (F : X → X) (L M : ℝ≥0),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧ EqOn F f O ∧ ContDiff ℝ m F ∧
        (∀ x, ‖F x‖ ≤ L) ∧ LipschitzWith M F := by
  obtain ⟨r,hr,hTube⟩ := hK.exists_cthickening_subset_open hV hKV
  let S := thickening (r/2) K
  let C := cthickening (r/4) K
  let D := cthickening r K
  have hCS : C ⊆ S := cthickening_subset_thickening' (by positivity) (by linarith) _
  have hSD : S ⊆ D := thickening_subset_cthickening_of_le (by linarith) _
  obtain ⟨χ,hχ,_,hSupport,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (m : ℕ∞)) (s := S) (t := C) isOpen_thickening isClosed_cthickening hCS
  let F (x : X) := χ x • f x
  have hZ (x : X) (hx : x ∉ D) : F x = 0 := by
    have hχZ : χ x = 0 := by
      apply Function.notMem_support.mp
      rw [hSupport]
      exact fun h => hx (hSD h)
    simp only [F,hχZ,zero_smul]
  have hZNear (x : X) (hx : x ∉ D) : F =ᶠ[𝓝 x] fun _ => 0 := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∉ D := isClosed_cthickening.isOpen_compl.mem_nhds hx
    exact hNear.mono hZ
  have hF : ContDiff ℝ m F := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ V
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hV.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hZNear x (fun h => hx (hTube h)))
  have hD : IsCompact D := hK.cthickening
  obtain ⟨L,hL⟩ := hD.bddAbove_image hF.continuous.norm.continuousOn
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  obtain ⟨M,hM⟩ := hD.bddAbove_image (hF.continuous_fderiv hm0).norm.continuousOn
  let L' : ℝ≥0 := ⟨max 0 L,le_max_left _ _⟩
  let M' : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  let O := thickening (r/4) K
  have hOC : O ⊆ C := thickening_subset_cthickening _ _
  refine ⟨O,F,L',M',isOpen_thickening,self_subset_thickening (by positivity) _,
    hOC.trans (hCS.trans (hSD.trans hTube)),?_,hF,?_,?_⟩
  · intro x hx
    change χ x • f x = f x
    rw [(hOne x).mp (hOC hx),one_smul]
  · intro x
    by_cases hx : x ∈ D
    · exact (hL ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [hZ x hx,norm_zero]
      exact L'.2
  · apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable hm0)
    intro x
    change ‖fderiv ℝ F x‖ ≤ max 0 M
    by_cases hx : x ∈ D
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [(hZNear x hx).fderiv_eq,(hasFDerivAt_const (0 : X) x).fderiv,norm_zero]
      exact M'.2

private theorem affineBox_of_open {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    {B : ℝ} (hB : 0 ≤ B)
    (hCore : (({0} : Set ℝ) ×ˢ Metric.sphere (0 : Space3) 1) ×ˢ Icc 0 B ⊆ O) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧
      Metric.sphere (0 : Space3) 1 ⊆ N ∧ N ⊆ {n | 0 < ‖n‖} ∧
      ((Ioo (-ε) ε ×ˢ N) ×ˢ Ioo (-δ) (B+δ)) ⊆ O := by
  obtain ⟨A,J,hA,hJ,hAIn,hJIn,hSub⟩ := generalized_tube_lemma
    (isCompact_singleton.prod (isCompact_sphere (0 : Space3) 1)) isCompact_Icc hO hCore
  obtain ⟨U,N,hU,hN,h0U,hNIn,hUN⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_sphere (0 : Space3) 1) hA hAIn
  have h0U' : (0 : ℝ) ∈ U := h0U (by simp)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U')
  obtain ⟨δ₀,hδ₀,hNear₀⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hJIn ⟨le_rfl,hB⟩))
  obtain ⟨δB,hδB,hNearB⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hJIn ⟨hB,le_rfl⟩))
  let δ := min δ₀ δB
  let N' := N ∩ {n : Space3 | 0 < ‖n‖}
  have hN' : IsOpen N' := hN.inter (isOpen_lt continuous_const continuous_norm)
  refine ⟨ε,hε,δ,lt_min hδ₀ hδB,N',hN',?_,inter_subset_right,?_⟩
  · intro n hn
    exact ⟨hNIn hn,by
      change 0 < ‖n‖
      rw [mem_sphere_zero_iff_norm.mp hn]
      exact zero_lt_one⟩
  · intro p hp
    apply hSub
    refine ⟨hUN ⟨hεU ?_,hp.1.2.1⟩,?_⟩
    · simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hp.1.1
    · have ht := hp.2
      rcases lt_or_ge p.2 0 with hneg | hpos
      · apply hNear₀
        rw [Real.ball_eq_Ioo,zero_sub,zero_add]
        exact ⟨(neg_le_neg (min_le_left δ₀ δB)).trans_lt ht.1,hneg.trans hδ₀⟩
      · rcases le_or_gt p.2 B with hle | hgt
        · exact hJIn ⟨hpos,hle⟩
        · apply hNearB
          rw [Real.ball_eq_Ioo]
          have hle : δ ≤ δB := min_le_right _ _
          exact ⟨by linarith,by linarith [ht.2]⟩

private abbrev AffineState := (ℝ × Four) × Four

private def affineVacuum (tip : Four) (n : Space3) (t : ℝ) : AffineState :=
  ((0,tip + t • ((-1,n) : Four)),(-1,n))

private theorem affineVacuum_continuous (tip : Four) :
    Continuous (fun p : Space3 × ℝ => affineVacuum tip p.1 p.2) :=
  (continuous_const.prodMk (continuous_const.add
    (continuous_snd.smul (continuous_const.prodMk continuous_fst)))).prodMk
    (continuous_const.prodMk continuous_fst)

private theorem affineVacuum_hasDerivAt (tip : Four) (n : Space3) (t : ℝ) (g : ℝ → Metric4)
    (hVac : g 0 = fun _ => assemble 1 1 0) :
    HasDerivAt (affineVacuum tip n) (signedGeodesicSpray g (affineVacuum tip n t)) t := by
  have hΓ (x v w : Four) : connectionAlong (g 0) x v w = 0 := by
    rw [hVac]
    have hGamma (j : Index) : Gauge.gamma (fun _ => assemble 1 1 0) j x = 0 := by
      ext i k
      simp [Gauge.gamma,connection,d4]
    simp [connectionAlong,gammaAlong,hGamma,Matrix.mulVec,dotProduct]
  have hTime : HasDerivAt (fun s : ℝ => tip + s • ((-1,n) : Four)) ((-1,n) : Four) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const ((-1,n) : Four)).const_add tip)
  have h : HasDerivAt (affineVacuum tip n) (((0 : ℝ),((-1,n) : Four)),(0 : Four)) t :=
    ((hasDerivAt_const t (0 : ℝ)).prodMk hTime).prodMk (hasDerivAt_const t ((-1,n) : Four))
  have hSpray : signedGeodesicSpray g (affineVacuum tip n t) = ((0,(-1,n)),0) := by
    simp only [affineVacuum,signedGeodesicSpray,geodesicSpray,hΓ,neg_zero]
  rw [hSpray]
  exact h

set_option maxHeartbeats 1000000 in
/-- The actual signed metric and launch frame generate a jointly smooth affine
geodesic family on a single buffered slab and open collar of the unit directions. -/
theorem signedGeodesic_affine_slab {m : ℕ} (hm : 1 ≤ m)
    {V : Set (ℝ × Four)} (hV : IsOpen V) {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (m+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0) (hVac : g 0 = fun _ => assemble 1 1 0)
    (tip : Four) {B : ℝ} (hB : 0 < B)
    (hSlab : ∀ n ∈ Metric.sphere (0 : Space3) 1, ∀ t ∈ Icc 0 B,
      (0,tip + t • ((-1,n) : Four)) ∈ V)
    {E : ℝ → Four →L[ℝ] Four} (hE₀ : E 0 = ContinuousLinearMap.id ℝ Four)
    {γ : ℝ} (hγ : 0 < γ) (hE : ContDiffOn ℝ m E (Ioo (-γ) γ)) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧
      Metric.sphere (0 : Space3) 1 ⊆ N ∧ N ⊆ {n | 0 < ‖n‖} ∧
      ∃ (U W : ℝ → Rays),
        let D := (Ioo (-ε) ε ×ˢ N) ×ˢ Ioo (-δ) (B+δ)
        ContDiffOn ℝ m (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) D ∧
        ContDiffOn ℝ m (fun p : (ℝ × Space3) × ℝ => W p.1.1 p.1.2 p.2) D ∧
        (∀ a ∈ Ioo (-ε) ε, ∀ n ∈ N, U a n 0 = tip ∧ W a n 0 = E a (-1,n)) ∧
        (∀ a ∈ Ioo (-ε) ε, ∀ n ∈ N, ∀ t ∈ Ioo (-δ) (B+δ),
          (a,U a n t) ∈ V ∧ HasDerivAt (U a n) (W a n t) t ∧
            HasDerivAt (W a n) (-connectionAlong (g a) (U a n t) (W a n t) (W a n t)) t) ∧
        ∀ n ∈ N, ∀ t ∈ Ioo (-δ) (B+δ), U 0 n t = tip + t • ((-1,n) : Four) ∧
          W 0 n t = (-1,n) := by
  let S := Metric.sphere (0 : Space3) 1
  let K := (fun p : Space3 × ℝ => affineVacuum tip p.1 p.2) '' (S ×ˢ Icc 0 B)
  have hK : IsCompact K :=
    ((isCompact_sphere (0 : Space3) 1).prod isCompact_Icc).image (affineVacuum_continuous tip)
  have hKV : K ⊆ V ×ˢ (univ : Set Four) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hSlab _ hp.1 _ hp.2,mem_univ _⟩
  obtain ⟨O,F,L,M,hO,hKO,hOV,hAgree,hF,hBound,hLip⟩ :=
    compactTube_vectorField hm (hV.prod isOpen_univ) hK hKV
      (signedGeodesicSpray_contDiffOn hV hg hInv)
  let initial (p : ℝ × Space3) : AffineState := ((p.1,tip),E p.1 (-1,p.2))
  have hInitial₀ (n : Space3) : initial (0,n) = affineVacuum tip n 0 := by
    simp [initial,affineVacuum,hE₀]
  let K₀ := (fun n => affineVacuum tip n 0) '' S
  have hK₀ : IsCompact K₀ := (isCompact_sphere (0 : Space3) 1).image
    ((affineVacuum_continuous tip).comp (continuous_id.prodMk continuous_const))
  obtain ⟨R,hR,hRIn⟩ := hK₀.isBounded.subset_ball_lt 0 (0 : AffineState)
  let T := B+1
  have hT : 0 < T := by dsimp [T]; linarith
  let J := Ioo (-T) T
  have hJSub : Icc 0 B ⊆ J := fun t ht => ⟨(neg_lt_zero.mpr hT).trans_le ht.1,
    ht.2.trans_lt (by dsimp [T]; linarith)⟩
  obtain ⟨A,hA,hFlow⟩ := bounded_contDiff_slab_flow hm hF hBound hLip hR hT
  have hAtVac (n : Space3) (hn : n ∈ S) :
      EqOn (fun t => A (initial (0,n),t)) (affineVacuum tip n) (Icc 0 B) := by
    have hIn : initial (0,n) ∈ ball 0 R := by
      rw [hInitial₀]
      exact hRIn ⟨n,hn,rfl⟩
    have hD₁ (t : ℝ) (ht : t ∈ Icc 0 B) := (hFlow _ hIn).2 t (hJSub ht)
    have hD₂ (t : ℝ) (ht : t ∈ Icc 0 B) :
        HasDerivAt (affineVacuum tip n) (F (affineVacuum tip n t)) t := by
      rw [hAgree (hKO ⟨(n,t),⟨hn,ht⟩,rfl⟩)]
      exact affineVacuum_hasDerivAt tip n t g hVac
    exact ODE_solution_unique (v := fun _ => F) (fun _ => hLip)
      (HasDerivAt.continuousOn hD₁) (fun t ht => (hD₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (HasDerivAt.continuousOn hD₂) (fun t ht => (hD₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      ((hFlow _ hIn).1.trans (hInitial₀ n))
  let P := ((Ioo (-γ) γ ×ˢ (univ : Set Space3)) ×ˢ J)
  let q (p : (ℝ × Space3) × ℝ) := (initial p.1,p.2)
  have hP : IsOpen P := (isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo
  have hq : ContDiffOn ℝ m q P := by
    have hFrame : ContDiffOn ℝ m (fun p : (ℝ × Space3) × ℝ => E p.1.1) P :=
      hE.comp contDiff_fst.fst.contDiffOn (fun _ hp => hp.1.1)
    exact ((contDiff_fst.fst.prodMk contDiff_const).contDiffOn.prodMk
      (hFrame.clm_apply ((contDiff_const.prodMk contDiff_fst.snd).contDiffOn))).prodMk
      contDiff_snd.contDiffOn
  let P' := P ∩ q ⁻¹' (ball (0 : AffineState) R ×ˢ J)
  have hP' : IsOpen P' := hq.continuousOn.isOpen_inter_preimage hP (isOpen_ball.prod isOpen_Ioo)
  let Z := A ∘ q
  have hZ : ContDiffOn ℝ m Z P' := hA.comp (hq.mono inter_subset_left) fun _ hp => hp.2
  let vac (p : (ℝ × Space3) × ℝ) := affineVacuum tip p.1.2 p.2
  have hVacC : Continuous vac :=
    (affineVacuum_continuous tip).comp (continuous_fst.snd.prodMk continuous_snd)
  let Good := (P' ∩ Z ⁻¹' O) ∩ vac ⁻¹' O
  have hGood : IsOpen Good :=
    (hZ.continuousOn.isOpen_inter_preimage hP' hO).inter (hO.preimage hVacC)
  have hCore : (({0} : Set ℝ) ×ˢ S) ×ˢ Icc 0 B ⊆ Good := by
    rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    have ha₀ : a = 0 := ha
    subst a
    have hIn : initial (0,n) ∈ ball 0 R := by
      rw [hInitial₀]
      exact hRIn ⟨n,hn,rfl⟩
    have hVacIn : vac ((0,n),t) ∈ O := hKO ⟨(n,t),⟨hn,ht⟩,rfl⟩
    refine ⟨⟨⟨⟨⟨⟨neg_lt_zero.mpr hγ,hγ⟩,mem_univ _⟩,hJSub ht⟩,hIn,hJSub ht⟩,?_⟩,hVacIn⟩
    change A (initial (0,n),t) ∈ O
    have hEq : A (initial (0,n),t) = affineVacuum tip n t := hAtVac n hn ht
    rw [hEq]
    exact hVacIn
  obtain ⟨ε,hε,δ,hδ,N,hN,hSphere,hNNonzero,hBox⟩ :=
    affineBox_of_open hGood hB.le hCore
  let U (a : ℝ) (n : Space3) (t : ℝ) := (Z ((a,n),t)).1.2
  let W (a : ℝ) (n : Space3) (t : ℝ) := (Z ((a,n),t)).2
  let I := Ioo (-δ) (B+δ)
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,add_pos hB hδ⟩
  have hGoodAt (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) (t : ℝ) (ht : t ∈ I) :
      ((a,n),t) ∈ Good := hBox ⟨⟨ha,hn⟩,ht⟩
  have hInit (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) :
      Z ((a,n),0) = initial (a,n) := (hFlow _ (hGoodAt a ha n hn 0 h0I).1.1.2.1).1
  have hODE (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) :
      ∀ t ∈ I, HasDerivAt (fun s => Z ((a,n),s))
        (signedGeodesicSpray g (Z ((a,n),t))) t := by
    intro t ht
    have hp := hGoodAt a ha n hn t ht
    have hD := (hFlow _ hp.1.1.2.1).2 t hp.1.1.2.2
    have hEq : F (Z ((a,n),t)) = signedGeodesicSpray g (Z ((a,n),t)) := hAgree hp.1.2
    exact hEq ▸ hD
  have hZSmooth := hZ.mono (fun _ hp => (hBox hp).1.1)
  refine ⟨ε,hε,δ,hδ,N,hN,hSphere,hNNonzero,U,W,hZSmooth.fst.snd,hZSmooth.snd,?_,?_,?_⟩
  · intro a ha n hn
    exact ⟨congrArg (fun z : AffineState => z.1.2) (hInit a ha n hn),
      congrArg (fun z : AffineState => z.2) (hInit a ha n hn)⟩
  · intro a ha n hn t ht
    have hA₀ (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun r => (Z ((a,n),r)).1.1) 0 s :=
      (hODE a ha n hn s hs).fst.fst
    have hAmp := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun s hs => (hA₀ s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hA₀ s hs).deriv) ht h0I
    have he : (Z ((a,n),t)).1.1 = a :=
      hAmp.trans (congrArg (fun z : AffineState => z.1.1) (hInit a ha n hn))
    have hVAt : (a,U a n t) ∈ V := by
      have hp : ((Z ((a,n),t)).1.1,U a n t) ∈ V :=
        (hOV (hGoodAt a ha n hn t ht).1.2).1
      simpa only [he] using hp
    have hD := hODE a ha n hn t ht
    refine ⟨hVAt,hD.fst.snd,?_⟩
    have hW := hD.snd
    change HasDerivAt (W a n)
      (-connectionAlong (g (Z ((a,n),t)).1.1) (U a n t) (W a n t) (W a n t)) t at hW
    simpa only [he] using hW
  · intro n hn t ht
    have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
    have hα (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun r => Z ((0,n),r))
        (F (Z ((0,n),s))) s :=
      (hFlow _ (hGoodAt 0 hZero n hn s hs).1.1.2.1).2 s (hGoodAt 0 hZero n hn s hs).1.1.2.2
    have hβ (s : ℝ) (hs : s ∈ I) : HasDerivAt (affineVacuum tip n)
        (F (affineVacuum tip n s)) s := by
      rw [hAgree (hGoodAt 0 hZero n hn s hs).2]
      exact affineVacuum_hasDerivAt tip n s g hVac
    have hEq := ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ) (K := M)
      (fun _ _ => hLip.lipschitzOnWith) h0I (fun s hs => ⟨hα s hs,mem_univ _⟩)
      (fun s hs => ⟨hβ s hs,mem_univ _⟩) ((hInit 0 hZero n hn).trans (hInitial₀ n)) ht
    exact ⟨congrArg (fun z : AffineState => z.1.2) hEq,
      congrArg (fun z : AffineState => z.2) hEq⟩

end QG.Scalar.Laboratory
