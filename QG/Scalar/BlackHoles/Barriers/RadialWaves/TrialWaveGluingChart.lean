import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWave

/-! One outgoing chart for every wave of a compact trial subcollar. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.TrialFamily (source)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- The outgoing coordinate and its smooth, time-preserving inverse. -/
structure TrialOutgoingChart (a mass : ℝ) (c : Radial) (K : Set Plane) where
  label : Radial
  radius : Radial
  labelSmooth : ContDiff ℝ ∞ label
  radiusSmooth : ContDiff ℝ ∞ radius
  radiusLabel : ∀ p : Plane, radius (p.1,label p) = p.2
  labelRadius : ∀ q : Plane, label (q.1,radius q) = q.2
  normalize : ∀ x, label (a,x) = -2*mass*x
  decreasing : ∀ p, dr label p < 0
  transport : ∀ p ∈ K, dv label p + c p * dr label p = 0

/-- The cutoff and flow depend only on the trial speed and the chosen
subcollar. In particular, they can be fixed before choosing a mode. -/
theorem trialOutgoingChart_exists {a mass : ℝ} (hm : 0 < mass) {K : Set Plane}
    (hK : IsCompact K) {c : Radial}
    (hamb : ∀ p ∈ K, ∃ O : Set Plane, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ c O) :
    Nonempty (TrialOutgoingChart a mass c K) := by
  choose O hO hpO hc using fun p : K => hamb p p.property
  let V := ⋃ p : K, O p
  have hV : IsOpen V := isOpen_iUnion hO
  have hKV : K ⊆ V := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hpO ⟨p,hp⟩⟩
  have hcV : ContDiffOn ℝ ∞ c V := by
    intro p hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact ((hc q).contDiffAt ((hO q).mem_nhds hq)).contDiffWithinAt
  obtain ⟨f,hf,hf₀,hfc⟩ := outgoingSpeed_compactExtension hK hV hKV hcV
  obtain ⟨C,hC⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hf₀.comp_left norm_zero)
  obtain ⟨u,L,hu,hL,hinit,_,hleft,hflow⟩ := completeScalarFlow_label hf a
    (fun _ _ => ⟨C,fun s _ x => by simpa only [Real.norm_eq_abs] using hC ⟨(s,x),rfl⟩⟩)
  let w : ℝ := -2*mass
  have hw : w < 0 := by dsimp [w]; linarith
  let U (p : Plane) := w * L p
  let R (q : Plane) := u (q.2/w,q.1)
  have hUs : ContDiff ℝ ∞ U := contDiff_const.mul hL
  have hRs : ContDiff ℝ ∞ R := hu.comp ((contDiff_snd.div_const w).prodMk contDiff_fst)
  have hmul (p v : Plane) : fderiv ℝ U p v = w * fderiv ℝ L p v := by
    have h := ((hL.differentiable (by simp) p).hasFDerivAt.const_mul w).fderiv
    simpa only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_apply] using
      congrArg (fun A : Plane →L[ℝ] ℝ => A v) h
  refine ⟨⟨U,R,hUs,hRs,fun p => ?_,fun q => ?_,fun x => ?_,fun p => ?_,fun p hp => ?_⟩⟩
  · change u (w*L p/w,p.1) = p.2
    rw [mul_comm w, mul_div_cancel_right₀ _ hw.ne]
    exact (hflow p).1
  · change w * L (q.1,u (q.2/w,q.1)) = q.2
    rw [hleft, mul_comm, div_mul_cancel₀ _ hw.ne]
  · have h := hleft x a
    rw [hinit] at h
    simp [U,w,h]
  · change fderiv ℝ U p (0,1) < 0
    rw [hmul]
    exact mul_neg_of_neg_of_pos hw (hflow p).2.1
  · change fderiv ℝ U p (1,0) + c p*fderiv ℝ U p (0,1) = 0
    rw [hmul,hmul,← hfc hp]
    have h := (hflow p).2.2
    unfold dv dr at h
    linear_combination w*h

namespace TrialOutgoingChart

variable {a mass : ℝ} {c : Radial} {K : Set Plane}

/-- Express a wave in the shared outgoing coordinates. -/
def wave (J : TrialOutgoingChart a mass c K) (ψ : Plane → ℂ) (q : Plane) : ℂ :=
  ψ (q.1,J.radius q)

theorem wave_smooth (J : TrialOutgoingChart a mass c K) {ψ : Plane → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (J.wave ψ) :=
  hψ.comp (contDiff_fst.prodMk J.radiusSmooth)

theorem wave_label (J : TrialOutgoingChart a mass c K) (ψ : Plane → ℂ) (p : Plane) :
    J.wave ψ (p.1,J.label p) = ψ p := by
  unfold wave
  rw [J.radiusLabel]

/-- A fixed outgoing label traces an integral curve of the outgoing
direction wherever the chart matches the physical speed. -/
theorem radius_path (J : TrialOutgoingChart a mass c K) {t y : ℝ}
    (ht : (t,J.radius (t,y)) ∈ K) :
    HasDerivAt (fun s => (s,J.radius (s,y))) (1,c (t,J.radius (t,y))) t := by
  let R (s : ℝ) := J.radius (s,y)
  let q : Plane := (t,R t)
  have hR : ContDiff ℝ ∞ R := J.radiusSmooth.comp (contDiff_id.prodMk contDiff_const)
  have hpath := (hasDerivAt_id' t).prodMk ((hR.differentiable (by simp) t).hasDerivAt)
  have h := ((J.labelSmooth.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt t hpath)
  have hconst : fderiv ℝ J.label q (1,deriv R t) = 0 :=
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (J.labelRadius (s,y)).symm)).unique
      (hasDerivAt_const t y)
  rw [show ((1,deriv R t) : Plane) = (1,0) + deriv R t • ((0,1) : Plane) by ext <;> simp,
    map_add,map_smul,smul_eq_mul] at hconst
  have htrans := J.transport q ht
  unfold dv dr at htrans
  have he : (deriv R t-c q) * fderiv ℝ J.label q (0,1) = 0 := by
    linear_combination hconst-htrans
  have hne : fderiv ℝ J.label q (0,1) ≠ 0 := (J.decreasing q).ne
  have hvel : deriv R t = c q := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)
  exact hpath.congr_deriv (Prod.ext rfl hvel)

/-- The time derivative at fixed outgoing label is the prescribed
characteristic derivative in the incoming coordinates. -/
theorem wave_time_at (J : TrialOutgoingChart a mass c K) {ψ : Plane → ℂ}
    {p : Plane} (hψ : ContDiffAt ℝ ∞ ψ p) (hp : p ∈ K) :
    fderiv ℝ (J.wave ψ) (p.1,J.label p) (1,0) = Xderiv c ψ p := by
  have hdir : fderiv ℝ J.label p (1,c p) = 0 := by
    rw [show ((1,c p) : Plane) = (1,0) + c p • ((0,1) : Plane) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
    exact J.transport p hp
  let z : Plane → Plane := fun q => (q.1,J.label q)
  have hz := hasFDerivAt_fst.prodMk
    ((J.labelSmooth.differentiable (by simp) p).hasFDerivAt)
  have hw : ContDiffAt ℝ ∞ (J.wave ψ) (z p) := by
    have hinv : ((z p).1,J.radius (z p)) = p := Prod.ext rfl (J.radiusLabel p)
    have hψ' : ContDiffAt ℝ ∞ ψ ((z p).1,J.radius (z p)) := by rw [hinv]; exact hψ
    unfold wave
    exact hψ'.comp (z p) (contDiffAt_fst.prodMk J.radiusSmooth.contDiffAt)
  have hW := (hw.differentiableAt (by simp)).hasFDerivAt.comp p hz
  have he : J.wave ψ ∘ z = ψ := funext (J.wave_label ψ)
  rw [he] at hW
  unfold Xderiv
  rw [hW.fderiv]
  simp [z,hdir]

end TrialOutgoingChart

/-- At a transverse cut the fixed-label segment entering the cut from
earlier stamps stays in the chosen outer band for a positive duration. -/
theorem trialOutgoingChart_reachesCut {a b mass lo r D σ : ℝ} {c : Radial}
    (J : TrialOutgoingChart a mass c (Icc a b ×ˢ Icc lo D))
    (hlo : lo ≤ r) (hr : r < D) (hσa : a < σ) (hσb : σ ≤ b) (hc : 0 < c (σ,D)) :
    ∃ ε > (0 : ℝ), ∀ s ∈ Icc (σ-ε) σ,
      (s,J.radius (s,J.label (σ,D))) ∈ Icc a b ×ˢ Icc r D := by
  let R (s : ℝ) := J.radius (s,J.label (σ,D))
  have hR : ContDiff ℝ ∞ R := J.radiusSmooth.comp (contDiff_id.prodMk contDiff_const)
  have hRσ : R σ = D := J.radiusLabel (σ,D)
  have hp : (σ,J.radius (σ,J.label (σ,D))) ∈ Icc a b ×ˢ Icc lo D := by
    change (σ,R σ) ∈ _
    rw [hRσ]
    exact ⟨⟨hσa.le,hσb⟩,hlo.trans hr.le,le_rfl⟩
  have hD : HasDerivAt R (c (σ,D)) σ := by
    have he := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (J.radius_path hp)
    change HasDerivAt R (c (σ,R σ)) σ at he
    rwa [hRσ] at he
  have hV : IsOpen {s : ℝ | r < R s ∧ 0 < deriv R s} :=
    (isOpen_lt continuous_const hR.continuous).inter
      (isOpen_lt continuous_const (hR.deriv' (n := ∞)).continuous)
  have hσV : σ ∈ {s : ℝ | r < R s ∧ 0 < deriv R s} :=
    ⟨hRσ.symm ▸ hr,hD.deriv.symm ▸ hc⟩
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hσV)
  let ε := min (δ/2) ((σ-a)/2)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hleft : a ≤ σ-ε := by dsimp [ε]; linarith only [min_le_right (δ/2) ((σ-a)/2),hσa]
  have hV' : Icc (σ-ε) σ ⊆ {s : ℝ | r < R s ∧ 0 < deriv R s} := by
    intro s hs
    apply hδV
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    have hle : ε ≤ δ/2 := min_le_left _ _
    linarith only [hle,hs.1,hδ]
  have hmono : MonotoneOn R (Icc (σ-ε) σ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hR.continuous.continuousOn
      (hR.differentiable (by simp)).differentiableOn
    exact fun s hs => ((hV' (interior_subset hs)).2).le
  refine ⟨ε,hε,fun s hs => ⟨⟨hleft.trans hs.1,hs.2.trans hσb⟩,(hV' hs).1.le,?_⟩⟩
  change R s ≤ D
  rw [← hRσ]
  exact hmono hs ⟨sub_le_self _ hε.le,le_rfl⟩ hs.2

/-- All modes and positive frequencies on the same trial subcollar may be
written in one outgoing chart, chosen using only the trial speed. -/
theorem trialWave_commonOutgoing_exists {d : Taper} {S : Static d} {l : Tag}
    (H : QG.Canonical.BH.Trial S l)
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {lo r₀ : ℝ}
    (hr₀ : d.collar < r₀) (hlo : r₀ < lo) (hD : lo < d.D)
    (ht : ContDiff ℝ ∞ H.t)
    (hF : ∀ p : Plane, r₀ ≤ pos H.m p →
      fieldF S H.m p < 1 ∧ (3 ≤ pos H.m p → 0 < fieldF S H.m p))
    (hamb : ∀ p ∈ source d H.start (H.η (M l*(last l+2))), ∃ O : Set Plane,
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ H.u O ∧ ContDiffOn ℝ ∞ H.B O ∧
        ContDiffOn ℝ ∞ H.speed O) :
    let K := Icc H.start (H.η (M l*(last l+2))) ×ˢ Icc lo d.D
    ∃ J : TrialOutgoingChart H.start (M l) H.speed K,
      ∀ i ∈ d.list, ∀ k > (0 : ℝ), ∃ ψ : Plane → ℂ,
        ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ (J.wave ψ) ∧
        ∀ p ∈ K,
          fderiv ℝ (Xderiv H.speed ψ) p (0,1) =
            (H.B p * potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u p)/2) • ψ p ∧
          (p.2 = d.D → fderiv ℝ (J.wave ψ) (p.1,J.label p) (1,0) =
            deriv H.mark p.1 • jin k (H.mark p.1)) ∧
          (p.1 = H.start → J.wave ψ (p.1,J.label p) =
            if i.1 = .polar then polarJoin (M l) i.2 H.density k p.2
              else shock (M l) i.2 k p.2) := by
  let b := H.η (M l*(last l+2))
  let K := Icc H.start b ×ˢ Icc lo d.D
  have hKS : K ⊆ source d H.start b :=
    fun _ hp => ⟨hp.1,hr₀.trans (hlo.trans_le hp.2.1),hp.2.2⟩
  have hM : 0 < M l := by
    have he := H.pre.2.2.2.2 (H.t H.start)
    have hs : H.η (H.t H.start) ≤ -1 := (H.pre.2.2.2.2 H.start).2.2.2.2.trans_le H.pre.1.le
    exact he.2.1 hs ▸ he.1
  obtain ⟨J⟩ := trialOutgoingChart_exists (a := H.start) hM
    (K := K) (isCompact_Icc.prod isCompact_Icc) (c := H.speed) (by
      intro p hp
      obtain ⟨O,hO,hpO,_,_,hc⟩ := hamb p (hKS hp)
      exact ⟨O,hO,hpO,hc⟩)
  refine ⟨J,fun i hi k hk => ?_⟩
  obtain ⟨_,ψ,_,hψ,_,_,hw⟩ := trialWave_subcollar_exists H hdiag hr₀ hlo hD ht hF hamb hi hk
  refine ⟨ψ,hψ,J.wave_smooth hψ,fun p hp => ?_⟩
  obtain ⟨_,he,hcut,hin⟩ := hw p hp
  refine ⟨he,fun hq => ?_,fun hq => ?_⟩
  · rw [J.wave_time_at hψ.contDiffAt hp,hcut hq]
  · rw [J.wave_label,hin hq]

end QG.Scalar.Barriers
