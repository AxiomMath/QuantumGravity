import QG.Scalar.BlackHoles.Barriers.RadialWaves.InteriorWaveFlow
import QG.Scalar.BlackHoles.Barriers.RadialWaves.OutgoingCharacteristicCutoff
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveData
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWavePotential
import QG.Canonical.BlackHoles.Exterior

/-! The canonical trial wave in incoming coordinates on a compact subcollar. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.TrialFamily (source target)
open QG.Canonical.Incoming (cut exterior markInterval)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

private theorem trialWave_ambient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : Set E}
    (h : ∀ p ∈ K, ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ f V) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ f O := by
  choose V hV hpV hf using fun p : K => h p p.property
  let O := ⋃ p : K, V p
  refine ⟨O,isOpen_iUnion hV,fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩,?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := mem_iUnion.mp hp
  exact ((hf q).contDiffAt ((hV q).mem_nhds hq)).contDiffWithinAt

private theorem trialWave_complex_extension {K O : Set ℝ} {f : ℝ → ℂ}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ,hχ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKL
  have hSupp : tsupport χ ⊆ L := by
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hL.isClosed
  refine ⟨fun p => χ p • f p,contDiff_iff_contDiffAt.mpr (fun p => ?_),fun p hp => ?_⟩
  · by_cases hp : p ∈ O
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds hp))
    · have hout : p ∉ tsupport χ := fun h => hp (hLO (hSupp h))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
      simp [hy]
  · change χ p • f p = f p
    rw [(hone p).mp hp, one_smul]

variable {d : Taper} {S : Static d} {l : Tag}

private theorem trialWave_mass_pos (H : QG.Canonical.BH.Trial S l) : 0 < M l := by
  have ha := H.pre.2.2.2.2 (H.t H.start)
  have hs : H.η (H.t H.start) ≤ -1 := (H.pre.2.2.2.2 H.start).2.2.2.2.trans_le H.pre.1.le
  exact ha.2.1 hs ▸ ha.1

private theorem trialWave_time_lt (H : QG.Canonical.BH.Trial S l) :
    H.start < H.η (M l*(last l+2)) := by
  have hη : StrictMono H.η := strictMono_of_deriv_pos fun z => by
    have h := H.pre.2.2.2.2 z
    rw [h.2.2.1.deriv]
    exact inv_pos.mpr h.1
  have ht₀ : H.η 0 = 0 := H.pre.2.1
  have hM := trialWave_mass_pos H
  have hfinish₀ : 0 ≤ M l*(last l+2) := by unfold last; positivity
  have hfinish : 0 ≤ H.η (M l*(last l+2)) := ht₀ ▸ hη.monotone hfinish₀
  linarith only [H.pre.1,hfinish]

private theorem trialWave_cut_extension (H : QG.Canonical.BH.Trial S l)
    (ht : ContDiff ℝ ∞ H.t) (k : ℝ) :
    ∃ j : ℝ → ℂ, ContDiff ℝ ∞ j ∧ EqOn j
      (fun s => deriv H.mark s • jin k (H.mark s)) (markInterval l H.η H.start) := by
  let I := markInterval l H.η H.start
  let C := fun s => cut d H.m (H.t s)
  let A := H.trace.V ∘ C
  have hm := contDiff_infty.mpr H.pre.2.2.2.1
  have hC : ContDiff ℝ ∞ C := ht.prodMk (contDiff_const.mul (hm.comp ht))
  have heq : EqOn H.mark A I := H.trace.markValue
  obtain ⟨O,hO,hIO,hA⟩ := trialWave_ambient (f := A) (K := I) (by
    intro s hs
    have he : H.η (H.t s) = s := (H.pre.2.2.2.2 s).2.2.2.2
    have hs' : C s ∈ exterior d l H.m H.η := ⟨he.trans_le hs.2,le_rfl⟩
    obtain ⟨V,hV,hCV,hAV⟩ := H.trace.smooth (C s) hs'
    exact ⟨C ⁻¹' V,hV.preimage hC.continuous,hCV,hAV.comp hC.contDiffOn (fun _ hz => hz)⟩)
  let f : ℝ → ℂ := fun s => deriv A s • jin k (A s)
  have hf : ContDiffOn ℝ ∞ f O :=
    (hA.deriv_of_isOpen hO (by simp)).smul ((trialWave_jin_smooth k).comp_contDiffOn hA)
  obtain ⟨j,hj,hjI⟩ := trialWave_complex_extension (K := I) isCompact_Icc hO hIO hf
  refine ⟨j,hj,fun s hs => (hjI hs).trans ?_⟩
  have huniq : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc (trialWave_time_lt H) s hs
  have hdA := ((hA.contDiffAt (hO.mem_nhds (hIO hs))).differentiableAt (by simp)).hasDerivAt
  have hdM := H.trace.markChain s hs
  have hd := ((hdA.hasDerivWithinAt.congr heq (heq hs)).derivWithin huniq).symm.trans
    (hdM.hasDerivWithinAt.derivWithin huniq)
  change deriv A s • jin k (A s) = deriv H.mark s • jin k (H.mark s)
  rw [← heq hs, hd, hdM.deriv]

/-- On a compact subcollar, solve the mixed equation using the actual trial
speed, potential, affine mark, and mode-dependent initial profile. -/
theorem trialWave_subcollar_exists (H : QG.Canonical.BH.Trial S l)
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {lo r₀ : ℝ}
    (hr₀ : d.collar < r₀) (hlo : r₀ < lo) (hD : lo < d.D)
    (ht : ContDiff ℝ ∞ H.t)
    (hF : ∀ p : Plane, r₀ ≤ pos H.m p →
      fieldF S H.m p < 1 ∧ (3 ≤ pos H.m p → 0 < fieldF S H.m p))
    (hamb : ∀ p ∈ source d H.start (H.η (M l*(last l+2))), ∃ O : Set Plane,
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ H.u O ∧ ContDiffOn ℝ ∞ H.B O ∧
        ContDiffOn ℝ ∞ H.speed O)
    {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    ∃ (U : Radial) (ψ : Plane → ℂ),
      ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, U (H.start,x) = -2*M l*x) ∧
      (∀ p, dr U p < 0) ∧
      ∀ p ∈ Icc H.start (H.η (M l*(last l+2))) ×ˢ Icc lo d.D,
        dv U p + H.speed p * dr U p = 0 ∧
        fderiv ℝ (Xderiv H.speed ψ) p (0,1) =
          (H.B p * potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u p)/2) • ψ p ∧
        (p.2 = d.D → Xderiv H.speed ψ p = deriv H.mark p.1 • jin k (H.mark p.1)) ∧
        (p.1 = H.start → ψ p = if i.1 = .polar then polarJoin (M l) i.2 H.density k p.2
          else shock (M l) i.2 k p.2) := by
  let I := markInterval l H.η H.start
  let K : Set Plane := I ×ˢ Icc lo d.D
  let E := potential d.ζ i.1 i.2 (background S H.m) Prod.snd
  let L (p : Plane) := H.B p * E (H.u p)/2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ source d H.start (H.η (M l*(last l+2))) :=
    fun _ hp => ⟨hp.1,hr₀.trans (hlo.trans_le hp.2.1),hp.2.2⟩
  have hm := contDiff_infty.mpr H.pre.2.2.2.1
  have hmpos (s : ℝ) := (H.pre.2.2.2.2 s).1
  have hpos : Continuous (pos H.m) :=
    continuous_snd.div (hm.continuous.comp continuous_fst) (fun p => (hmpos p.1).ne')
  have hE : ContDiffOn ℝ ∞ E ((pos H.m) ⁻¹' Ioi r₀) := by
    intro p hp
    have hx : r₀ < pos H.m p := hp
    obtain ⟨h₁,h₀⟩ := hF p hx.le
    exact (trialWave_potential_smoothAt S hdiag hm (hmpos p.1) (hr₀.trans hx)
      (fun h => (h₀ h).ne') h₁ hi).contDiffWithinAt
  obtain ⟨O,hO,hKO,hcoeff⟩ := trialWave_ambient
    (f := fun p => (H.speed p,L p)) (K := K) (by
      intro p hp
      obtain ⟨V,hV,hpV,hu,hB,hc⟩ := hamb p (hKS hp)
      let W := V ∩ (pos H.m ∘ H.u) ⁻¹' Ioi r₀
      have hW : IsOpen W := (hpos.comp_continuousOn hu.continuousOn).isOpen_inter_preimage
        hV isOpen_Ioi
      have hpW : p ∈ W := ⟨hpV, by
        change r₀ < pos H.m (H.u p)
        rw [H.coordinates.radius p (hKS hp)]
        exact hlo.trans_le hp.2.1⟩
      have hEc : ContDiffOn ℝ ∞ (fun q => E (H.u q)) W :=
        hE.comp (hu.mono inter_subset_left) (fun _ hq => hq.2)
      exact ⟨W,hW,hpW,(hc.mono inter_subset_left).prodMk
        (((hB.mono inter_subset_left).mul hEc).div_const 2)⟩)
  obtain ⟨J,hJ,hKJ,hJO⟩ := exists_compact_between hK hO hKO
  obtain ⟨c,hc,hc₀,hcEq⟩ := outgoingSpeed_compactExtension hJ hO hJO hcoeff.fst
  obtain ⟨L',hL',_,hLEq⟩ := outgoingSpeed_compactExtension hK hO hKO hcoeff.snd
  obtain ⟨C,hC⟩ := hc.continuous.norm.bddAbove_range_of_hasCompactSupport (hc₀.comp_left norm_zero)
  have hM := trialWave_mass_pos H
  let F : ℝ → ℂ := fun x =>
    if i.1 = .polar then polarJoin (M l) i.2 H.density k x else shock (M l) i.2 k x
  have hFdata : ContDiffOn ℝ ∞ F (Ioi 0) := by
    by_cases h : i.1 = .polar
    · simp only [F,h,ite_true]
      exact trialWave_polarJoin_smooth hM hk (h ▸ d.valid i hi) H.density
    · simp only [F,h,ite_false]
      exact (trialWave_shock_smooth (M l) i.2 k).contDiffOn
  have hlo₀ : 0 < lo := ((by linarith only [d.limits.2.1] : 0 < d.collar).trans hr₀).trans hlo
  obtain ⟨F',hF',hFEq⟩ := trialWave_complex_extension (K := Icc lo d.D)
    isCompact_Icc isOpen_Ioi (fun _ h => hlo₀.trans_le h.1) hFdata
  obtain ⟨j,hj,hjEq⟩ := trialWave_cut_extension H ht k
  obtain ⟨U,ψ,hU,hψ,hinit,hflow,hwave⟩ := interiorWave_exists
    (a := H.start) (b := H.η (M l*(last l+2))) hD hM hc hL' hF' hj
    (fun _ _ => ⟨C,fun s _ x => by simpa only [Real.norm_eq_abs] using hC ⟨(s,x),rfl⟩⟩)
  refine ⟨U,ψ,hU,hψ,hinit,fun p => (hflow p).1,fun p hp => ?_⟩
  have hJp : ∀ᶠ q in 𝓝 p, q ∈ interior J := isOpen_interior.mem_nhds (hKJ hp)
  have hcN : c =ᶠ[𝓝 p] H.speed := hJp.mono (fun _ hx => hcEq (interior_subset hx))
  have hXN : Xderiv c ψ =ᶠ[𝓝 p] Xderiv H.speed ψ :=
    hcN.mono (fun q hq => by simp only [Xderiv,hq])
  obtain ⟨he,hcut,hin⟩ := hwave p hp
  refine ⟨hcN.eq_of_nhds ▸ (hflow p).2, ?_, ?_, ?_⟩
  · rw [← hXN.fderiv_eq, he, hLEq hp]
  · intro hq
    rw [← hXN.eq_of_nhds, hcut hq, hjEq hp.1]
  · intro hq
    exact (hin hq).trans (hFEq hp.2)

/-- Transport the wave to the actual physical chart. Derivative identities
hold up to the edges of the closed subcollar by uniqueness of derivatives
within the nondegenerate coordinate rectangle. -/
theorem trialWave_physical_subcollar_exists (H : QG.Canonical.BH.Trial S l)
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {lo r₀ : ℝ}
    (hr₀ : d.collar < r₀) (hlo : r₀ < lo) (hD : lo < d.D)
    (ht : ContDiff ℝ ∞ H.t)
    (hF : ∀ p : Plane, r₀ ≤ pos H.m p →
      fieldF S H.m p < 1 ∧ (3 ≤ pos H.m p → 0 < fieldF S H.m p))
    (hamb : ∀ p ∈ source d H.start (H.η (M l*(last l+2))), ∃ O : Set Plane,
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ H.u O ∧ ContDiffOn ℝ ∞ H.B O ∧
        ContDiffOn ℝ ∞ H.speed O)
    {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    let K := Icc H.start (H.η (M l*(last l+2))) ×ˢ Icc lo d.D
    ∃ (U : Radial) (Ψ : Plane → ℂ),
      ContDiff ℝ ∞ U ∧ ContDiffOn ℝ ∞ Ψ (H.u '' K) ∧
      (∀ x, U (H.start,x) = -2*M l*x) ∧
      (∀ p, dr U p < 0) ∧
      ∀ p ∈ K,
        dv U p + H.speed p * dr U p = 0 ∧
        fderiv ℝ (Xderiv H.speed (Ψ ∘ H.u)) p (0,1) =
          (H.B p * potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u p)/2) • Ψ (H.u p) ∧
        (p.2 = d.D → Xderiv H.speed (Ψ ∘ H.u) p = deriv H.mark p.1 • jin k (H.mark p.1)) ∧
        (p.1 = H.start → Ψ (H.u p) = if i.1 = .polar then polarJoin (M l) i.2 H.density k p.2
          else shock (M l) i.2 k p.2) := by
  let b := H.η (M l*(last l+2))
  let K := Icc H.start b ×ˢ Icc lo d.D
  have hKS : K ⊆ source d H.start b :=
    fun _ hp => ⟨hp.1,hr₀.trans (hlo.trans_le hp.2.1),hp.2.2⟩
  obtain ⟨U,ψ,hU,hψ,hinit,hdec,hwave⟩ :=
    trialWave_subcollar_exists H hdiag hr₀ hlo hD ht hF hamb hi hk
  obtain ⟨v,hv,hvs⟩ := H.coordinates.inverse
  let Ψ := ψ ∘ v
  have hΨ (q : Plane) (hq : q ∈ H.u '' K) : ContDiffAt ℝ ∞ Ψ q := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact hψ.contDiffAt.fun_comp (H.u p) (hvs (H.u p) (H.coordinates.coverage.mapsTo (hKS hp)))
  have hΨu : EqOn (Ψ ∘ H.u) ψ K := fun q hq => by
    change ψ (v (H.u q)) = ψ q
    rw [hv (hKS hq)]
  have hΨus (q : Plane) (hq : q ∈ K) : ContDiffAt ℝ ∞ (Ψ ∘ H.u) q :=
    (hΨ (H.u q) (mem_image_of_mem H.u hq)).comp q (H.coordinates.smooth q (hKS hq))
  have huniq : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc (trialWave_time_lt H)).prod (uniqueDiffOn_Icc hD)
  have hdiff {f g : Plane → ℂ} (he : EqOn f g K) {q : Plane} (hq : q ∈ K)
      (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q) :
      fderiv ℝ f q = fderiv ℝ g q := by
    rw [← fderivWithin_eq_fderiv (huniq q hq) (hf.differentiableAt (by simp)),
      ← fderivWithin_eq_fderiv (huniq q hq) (hg.differentiableAt (by simp)),
      fderivWithin_congr' he hq]
  have hX : EqOn (Xderiv H.speed (Ψ ∘ H.u)) (Xderiv H.speed ψ) K := fun q hq => by
    unfold Xderiv
    rw [hdiff hΨu hq (hΨus q hq) hψ.contDiffAt]
  refine ⟨U,Ψ,hU,fun q hq => (hΨ q hq).contDiffWithinAt,hinit,hdec,fun q hq => ?_⟩
  obtain ⟨O,hO,hqO,_,_,hc⟩ := hamb q (hKS hq)
  have hX_smooth {f : Plane → ℂ} (hf : ContDiffAt ℝ ∞ f q) :
      ContDiffAt ℝ ∞ (Xderiv H.speed f) q :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (hc.contDiffAt (hO.mem_nhds hqO)))
  have hd := hdiff hX hq (hX_smooth (hΨus q hq)) (hX_smooth hψ.contDiffAt)
  obtain ⟨ht',he,hcut,hin⟩ := hwave q hq
  simp only [hd,hX hq,show Ψ (H.u q) = ψ q from hΨu hq]
  exact ⟨ht',he,hcut,hin⟩

end QG.Scalar.Barriers
