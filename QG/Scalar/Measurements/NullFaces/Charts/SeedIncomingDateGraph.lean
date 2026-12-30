import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! The marked incoming areal arc as a smooth radius graph over ADM date. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The finite-order fibre inverses agree on their whole common bracket,
so a jointly smooth radius admits one jointly smooth inverse. -/
private theorem seedIncoming_bracket_inverse {O : Set (X × ℝ)} (hO : IsOpen O)
    {F : X × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F O) {P : Set X} (hP : IsOpen P)
    {l h A B : ℝ} (hlh : l < h) (hBox : P ×ˢ Icc l h ⊆ O)
    (hSlope : ∀ p ∈ P, ∀ s ∈ Ioo l h, 0 < deriv (fun r => F (p,r)) s)
    (hEnds : ∀ p ∈ P, F (p,l) ≤ A ∧ B ≤ F (p,h)) :
    ∃ τ : X × ℝ → ℝ, ContDiffOn ℝ ∞ τ (P ×ˢ Ioo A B) ∧
      ∀ p ∈ P, ∀ r ∈ Ioo A B,
        τ (p,r) ∈ Ioo l h ∧ F (p,τ (p,r)) = r ∧
        (∀ s ∈ Ioo l h, F (p,s) = r → τ (p,r) = s) ∧
        HasDerivAt (fun s => τ (p,s)) (deriv (fun s => F (p,s)) (τ (p,r)))⁻¹ r := by
  obtain ⟨τ,_,hInv⟩ := affineRadius_inverse_of_bracket (m := 1) le_rfl hO
    (hF.of_le (by simp)) hP hlh hBox hSlope hEnds
  refine ⟨τ,contDiffOn_infty.mpr (fun n => ?_),hInv⟩
  obtain ⟨σ,hσ,hLaw⟩ := affineRadius_inverse_of_bracket (m := max n 1) (le_max_right _ _) hO
    (hF.of_le (by simp)) hP hlh hBox hSlope hEnds
  apply (hσ.of_le (by exact_mod_cast le_max_left n 1)).congr
  intro a ha
  have hAt := hInv a.1 ha.1 a.2 ha.2
  exact ((hLaw a.1 ha.1 a.2 ha.2).2.2.1 _ hAt.1 hAt.2.1).symm

/-- Reparametrize the original incoming areal chart by ADM time on the
closed marked arc, with one signed extension jointly smooth in the chart
parameters. At the reference parameter it is the same arc in both directions. -/
theorem seedIncoming_arealDateGraph {O : Set (X × ℝ)} (hO : IsOpen O)
    {q : (X × ℝ) → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q O) {p₀ : X}
    {tip rim b : ℝ} (hRim : 0 < rim)
    (hCore : ({p₀} : Set X) ×ˢ Icc 0 rim ⊆ O)
    (hCentre : q (p₀,0) = (tip,0)) (hEquator : q (p₀,rim) = (0,b))
    (hRad : ∀ r ∈ Ioc 0 rim, 0 < (q (p₀,r)).2)
    {v : X × ℝ × ℝ → ℝ}
    (hRay : ∀ a ∈ O, ∃ d > 0,
      HasDerivAt (fun r => q (a.1,r)) (-d,v (a.1,(q a).1,(q a).2)*d) a.2) :
    ∃ (P : Set X) (J : Set ℝ), IsOpen P ∧ p₀ ∈ P ∧ IsOpen J ∧ Icc 0 tip ⊆ J ∧
      ∃ R : X × ℝ → ℝ, ContDiffOn ℝ ∞ R (P ×ˢ J) ∧
        (∀ p ∈ P, ∀ t ∈ J, ∃ s, (p,s) ∈ O ∧ q (p,s) = (t,R (p,t))) ∧
        (∀ p ∈ P, ∀ t ∈ J, HasDerivAt (fun w => R (p,w)) (-v (p,t,R (p,t))) t) ∧
        R (p₀,0) = b ∧ R (p₀,tip) = 0 ∧
        (∀ t ∈ Ico 0 tip, 0 < R (p₀,t)) ∧
        (∀ t ∈ Icc 0 tip, ∃ s ∈ Icc 0 rim, q (p₀,s) = (t,R (p₀,t))) ∧
        ∀ s ∈ Icc 0 rim, (q (p₀,s)).1 ∈ Icc 0 tip ∧
          R (p₀,(q (p₀,s)).1) = (q (p₀,s)).2 := by
  let F (a : X × ℝ) := -(q a).1
  have hF : ContDiffOn ℝ ∞ F O := hq.fst.neg
  have hF0 : F (p₀,0) = -tip := by simp [F,hCentre]
  have hFRim : F (p₀,rim) = 0 := by simp [F,hEquator]
  have hSlope (a : X × ℝ) (ha : a ∈ O) : 0 < deriv (fun r => F (a.1,r)) a.2 := by
    obtain ⟨d,hd,hD⟩ := hRay a ha
    have ht : HasDerivAt (fun r => (q (a.1,r)).1) (-d) a.2 :=
      by simpa using hD.hasFDerivAt.fst.hasDerivAt
    have ht' : HasDerivAt (fun r => F (a.1,r)) d a.2 := by
      have hh := ht.neg
      change HasDerivAt (fun r => F (a.1,r)) (- -d) a.2 at hh
      rwa [neg_neg] at hh
    rw [ht'.deriv]
    exact hd
  obtain ⟨P₀,S,hP₀,hS,hPinc,hSinc,hProduct⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hCore
  have hp₀ : p₀ ∈ P₀ := hPinc rfl
  obtain ⟨L,hL,H,hH,hSI⟩ := seedUpper_signedInterval hS hRim hSinc
  let l := L/2
  let h := (H+rim)/2
  have hl : l < 0 := by dsimp [l]; linarith
  have hh : rim < h := by dsimp [h]; linarith
  have hEnds : Icc l h ⊆ S := by
    intro r hr
    apply hSI
    exact ⟨by dsimp [l] at hr; linarith [hr.1],by dsimp [h] at hr; linarith [hr.2]⟩
  have hlh : l < h := hl.trans (hRim.trans hh)
  have h0Int : (0 : ℝ) ∈ Ioo l h := ⟨hl,hRim.trans hh⟩
  have hRimInt : rim ∈ Ioo l h := ⟨hl.trans hRim,hh⟩
  have hDom (p : X) (hp : p ∈ P₀) (r : ℝ) (hr : r ∈ Icc l h) : (p,r) ∈ O :=
    hProduct ⟨hp,hEnds hr⟩
  have hMono : StrictMonoOn (fun r => F (p₀,r)) (Icc l h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => hDom p₀ hp₀ r hr)
    · intro r hr
      exact hSlope (p₀,r) (hDom p₀ hp₀ r (interior_subset hr))
  have hLo : F (p₀,l) < -tip :=
    (hMono ⟨le_rfl,hlh.le⟩ (Ioo_subset_Icc_self h0Int) hl).trans_le hF0.le
  have hHi : 0 < F (p₀,h) :=
    hFRim.ge.trans_lt (hMono (Ioo_subset_Icc_self hRimInt) ⟨hlh.le,le_rfl⟩ hh)
  let A := (F (p₀,l)-tip)/2
  let B := F (p₀,h)/2
  have hALo : A < -tip := by dsimp [A]; linarith
  have hBHi : 0 < B := by dsimp [B]; linarith
  let P₁ := P₀ ∩ (fun p => F (p,l)) ⁻¹' Iio A
  let P := P₁ ∩ (fun p => F (p,h)) ⁻¹' Ioi B
  have hCL : ContinuousOn (fun p => F (p,l)) P₀ :=
    hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hDom p hp l ⟨le_rfl,hlh.le⟩)
  have hCH : ContinuousOn (fun p => F (p,h)) P₀ :=
    hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hDom p hp h ⟨hlh.le,le_rfl⟩)
  have hP₁ : IsOpen P₁ := hCL.isOpen_inter_preimage hP₀ isOpen_Iio
  have hP : IsOpen P := (hCH.mono inter_subset_left).isOpen_inter_preimage hP₁ isOpen_Ioi
  have hp : p₀ ∈ P := ⟨⟨hp₀,show F (p₀,l) < A by dsimp [A]; linarith⟩,
    show B < F (p₀,h) by dsimp [B]; linarith⟩
  have hBox : P ×ˢ Icc l h ⊆ O := fun a ha => hDom a.1 ha.1.1.1 a.2 ha.2
  obtain ⟨τ,hτ,hInv⟩ := seedIncoming_bracket_inverse hO hF hP hlh hBox
    (fun p hp r hr => hSlope (p,r) (hBox ⟨hp,Ioo_subset_Icc_self hr⟩))
    (fun p hp => ⟨(show F (p,l) < A from hp.1.2).le,(show B < F (p,h) from hp.2).le⟩)
  let J := Ioo (-B) (-A)
  have hJ : Icc 0 tip ⊆ J := fun _ ht =>
    ⟨(neg_lt_zero.mpr hBHi).trans_le ht.1,ht.2.trans_lt (lt_neg_of_lt_neg hALo)⟩
  have hNeg (t : ℝ) (ht : t ∈ J) : -t ∈ Ioo A B :=
    ⟨lt_neg_of_lt_neg ht.2,neg_lt_of_neg_lt ht.1⟩
  let inv (p : X × ℝ) := (p.1,τ (p.1,-p.2))
  let R (p : X × ℝ) := (q (inv p)).2
  have hInvO (a : X × ℝ) (ha : a ∈ P ×ˢ J) : inv a ∈ O :=
    hBox ⟨ha.1,Ioo_subset_Icc_self (hInv _ ha.1 _ (hNeg _ ha.2)).1⟩
  have hInvC : ContDiffOn ℝ ∞ inv (P ×ˢ J) :=
    contDiffOn_fst.prodMk (hτ.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg)
      (fun a ha => ⟨ha.1,hNeg _ ha.2⟩))
  have hDate (p : X) (hp' : p ∈ P) (t : ℝ) (ht : t ∈ J) : q (inv (p,t)) = (t,R (p,t)) := by
    have he := (hInv p hp' (-t) (hNeg t ht)).2.1
    exact Prod.ext (neg_injective he) rfl
  have hRef (t : ℝ) (ht : t ∈ Icc 0 tip) : τ (p₀,-t) ∈ Icc 0 rim := by
    have h := hInv p₀ hp (-t) (hNeg t (hJ ht))
    have hIn := Ioo_subset_Icc_self h.1
    refine ⟨le_of_not_gt (fun hlt => ?_),le_of_not_gt (fun hlt => ?_)⟩
    · have hh' := hMono hIn (Ioo_subset_Icc_self h0Int) hlt
      change F (p₀,τ (p₀,-t)) < F (p₀,0) at hh'
      rw [h.2.1,hF0] at hh'
      linarith [ht.2]
    · have hh' := hMono (Ioo_subset_Icc_self hRimInt) hIn hlt
      change F (p₀,rim) < F (p₀,τ (p₀,-t)) at hh'
      rw [h.2.1,hFRim] at hh'
      linarith [ht.1]
  have hDateRange (s : ℝ) (hs : s ∈ Icc 0 rim) : (q (p₀,s)).1 ∈ Icc 0 tip := by
    have hin : s ∈ Icc l h := ⟨hl.le.trans hs.1,hs.2.trans hh.le⟩
    have hFrom := hMono.monotoneOn (Ioo_subset_Icc_self h0Int) hin hs.1
    have hTo := hMono.monotoneOn hin (Ioo_subset_Icc_self hRimInt) hs.2
    rw [hF0] at hFrom
    rw [hFRim] at hTo
    change -tip ≤ -(q (p₀,s)).1 at hFrom
    change -(q (p₀,s)).1 ≤ 0 at hTo
    exact ⟨by linarith,by linarith⟩
  have hBack (s : ℝ) (hs : s ∈ Icc 0 rim) : R (p₀,(q (p₀,s)).1) = (q (p₀,s)).2 := by
    have hτs := (hInv p₀ hp _ (hNeg _ (hJ (hDateRange s hs)))).2.2.1 s
      ⟨hl.trans_le hs.1,hs.2.trans_lt hh⟩ rfl
    change (q (p₀,τ (p₀,-(q (p₀,s)).1))).2 = (q (p₀,s)).2
    rw [hτs]
  refine ⟨P,J,hP,hp,isOpen_Ioo,hJ,R,(hq.comp hInvC hInvO).snd,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp' t ht
    exact ⟨τ (p,-t),hInvO (p,t) ⟨hp',ht⟩,hDate p hp' t ht⟩
  · intro p hp' t ht
    let s := τ (p,-t)
    obtain ⟨d,hd,hD⟩ := hRay (p,s) (hInvO (p,t) ⟨hp',ht⟩)
    have hT : HasDerivAt (fun r => (q (p,r)).1) (-d) s := by
      simpa using hD.hasFDerivAt.fst.hasDerivAt
    have hF' : deriv (fun r => F (p,r)) s = d := by
      have h := hT.neg
      change HasDerivAt (fun r => F (p,r)) (- -d) s at h
      exact h.deriv.trans (neg_neg _)
    have hτ' := (hInv p hp' (-t) (hNeg t ht)).2.2.2
    change HasDerivAt (fun w => τ (p,w)) (deriv (fun r => F (p,r)) s)⁻¹ (-t) at hτ'
    rw [hF'] at hτ'
    have hArg : HasDerivAt (fun w => τ (p,-w)) (-d⁻¹) t := by
      have h := hτ'.comp t ((hasDerivAt_id' t).neg)
      change HasDerivAt (fun w => τ (p,-w)) (d⁻¹ * (-1)) t at h
      simpa only [mul_neg,mul_one] using h
    have hR' : HasDerivAt (fun r => (q (p,r)).2) (v (p,(q (p,s)).1,(q (p,s)).2)*d) s :=
      by simpa using hD.hasFDerivAt.snd.hasDerivAt
    have h := hR'.comp t hArg
    have hAt : q (p,s) = (t,R (p,t)) := hDate p hp' t ht
    rw [hAt] at h
    change HasDerivAt (fun w => R (p,w)) (v (p,t,R (p,t))*d * (-d⁻¹)) t at h
    rwa [mul_neg,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one] at h
  · simpa only [hEquator] using hBack rim ⟨hRim.le,le_rfl⟩
  · simpa only [hCentre] using hBack 0 ⟨le_rfl,hRim.le⟩
  · intro t ht
    have hs := hRef t (Ico_subset_Icc_self ht)
    have hPos : 0 < τ (p₀,-t) := by
      by_contra! hLe
      have hh' := hMono.monotoneOn
        ⟨hl.le.trans hs.1,hs.2.trans hh.le⟩ (Ioo_subset_Icc_self h0Int) hLe
      change F (p₀,τ (p₀,-t)) ≤ F (p₀,0) at hh'
      rw [(hInv p₀ hp _ (hNeg _ (hJ (Ico_subset_Icc_self ht)))).2.1,hF0] at hh'
      linarith [ht.2]
    exact hRad _ ⟨hPos,hs.2⟩
  · intro t ht
    exact ⟨_,hRef t ht,hDate p₀ hp t (hJ ht)⟩
  · exact fun s hs => ⟨hDateRange s hs,hBack s hs⟩

/-- The marked ray of `seedIncoming_rawTube`, with the clock label fixed at
zero, in the form used by the causal radial comparison. -/
theorem seedIncoming_markedDateGraph {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hU₀ : 0 ∈ U) {tip rim b : ℝ} (hRim : 0 < rim) (hArc : Icc 0 rim ⊆ S)
    {q : (ℝ × ℝ) → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    (hCentre : q (0,0) = (tip,0)) (hEquator : q (0,rim) = (0,b))
    (hRad : ∀ a ∈ U ×ˢ S, 0 < a.2 → 0 < (q a).2) {v : (ℝ × ℝ) → ℝ}
    (hRay : ∀ a ∈ U ×ˢ S, ∃ d > 0, HasDerivAt (fun r => q (a.1,r)) (-d,v (q a)*d) a.2) :
    ∃ J : Set ℝ, IsOpen J ∧ Icc 0 tip ⊆ J ∧ ∃ R : ℝ → ℝ,
      ContDiffOn ℝ ∞ R J ∧ R 0 = b ∧ R tip = 0 ∧ (∀ t ∈ Ico 0 tip, 0 < R t) ∧
      (∀ t ∈ J, HasDerivAt R (-v (t,R t)) t) ∧
      (∀ t ∈ Icc 0 tip, ∃ s ∈ Icc 0 rim, q (0,s) = (t,R t)) ∧
      ∀ s ∈ Icc 0 rim, (q (0,s)).1 ∈ Icc 0 tip ∧ R (q (0,s)).1 = (q (0,s)).2 := by
  have hCore : ({0} : Set ℝ) ×ˢ Icc 0 rim ⊆ U ×ˢ S := fun a ha =>
    ⟨(mem_singleton_iff.mp ha.1).symm ▸ hU₀,hArc ha.2⟩
  obtain ⟨P,J,_,hP₀,hJ,hArc',R,hR,_,hD,h0,htip,hPos,hGraph,hBack⟩ :=
    seedIncoming_arealDateGraph (hU.prod hS) hq hRim hCore hCentre hEquator
      (fun r hr => hRad (0,r) ⟨hU₀,hArc ⟨hr.1.le,hr.2⟩⟩ hr.1)
      (v := fun a : ℝ × ℝ × ℝ => v a.2) hRay
  exact ⟨J,hJ,hArc',fun t => R (0,t),hR.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ ht => ⟨hP₀,ht⟩),h0,htip,hPos,hD 0 hP₀,hGraph,hBack⟩

omit [CompleteSpace X] in
/-- If the equatorial tip inverse is already a smooth family, use it directly
in the signed elapsed-time flow. The extra parameter can be the equatorial
coordinate radius, so the open domain includes both seed and rim variation. -/
theorem seedIncoming_elapsedDateGraph {P W : Set (X × ℝ)} (hW : IsOpen W)
    {J : Set ℝ} (hJ : Convex ℝ J) (hJ₀ : 0 ∈ J) (hP : IsOpen P) (hJOpen : IsOpen J)
    {ρ : (X × ℝ) × ℝ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (P ×ˢ J))
    (hInit : ∀ a ∈ P, ρ (a,0) = 0) {v : X × ℝ × ℝ → ℝ}
    (hODE : ∀ a ∈ P, ∀ s ∈ J, 0 < v (a.1,a.2-s,ρ (a,s)) ∧
      HasDerivAt (fun w => ρ (a,w)) (v (a.1,a.2-s,ρ (a,s))) s)
    {T : X × ℝ → ℝ} (hT : ContDiffOn ℝ ∞ T W)
    (hMarked : ∀ z ∈ W, 0 < z.2 →
      0 < T z ∧ (z.1,T z) ∈ P ∧ T z ∈ J ∧ ρ ((z.1,T z),T z) = z.2) :
    let R (a : (X × ℝ) × ℝ) := ρ ((a.1.1,T a.1),T a.1-a.2)
    ∃ V : Set ((X × ℝ) × ℝ), IsOpen V ∧ ContDiffOn ℝ ∞ R V ∧
      (∀ a ∈ V, HasDerivAt (fun t => R (a.1,t)) (-v (a.1.1,a.2,R a)) a.2) ∧
      ∀ z ∈ W, 0 < z.2 →
        (∀ t ∈ Icc 0 (T z), (z,t) ∈ V) ∧ R (z,0) = z.2 ∧ R (z,T z) = 0 ∧
        ∀ t ∈ Ico 0 (T z), 0 < R (z,t) := by
  let arg (a : (X × ℝ) × ℝ) := ((a.1.1,T a.1),T a.1-a.2)
  let R (a : (X × ℝ) × ℝ) := ρ (arg a)
  let V := (W ×ˢ (univ : Set ℝ)) ∩ arg ⁻¹' (P ×ˢ J)
  have hT' : ContDiffOn ℝ ∞ (fun a : (X × ℝ) × ℝ => T a.1) (W ×ˢ univ) :=
    hT.comp contDiffOn_fst (fun _ ha => ha.1)
  have hArg : ContDiffOn ℝ ∞ arg (W ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_fst.fst.prodMk hT').prodMk (hT'.sub contDiffOn_snd)
  have hV : IsOpen V := hArg.continuousOn.isOpen_inter_preimage (hW.prod isOpen_univ) (hP.prod hJOpen)
  have hRC : ContDiffOn ℝ ∞ R V := hρ.comp (hArg.mono inter_subset_left) (fun _ ha => ha.2)
  refine ⟨V,hV,hRC,?_,?_⟩
  · intro a ha
    have hd := (hODE _ ha.2.1 _ ha.2.2).2
    have h := hd.comp a.2 ((hasDerivAt_id' a.2).const_sub (T a.1))
    change HasDerivAt (fun t => R (a.1,t)) (v (a.1.1,T a.1-(T a.1-a.2),R a)*(-1)) a.2 at h
    rwa [sub_sub_cancel,mul_neg,mul_one] at h
  · intro z hz hb
    obtain ⟨_,hBase,hTip,hRim⟩ := hMarked z hz hb
    have hArc (t : ℝ) (ht : t ∈ Icc 0 (T z)) : T z-t ∈ J :=
      hJ.ordConnected.out hJ₀ hTip ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have hMono : StrictMonoOn (fun s => ρ ((z.1,T z),s)) J := by
      apply strictMonoOn_of_deriv_pos hJ
      · exact hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => ⟨hBase,hs⟩)
      · intro s hs
        have hs' := interior_subset hs
        rw [(hODE _ hBase s hs').2.deriv]
        exact (hODE _ hBase s hs').1
    refine ⟨fun t ht => ⟨⟨hz,mem_univ _⟩,hBase,hArc t ht⟩,?_,?_,?_⟩
    · simpa only [R,arg,sub_zero] using hRim
    · simp only [sub_self]
      exact hInit _ hBase
    · intro t ht
      have hh := hMono hJ₀ (hArc t (Ico_subset_Icc_self ht)) (sub_pos.mpr ht.2)
      change ρ ((z.1,T z),0) < R (z,t) at hh
      simpa only [hInit _ hBase] using hh

end QG.Scalar.Laboratory
