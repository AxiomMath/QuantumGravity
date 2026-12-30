import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingDateGraph

/-! The physical upper graph in the original ADM radius, with a signed extension through its rim. -/

noncomputable section

open Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private seedIncoming_bracket_inverse from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingDateGraph

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The original incoming ray determines a smooth ADM date at each physical radius, with
the date map defined on an open interval through both endpoints of the signed ray. -/
theorem SeedDiamondRawInputs.stokes_upperGraph
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
      MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
      ∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1 := by
  let D := P.realize hχ hz
  let F (s : ℝ) := (P.q (0,s)).2
  let G (s : ℝ) := (P.q (0,s)).1
  have hQ : ContDiffOn ℝ ∞ (fun r : ℝ => P.q (0,r)) P.S :=
    P.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u,hr⟩)
  have hF : ContDiffOn ℝ ∞ F P.S := hQ.snd
  have hG : ContDiffOn ℝ ∞ G P.S := hQ.fst
  have hF₀ : F 0 = 0 := congrArg Prod.snd P.tip
  have hFb : F P.rim = b := congrArg Prod.snd P.equator
  have hG₀ : G 0 = P.future := congrArg Prod.fst P.tip
  have hGb : G P.rim = 0 := congrArg Prod.fst P.equator
  have hD (r : ℝ) (hr : r ∈ P.S) : 0 < deriv F r ∧ deriv G r < 0 := by
    obtain ⟨hV,d,hd,hRay⟩ := P.ray (0,r) ⟨P.zero_u,hr⟩
    refine ⟨?_,?_⟩
    · rw [hRay.hasFDerivAt.snd.hasDerivAt.deriv]
      simpa using mul_pos hV hd
    · rw [hRay.hasFDerivAt.fst.hasDerivAt.deriv]
      simpa using neg_lt_zero.mpr hd
  have hMono : StrictMonoOn F P.S :=
    strictMonoOn_of_deriv_pos P.convex_s hF.continuousOn fun r hr => (hD r (interior_subset hr)).1
  have hAnti : StrictAntiOn G P.S :=
    strictAntiOn_of_deriv_neg P.convex_s hG.continuousOn fun r hr => (hD r (interior_subset hr)).2
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hSb : P.rim ∈ P.S := P.arc ⟨P.rim_pos.le,le_rfl⟩
  obtain ⟨l₀,hl₀,h₀,hh₀,hSub⟩ := seedUpper_signedInterval P.open_s P.rim_pos P.arc
  let l := l₀/2
  let h := (P.rim+h₀)/2
  have hl : l < 0 := by dsimp [l]; linarith
  have hh : P.rim < h := by dsimp [h]; linarith
  have hlh : l < h := hl.trans (P.rim_pos.trans hh)
  have hBracket : Icc l h ⊆ P.S := by
    intro r hr
    apply hSub
    exact ⟨by dsimp [l] at hr; linarith [hr.1],by dsimp [h] at hr; linarith [hr.2]⟩
  have hFl : F l < 0 :=
    (hMono (hBracket ⟨le_rfl,hlh.le⟩) hS₀ hl).trans_eq hF₀
  have hFh : b < F h :=
    (hFb.symm.trans_lt (hMono hSb (hBracket ⟨hlh.le,le_rfl⟩) hh))
  let V := Ioo (F l) (F h)
  have hV : Icc 0 b ⊆ V := fun _ hr => ⟨hFl.trans_le hr.1,hr.2.trans_lt hFh⟩
  let F₂ (p : ℝ × ℝ) := F p.2
  have hF₂ : ContDiffOn ℝ ∞ F₂ ((univ : Set ℝ) ×ˢ P.S) :=
    hF.comp contDiffOn_snd (fun _ hp => hp.2)
  obtain ⟨S,hS,hInv⟩ := seedIncoming_bracket_inverse (isOpen_univ.prod P.open_s) hF₂
    (P := (univ : Set ℝ)) (A := F l) (B := F h) isOpen_univ hlh
    (fun _ hr => ⟨hr.1,hBracket hr.2⟩)
    (fun _ _ r hr => (hD r (hBracket (Ioo_subset_Icc_self hr))).1)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  let inv (r : ℝ) := S (0,r)
  let T (r : ℝ) := G (inv r)
  have hI (r : ℝ) (hr : r ∈ V) := hInv 0 (mem_univ _) r hr
  have hInvS : MapsTo inv V P.S := fun r hr => hBracket (Ioo_subset_Icc_self (hI r hr).1)
  have hInv₀ : inv 0 = 0 :=
    (hI 0 (hV ⟨le_rfl,P.radius_pos.le⟩)).2.2.1 0 ⟨hl,P.rim_pos.trans hh⟩ hF₀
  have hInvb : inv b = P.rim :=
    (hI b (hV ⟨P.radius_pos.le,le_rfl⟩)).2.2.1 P.rim ⟨hl.trans P.rim_pos,hh⟩ hFb
  have hInvC : ContDiffOn ℝ ∞ inv V :=
    hS.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨mem_univ _,hr⟩)
  have hCore (r : ℝ) (hr : r ∈ Icc 0 b) : inv r ∈ Icc 0 P.rim := by
    have hF' : F (inv r) = r := (hI r (hV hr)).2.1
    refine ⟨le_of_not_gt fun hlt => ?_,le_of_not_gt fun hlt => ?_⟩
    · have he := hMono (hInvS (hV hr)) hS₀ hlt
      rw [hF',hF₀] at he
      exact he.not_ge hr.1
    · have he := hMono hSb (hInvS (hV hr)) hlt
      rw [hF',hFb] at he
      exact he.not_ge hr.2
  refine ⟨V,T,isOpen_Ioo,hV,hG.comp hInvC hInvS,?_,?_,?_,?_,?_⟩
  · exact fun r hr => P.date (0,inv r) ⟨P.zero_u,hInvS hr⟩
  · exact (congrArg G hInv₀).trans hG₀
  · exact (congrArg G hInvb).trans hGb
  · intro r hr
    have hs := hCore r hr
    have hMem := P.arc hs
    refine ⟨⟨?_,?_⟩,inv r,hs,Prod.ext rfl (hI r (hV hr)).2.1⟩
    · exact hGb.ge.trans (hAnti.antitoneOn hMem hSb hs.2)
    · exact (hAnti.antitoneOn hS₀ hMem hs.1).trans hG₀.le
  · intro s hs
    have hr : F s ∈ Icc 0 b := ⟨hF₀.ge.trans (hMono.monotoneOn hS₀ (P.arc hs) hs.1),
      (hMono.monotoneOn (P.arc hs) hSb hs.2).trans hFb.le⟩
    refine ⟨hr,congrArg G ?_⟩
    exact (hI (F s) (hV hr)).2.2.1 s ⟨hl.trans_le hs.1,hs.2.trans_lt hh⟩ rfl

end QG.Scalar.Laboratory
