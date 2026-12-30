import QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

/-! Smooth areal targets pulled back from a finite affine profile. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private lowCut_integral_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {z : Label} {χ : Test} {θ : Param}

/-- Pull the affine profile back on the closed areal cut and extend by zero.
The affine endpoint collars give a smooth profile supported inside the cut. -/
theorem seedMaster_arealTarget (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (F : Profile)
    (hFinite : (Function.support F).Finite)
    (hF : smoothList F (Ioo 0 (P.realize hχ hz).B)) :
    let D := P.realize hχ hz
    ∃ f : ModeIndex → ℝ → ℝ, (Function.support f).Finite ∧
      (∀ j, ContDiff ℝ ∞ (f j)) ∧ (∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) ∧
      ∀ j r, r ∈ Icc 0 P.rim → f j r = F j (D.affine r) := by
  intro D
  classical
  let f (j : ModeIndex) : ℝ → ℝ :=
    (Icc 0 P.rim).indicator (fun r => F j (D.affine r))
  obtain ⟨⟨_,_,hInside,hSupp⟩,hSmooth,_⟩ := hF
  have hSupp' (j : ModeIndex) : tsupport (F j) ⊆ Ioo 0 D.B := (hSupp j).trans hInside
  have hCoeff (r : ℝ) (hr : r ∈ Icc 0 P.rim) :
      ContDiffAt ℝ ∞ (fun s => D.k (0,s)) r := by
    have hNear := (P.open_u.prod P.open_s).mem_nhds
      (show (0,r) ∈ P.U ×ˢ P.S from ⟨P.zero_u,P.arc hr⟩)
    have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
    exact (P.fields.smooth.1.contDiffAt hNear).comp r hLine
  have hAff (r : ℝ) (hr : r ∈ Icc 0 P.rim) : ContDiffAt ℝ ∞ D.affine r :=
    (lowCut_integral_smooth P.rim_pos hCoeff r hr).1
  have hOutside (j : ModeIndex) (r : ℝ) (hr : r ∉ Ioo 0 P.rim) : f j =ᶠ[𝓝 r] 0 := by
    by_cases hc : r ∈ Icc 0 P.rim
    · have hEndpoint : D.affine r ∉ Ioo 0 D.B := by
        rcases hc.1.eq_or_lt with h | h
        · rw [← h,D.ends.1]
          exact fun hx => (lt_irrefl _ hx.1)
        · have hend : r = P.rim := hc.2.antisymm (le_of_not_gt (fun hlt => hr ⟨h,hlt⟩))
          change r = D.rim at hend
          rw [hend,D.ends.2.1]
          exact fun hx => (lt_irrefl _ hx.2)
      have hZero : F j =ᶠ[𝓝 (D.affine r)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hm => hEndpoint (hSupp' j hm))
      exact (hZero.comp_tendsto (hAff r hc).continuousAt.tendsto).mono fun s hs => by
        change F j (D.affine s) = 0 at hs
        simp [f,indicator_apply,hs]
    · exact (isClosed_Icc.isOpen_compl.eventually_mem hc).mono fun s hs => indicator_of_notMem hs _
  refine ⟨f,hFinite.subset ?_,?_,?_,fun j r hr => indicator_of_mem hr _⟩
  · intro j hj hZero
    apply hj
    funext r
    simp [f,hZero]
  · intro j
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r ∈ Ioo 0 P.rim
    · have hAgree : f j =ᶠ[𝓝 r] fun s => F j (D.affine s) :=
        (isOpen_Ioo.eventually_mem hr).mono fun _ hs => indicator_of_mem (Ioo_subset_Icc_self hs) _
      exact (((contDiff_infty.mpr (hSmooth j)).contDiffAt).comp r
        (hAff r (Ioo_subset_Icc_self hr))).congr_of_eventuallyEq hAgree
    · exact contDiffAt_const.congr_of_eventuallyEq (hOutside j r hr)
  · intro j r hr
    by_contra hout
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hOutside j r hout)) hr

/-- A smooth target supported at positive radius lifts to a spacetime field
constant in the first coordinate, with a regular first radial factor. -/
theorem seedMaster_arealTargetLift {R : ℝ} (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo 0 R) :
    let T (p : QuotientPoint) := f p.2
    ContDiff ℝ 2 T ∧ (∀ p : QuotientPoint, p.2 = 0 → T =ᶠ[𝓝 p] 0) ∧
      (∀ p, radialSliceDeriv T p = deriv f p.2 ∧ angularSliceDeriv T p = 0) ∧
      ∃ T₀ : QuotientPoint → ℝ, (∀ p, p.2 = 0 → ContDiffAt ℝ 1 T₀ p) ∧
        ∀ p, 0 < p.2 → T p = p.2 * T₀ p := by
  intro T
  have hZero : f =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => (lt_irrefl _ (hs h).1)
  have hVertex (p : QuotientPoint) (hp : p.2 = 0) : T =ᶠ[𝓝 p] 0 := by
    have hSnd : Tendsto (Prod.snd : QuotientPoint → ℝ) (𝓝 p) (𝓝 0) := by
      simpa only [hp] using (continuous_snd.continuousAt (x := p)).tendsto
    exact hZero.comp_tendsto hSnd
  refine ⟨(hf.comp contDiff_snd).of_le (by simp),hVertex,?_,fun p => T p / p.2,?_,?_⟩
  · intro p
    exact ⟨rfl,deriv_const p.1 (f p.2)⟩
  · intro p hp
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact (hVertex p hp).mono fun q hq => by
      change T q = 0 at hq
      simp [hq]
  · intro p hp
    rw [mul_comm p.2,div_mul_cancel₀ _ hp.ne']

end QG.Scalar.Measurements.Stations
