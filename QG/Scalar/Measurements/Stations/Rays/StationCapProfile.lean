import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import QG.Scalar.Measurements.Stations.Optics.StationOpticalAffine

/-! Smooth affine profiles pulled back to the conformal cap. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly

/-- Pull back every supported affine profile with a common positive lower support bound. -/
theorem stationCapProfile {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {Q : QuotientPoint → QuotientPoint} {X : ℝ → ℝ} {u v : QuotientPoint → ℝ}
    (hQ : ∀ x ∈ Ioo 0 b, ContDiffAt ℝ ∞ Q (b-x,x)) :
    let E := P.realize hχ hz
    StationWaveCone 0 b E.B X u v →
    (∀ s ∈ Ioo 0 E.B, X s ∈ Ioo 0 b ∧ ∃ r ∈ Ioo 0 E.rim,
      E.affine r = s ∧ Q (b-X s,X s) = (0,r)) →
    ∀ (G : Profile), smoothList G (Ioo 0 E.B) →
    ∃ (g : Profile) (d : ℝ), 0 < d ∧ (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j, ∀ x : ℝ, x < d → g j x = 0) ∧ (∀ j, g j b = 0) ∧
      (∀ j, ∀ s ∈ Ioo 0 E.B, g j (X s) = G j s) ∧ Function.support g ⊆ Function.support G := by
  classical
  intro E hc hCap G hG
  obtain ⟨⟨K, hCompact, hKIn, hSupport⟩, hSmooth, _⟩ := hG
  have hX : ContinuousOn X (Icc 0 E.B) :=
    fun s hs => (hc.smooth s hs).continuousAt.continuousWithinAt
  have hImage : X '' Ioo 0 E.B = Ioo 0 b := by
    simpa only [hc.tip, hc.rim, sub_zero] using
      hX.image_Ioo_of_strictMonoOn hc.length.le hc.coord
  let R (r : ℝ) := (Q (b-r,r)).2
  have hRead (s : ℝ) (hs : s ∈ Ioo 0 E.B) :
      R (X s) ∈ Ioo 0 E.rim ∧ E.affine (R (X s)) = s := by
    obtain ⟨_, r, hr, ha, hR⟩ := hCap s hs
    simpa only [R, hR] using And.intro hr ha
  have hRadius (r : ℝ) (hr : r ∈ Ioo 0 b) : R r ∈ P.S := by
    obtain ⟨s, hs, rfl⟩ := hImage.symm ▸ hr
    exact P.arc (Ioo_subset_Icc_self (hRead s hs).1)
  have hClockRate : ContDiffOn ℝ ∞ (fun r => E.k (0,r)) P.S :=
    P.fields.smooth.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u, hr⟩)
  have hClockDeriv (r : ℝ) (hr : r ∈ P.S) : HasDerivAt E.affine (E.k (0,r)) r :=
    (seedDiamond_integralClock P.open_s P.convex_s P.zero_u P.rim_pos P.arc
      P.fields.smooth.1 P.fields.k_pos).2.2.2 r hr
  have hClock : ContDiffOn ℝ ∞ E.affine P.S :=
    (contDiffOn_infty_iff_deriv_of_isOpen P.open_s).2
      ⟨fun r hr => (hClockDeriv r hr).differentiableAt.differentiableWithinAt,
        hClockRate.congr fun r hr => (hClockDeriv r hr).deriv⟩
  let g : Profile := fun j r => if r ∈ Ioo 0 b then G j (E.affine (R r)) else 0
  have hTrace (j : ModeIndex) (s : ℝ) (hs : s ∈ Ioo 0 E.B) : g j (X s) = G j s := by
    simp only [g, ite_eq_left (hCap s hs).1, (hRead s hs).2]
  let L := X '' K
  have hL : IsCompact L := hCompact.image_of_continuousOn (hX.mono (hKIn.trans Ioo_subset_Icc_self))
  have hLIn : L ⊆ Ioo 0 b := by
    intro r hr
    obtain ⟨s, hs, hEq⟩ := hr
    rw [← hEq]
    exact (hCap s (hKIn hs)).1
  have hZero (j : ModeIndex) (r : ℝ) (hr : r ∉ L) : g j r = 0 := by
    by_cases hr' : r ∈ Ioo 0 b
    · obtain ⟨s, hs, rfl⟩ := hImage.symm ▸ hr'
      rw [hTrace j s hs]
      exact image_eq_zero_of_notMem_tsupport (fun hs' => hr ⟨s, hSupport j hs', rfl⟩)
    · exact ite_eq_right hr'
  have hg (j : ModeIndex) : ContDiff ℝ ∞ (g j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r ∈ Ioo 0 b
    · have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => (b-s,s)) r :=
        (contDiffAt_const.sub contDiffAt_id).prodMk contDiffAt_id
      have hRSmooth : ContDiffAt ℝ ∞ R r :=
        ((hQ r hr).comp r (f := fun s : ℝ => (b-s,s)) hLine).snd
      have hAffSmooth : ContDiffAt ℝ ∞ (fun s => E.affine (R s)) r :=
        (hClock.contDiffAt (P.open_s.mem_nhds (hRadius r hr))).comp r hRSmooth
      have hProfile : ContDiff ℝ ∞ (G j) := contDiff_infty.mpr (hSmooth j)
      refine (hProfile.contDiffAt.comp r hAffSmooth).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.eventually_mem hr] with s hs
      exact ite_eq_left hs
    · have hrL : r ∉ L := fun h => hr (hLIn h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.eventually_mem hrL] with s hs
      exact hZero j s hs
  have hLTip : (0 : ℝ) ∉ L := fun h => (lt_irrefl 0) (hLIn h).1
  obtain ⟨d, hd, hBall⟩ := Metric.mem_nhds_iff.mp (hL.isClosed.isOpen_compl.mem_nhds hLTip)
  have hBelow (r : ℝ) (hr : r < d) : r ∉ L := by
    intro hrL
    have hrBall : r ∈ Metric.ball 0 d := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hLIn hrL).1] using hr
    exact hBall hrBall hrL
  refine ⟨g, d, hd, hg, fun j r hr => hZero j r (hBelow r hr),
    fun _ => ite_eq_right (fun hr : b ∈ Ioo 0 b => (lt_irrefl b) hr.2), hTrace, ?_⟩
  intro j hj hGj
  apply hj
  funext r
  simp [g, hGj]

end QG.Scalar.Measurements.Stations
