import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.Stations.Optics.SignedIncoming

/-! The entire marked incoming arc stays in the original date and radius box. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b τ : ℝ}

theorem SeedBox.stationOpticalArc {u : Param} {hχ : Completion χ}
    (B : SeedBox e hχ b τ u) {θ : Param} (hθ : θ ∈ B.V) :
    let D := B.D θ
    ∀ r ∈ Icc 0 D.rim, D.q (0,r) ∈ Icc 0 (2*b) ×ˢ Icc 0 b := by
  have hTrack := B.tracks θ hθ
  obtain ⟨P,hs,hD,hFollow⟩ := hTrack.chart
  obtain ⟨hb,hWide,d,hd,hSpan⟩ := B.spans
  have hDateEnd : 2*b ∈ Ioo (-B.tube.ε) B.tube.ε :=
    ⟨by linarith, hWide⟩
  obtain ⟨hEndMem,hEnd,_⟩ := hFollow (2*b) hDateEnd
  have hEndNeg : B.tube.σ ((θ,b),2*b) < 0 :=
    (hSpan θ hθ).1.trans (neg_lt_zero.mpr hd)
  have hRimMem : P.rim ∈ P.S := P.arc ⟨P.rim_pos.le,le_rfl⟩
  have hZeroMem : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hRadius : StrictMonoOn (fun r => (P.q (0,r)).2) P.S := by
    apply strictMonoOn_of_deriv_pos P.convex_s
    · exact P.smooth.snd.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨P.zero_u,hr⟩)
    intro r hr
    obtain ⟨hv,d,hd,hray⟩ := P.ray (0,r) ⟨P.zero_u,interior_subset hr⟩
    rw [(hray.hasFDerivAt.snd.hasDerivAt).deriv]
    simpa using (mul_pos hv hd)
  dsimp only
  rw [← hD]
  intro r hr
  change r ∈ Icc 0 P.rim at hr
  change P.q (0,r) ∈ Icc 0 (2*b) ×ˢ Icc 0 b
  have hrMem : r ∈ P.S := P.arc hr
  have hDate := (IncomingTube.date_strictAnti P).antitoneOn
  have hDateLo := hDate hrMem hRimMem hr.2
  have hDateHi := hDate hEndMem hrMem (hEndNeg.le.trans hr.1)
  have hRadiusLo := hRadius.monotoneOn hZeroMem hrMem hr.1
  have hRadiusHi := hRadius.monotoneOn hrMem hRimMem hr.2
  simp only [P.equator,hEnd,P.tip] at hDateLo hDateHi hRadiusLo hRadiusHi
  exact ⟨⟨hDateLo,hDateHi⟩,⟨hRadiusLo,hRadiusHi⟩⟩

end QG.Scalar.Measurements.Stations
