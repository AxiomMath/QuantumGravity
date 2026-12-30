import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTimeJoint
import QG.Scalar.Measurements.Stations.Optics.StationLaunchCut
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSlice

/-! A single cutoff approximation controls the radial pairings for all odd modes. -/

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationLaunchSlices {b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard (2*b) (-b) u v W)
    {χ₀ : QuotientPoint → ℝ} {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g)
    (hPath : ∀ w m, m.type = .odd → ∀ s, ⇑(P.path w m s) =ᵐ[volume]
      fun x => stationWaveLoad χ₀ (W w m) (s,x))
    {Ω : Set QuotientPoint} (hΩ : ∀ a ∈ Ω, 0 < a.1 ∧ a.1 < l ∧ 0 < a.2)
    {G : QuotientPoint → ℝ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hs : stationCellShear ⁻¹' tsupport G ⊆ Ω)
    (hz : ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => G (t,x)) b = 0)
    (hχ : ∀ a ∈ stationCellShear ⁻¹' tsupport G, a.1+a.2 ≤ b → χ₀ a = 1)
    {Q : ℝ} (hQ : 0 < Q) :
    let f₀ := stationCellPhysicalSource b G
    Continuous f₀ ∧ (∀ a ∈ tsupport f₀, 0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧ a.1+a.2 ≤ b) ∧
    ∃ (f : QuotientPoint → ℝ) (U : ℝ → Lp ℝ 2 (volume : Measure ℝ)),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧ (∀ a ∈ tsupport f, a.1+a.2 < b) ∧
      ContDiff ℝ 8 U ∧ tsupport U ⊆ Ioo 0 l ∧ (∀ j ≤ 8, (∫ t : ℝ, ‖iteratedDeriv j U t‖^2) ≤ Q) ∧
      ∀ w m, m.type = .odd → (∫ s in (0:ℝ)..l, ⟪P.path w m s,U s⟫_ℝ) =
        (∫ a, f a * W w m a) - ∫ s in (0:ℝ)..l, ∫ x in (0:ℝ)..b, W w m (s,x) * f₀ (s,x) := by
  dsimp only
  have hCont : Continuous (stationCellPhysicalSource b G) :=
    (stationCellZeroTime_joint (d := 8) hG hz).2.continuous
  have hSupport : tsupport (stationCellPhysicalSource b G) ⊆
      stationCellShear ⁻¹' tsupport G ∩ {a : QuotientPoint | a.1+a.2 ≤ b} := by
    have hJet := stationCellPhysicalSource_jet (d := 9) hG hc
      (fun j hj => hz j (by omega)) 0 (by decide)
    have hOrderZero : (fun z : QuotientPoint =>
        iteratedDeriv 0 (fun t => stationCellPhysicalSource b G (t,z.2)) z.1) =
        stationCellPhysicalSource b G := by
      funext z
      rcases z with ⟨t, x⟩
      simp only [iteratedDeriv_zero]
    intro a ha
    exact hJet.2.2.1 (hOrderZero.symm ▸ ha)
  have hBase (a : QuotientPoint) (ha : a ∈ tsupport (stationCellPhysicalSource b G)) :
      0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧ a.1+a.2 ≤ b := by
    obtain ⟨hin, hface⟩ := hSupport ha
    obtain ⟨ht, ht', hx⟩ := hΩ a (hs hin)
    exact ⟨ht, ht', hx, hface⟩
  obtain ⟨f, hf, hfC, hfSub, hfFace, U, hU, hUSub, hRep, hBound⟩ :=
    stationLaunchCut hG hc hz Q hQ
  have hTime : tsupport U ⊆ Ioo 0 l := by
    intro s h
    obtain ⟨a, ha, rfl⟩ := hUSub h
    exact ⟨(hΩ a (hs ha)).1, (hΩ a (hs ha)).2.1⟩
  have hPairSupport (a : QuotientPoint)
      (ha : a ∈ tsupport f ∪ tsupport (stationCellPhysicalSource b G)) :
      0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧ a.1+a.2 ≤ b ∧ χ₀ a = 1 := by
    have hBoth : a ∈ stationCellShear ⁻¹' tsupport G ∧ a.1+a.2 ≤ b := by
      rcases ha with hf' | hf₀'
      · exact ⟨hfSub hf', (hfFace a hf').le⟩
      · exact hSupport hf₀'
    obtain ⟨ht, ht', hx⟩ := hΩ a (hs hBoth.1)
    exact ⟨ht, ht', hx, hBoth.2, hχ a hBoth.1 hBoth.2⟩
  refine ⟨hCont, hBase, f, U, hf, hfC, hfSub.trans hs, hfFace, hU, hTime, hBound, ?_⟩
  intro w m hm
  exact stationLaunchSlice hb hl (by linarith : b ≤ 2*b) hWave P hPath
    hf.continuous hCont hPairSupport hRep w hm

end QG.Scalar.Measurements.Stations
