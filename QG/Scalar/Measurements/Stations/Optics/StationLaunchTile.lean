import QG.Scalar.Measurements.Stations.Optics.StationLaunchModes
import QG.Scalar.Measurements.Stations.Optics.StationLaunchTruncate
import QG.Scalar.Measurements.Stations.Optics.StationLaunchCollar
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSeries
import QG.Scalar.Measurements.Stations.Optics.StationLaunchColumns

/-! Approximation of one physical tile in the third incident graph. -/

noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Canonical.StationPlacement
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- Launch one tile with a prescribed window covering its characteristic face. -/
theorem StationOpticalPair.launchTileOn (A : StationOpticalPair B (2*b) ε cap O Q)
    (hτ : 0 < τ) (hc : cap ≤ stationSphericalCap e hτ)
    {θ : Param} (hθ : θ ∈ closedBall p B.r) {C C₁ : ℝ}
    (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {Z : StationCellCore} {U : Set StationCellPoint} {y : ℝ}
    {n : ℕ} {F : StationCellBasis n} {I : Band}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F) U c.G b p y B.r)
    (h : Z.Analytic U) (patch : StationCellPatch b y B.r I) (hMatch : Z.optical B I Q)
    {r R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    {N : ℕ} (hN : 0 < N) {J : Cell} (hJ : J.range ⊆ I.range)
    (hMid : J.lower + J.upper = 2*J.center) (s : Bool)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    let X := Z.conformal c.G b θ
    let H := stationColumnProfile (stationOddColumn modes Y) (T.placed F s (stationCellCoord b θ J))
    StationWaveChart Z (stationCellParam c.G b (θ,0,0)) I X b (-(2*b)) (-b) r R₀ u v →
    StationWaveWard (2*b) (-b) u v W →
    StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun a => Q (θ,a)) u v W →
    StationOddReading V I (stationWaveFace b X W) → completed (B.D θ).B H →
    ∀ {l : ℝ} (hl : 0 < l), l < b →
    ∀ {d₀ d₁ : ℝ}, 0 < d₀ → d₀ < b-r → b-R₀⁻¹ < d₁ → d₁ < l →
    ∀ {χ₀ : QuotientPoint → ℝ} {g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g),
      StationWaveWindow 0 l (2*b) χ₀ →
      (∀ z : QuotientPoint, z.1 ∈ Ioo d₀ d₁ → 0 ≤ z.2 → z.1+z.2 ≤ b → χ₀ z = 1) →
      (∀ w m, m.type = .odd → ∀ t,
        ⇑(P.path w m t) =ᵐ[volume] fun x => stationWaveLoad χ₀ (W w m) (t,x)) →
      ∀ {R M δ : ℝ}, 0 < R → 0 ≤ M → 0 < δ → ∀ {D : Tangent} {K : StationWaveColumns},
        StationWaveFrame b R D → StationWaveOffTime b l M δ K → P.tests c D hl K →
        ∀ ξ > (0:ℝ), ∃ q : Amp, StationLaunchOrigin (B.D θ) J Y N q ∧
          Fields.FlightZeroMean q ∧ StationLaunchGraph c ξ q (V.f H) := by
  intro X H hChart hWave hWard hRead hComp l hl hlb d₀ d₁ hd₀ hEarly hLate hd₁
    χ₀ g P hWindow hOne hPath R M δ hR hM hδ D K hFrame hOff hTest
  have hb := B.spans.1
  have hε : b < ε := by linarith only [hb,A.lengths.2]
  obtain ⟨hMono,hd⟩ := h.wave_coordinate T.inside patch hθ
  have hX : ContinuousOn X J.range := fun t ht =>
    (hd t (Ioo_subset_Icc_self (hJ ht))).continuousAt.continuousWithinAt
  obtain ⟨_,_,Ω,ho,hIn,hΩ,hCompact⟩ :=
    A.launchCollar hτ hc hθ hMatch hWard hN hJ hX
  let Ω' : Set QuotientPoint := Ω ∩ Prod.fst ⁻¹' Ioo d₀ d₁
  have ho' : IsOpen Ω' := ho.inter (isOpen_Ioo.preimage continuous_fst)
  have hIn' (x : ℝ) (hx : x ∈ Icc (X J.lower) (X J.upper)) : (b-x,x) ∈ Ω' := by
    have hEnds := (J.ordered.1.trans J.ordered.2).le
    have hLo := hJ (left_mem_Icc.mpr hEnds)
    have hHi := hJ (right_mem_Icc.mpr hEnds)
    have hA : X I.A ≤ X J.lower := hMono.monotoneOn
      (left_mem_Icc.mpr (hLo.1.trans hLo.2).le) (Ioo_subset_Icc_self hLo) hLo.1.le
    have hB : X J.upper ≤ X I.B := hMono.monotoneOn
      (Ioo_subset_Icc_self hHi) (right_mem_Icc.mpr (hHi.1.trans hHi.2).le) hHi.2.le
    have hRadLow := hChart.layer.1.trans (hA.trans hx.1)
    have hRadHigh := hx.2.trans (hB.trans hChart.layer.2)
    refine ⟨hIn x hx, ?_⟩
    change d₀ < b-x ∧ b-x < d₁
    exact ⟨hEarly.trans_le (sub_le_sub_left hRadHigh b),
      (sub_le_sub_left hRadLow b).trans_lt hLate⟩
  have hΩ' (a : QuotientPoint) (ha : a ∈ Ω') : 0 < a.1 ∧ a.1 < l ∧ 0 < a.2 :=
    ⟨hd₀.trans ha.2.1, ha.2.2.trans hd₁, (hΩ a ha.1).2.2⟩
  obtain ⟨G,Z₀,hG,hZ,hPair⟩ :=
    T.launchModes V h patch hθ hJ hMid s hY ⟨hl,hlb⟩ hR₀ hChart hWave hRead hComp ho' hIn' hΩ'
  obtain ⟨L,hL,hColumns⟩ := A.launchColumns hθ V V₁ hV hV₁ hWard
  have hSigned := (hColumns hl (hlb.trans A.lengths.1) hWindow P hPath D).1 K hTest
  obtain ⟨E⟩ := A.incoming θ hθ (B.D θ) (B.slab θ)
  obtain ⟨S⟩ := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at S
  refine stationLaunchTruncate E hb hWave P hPath hΩ' ?_ hG ?_ hZ (V.norm H hComp).1
    hPair hl hR hM hL.le hδ hFrame hOff hSigned hTest
  · intro Z' hZ' hSupp f hf hk hs hStrict
    obtain ⟨q,hq,hMean,hReading⟩ := hCompact hZ' hSupp hf hk (hs.trans inter_subset_left) hStrict
    refine ⟨q,hq,hMean,fun w => ?_⟩
    rw [hReading w]
    refine stationLaunchSeries S hb hε A.lengths.1.le (A.incoming θ hθ)
      hWard hWave hZ' hf.continuous hk ?_ w
    exact fun a ha => ⟨(hΩ' a (hs ha)).1,(hΩ' a (hs ha)).2.2,hStrict a ha⟩
  · intro i a ha ht
    have hSupport := (hG i).2.2.1 ha
    exact hOne a hSupport.2 (hΩ' a hSupport).2.2.le ht

/-- Select the one smooth physical window before the frame and the
error tolerance. Its columns test the full closed residual. -/
theorem StationOpticalPair.launchTile (A : StationOpticalPair B (2*b) ε cap O Q)
    (hτ : 0 < τ) (hc : cap ≤ stationSphericalCap e hτ)
    {θ : Param} (hθ : θ ∈ closedBall p B.r) {C C₁ : ℝ}
    (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {Z : StationCellCore} {U : Set StationCellPoint} {y : ℝ}
    {n : ℕ} {F : StationCellBasis n} {I : Band}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F) U c.G b p y B.r)
    (h : Z.Analytic U) (patch : StationCellPatch b y B.r I) (hMatch : Z.optical B I Q)
    {r R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    {N : ℕ} (hN : 0 < N) {J : Cell} (hJ : J.range ⊆ I.range)
    (hMid : J.lower + J.upper = 2*J.center) (s : Bool)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    let X := Z.conformal c.G b θ
    let H := stationColumnProfile (stationOddColumn modes Y) (T.placed F s (stationCellCoord b θ J))
    StationWaveChart Z (stationCellParam c.G b (θ,0,0)) I X b (-(2*b)) (-b) r R₀ u v →
    StationWaveWard (2*b) (-b) u v W →
    StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun a => Q (θ,a)) u v W →
    StationOddReading V I (stationWaveFace b X W) → completed (B.D θ).B H →
    ∃ (l : ℝ) (hl : 0 < l), l < b ∧
    ∃ (χ₀ : QuotientPoint → ℝ) (g : ℝ → ℝ) (P : StationWaveProbes I X b (-b) 0 l u v g),
      StationWaveWindow 0 l (2*b) χ₀ ∧ P.trace = stationWaveFace b X W ∧
      (∀ w m, m.type = .odd → ∀ t,
        ⇑(P.path w m t) =ᵐ[volume] fun x => stationWaveLoad χ₀ (W w m) (t,x)) ∧
      ∀ {R M δ : ℝ}, 0 < R → 0 ≤ M → 0 < δ → ∀ {D : Tangent} {K : StationWaveColumns},
        StationWaveFrame b R D → StationWaveOffTime b l M δ K → P.tests c D hl K →
        ∀ ξ > (0:ℝ), ∃ q : Amp, StationLaunchOrigin (B.D θ) J Y N q ∧
          Fields.FlightZeroMean q ∧ StationLaunchGraph c ξ q (V.f H) := by
  intro X H hChart hWave hWard hRead hComp
  have hb := B.spans.1
  obtain ⟨d₀,hd₀,hEarly⟩ := exists_between (sub_pos.mpr hChart.times.2.2.2)
  have hRi : 0 < R₀⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR₀)
  obtain ⟨d₁,hLate,hd₁⟩ := exists_between (max_lt hb (sub_lt_self b hRi))
  obtain ⟨l,hdl,hlb⟩ := exists_between hd₁
  have hl : 0 < l := ((le_max_left _ _).trans_lt hLate).trans hdl
  have hRange : Icc d₀ d₁ ⊆ Ioo 0 l :=
    fun _ ha => ⟨hd₀.trans_le ha.1,ha.2.trans_lt hdl⟩
  obtain ⟨g,χ₀,P,hWindow,hOne,hFace,hPath⟩ :=
    hWave.launchWindow hb A.lengths.1 hlb isCompact_Icc hRange I X
  refine ⟨l,hl,hlb,χ₀,g,P,hWindow,hFace,hPath,?_⟩
  exact A.launchTileOn hτ hc hθ V V₁ hV hV₁ T h patch hMatch hR₀ hN hJ hMid s hY
    hChart hWave hWard hRead hComp hl hlb hd₀ hEarly ((le_max_right _ _).trans_lt hLate) hdl
    P hWindow (fun z hz => hOne z (Ioo_subset_Icc_self hz)) hPath

end QG.Scalar.Measurements.Stations
