import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingKernelStrip
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingJets
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRates
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSigned

/-! A signed flow chart with the physical rates and propagation bounds of the grazing phase. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs
open scoped Classical Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants}

theorem pilotGrazingChart (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d A δ cap A₁ : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ 4*τ < F.time/δ ∧
      0 < cap ∧ 0 ≤ A₁ ∧ ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
        (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      let z := fun β => energyData c (seedLabel c χ β)
      ∃ O : Set Param, IsOpen O ∧ closedBall center B.r ⊆ O ∧ O ⊆ B.V ∧
        (∀ β ∈ O, 0 < β.1) ∧ F.KernelDomain z O δ τ ∧
        (∀ m, ContDiffOn ℝ 1 (fun q : Param × ℝ => coordinates m (F.flow (z q.1) q.2))
          (O ×ˢ Ioo (-τ) τ)) ∧
        (∀ p ∈ O, ∀ i ∈ Icc 0 (τ/2), ∀ j ∈ Icc 0 (τ/2), ∀ w, SmoothEnergy w →
          SmoothEnergy (energyFlight F (z p) i j w) ∧
          normAmp (energyFlight F (z p) i j w) ≤ A * normAmp w ∧
          xNorm 1 (energyFlight F (z p) i j w) ≤ A₁ * xNorm 1 w) ∧
        ∃ B₀ ≥ (0:ℝ), ∃ V ≥ (0:ℝ), ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
          ∃ Yₐ : SolvedDirection F z O τ a, ∃ Yᵦ : SolvedDirection F z O τ b,
          ∃ Yₐᵦ : Param × ℝ → Amp,
            (∀ p ∈ O, ∀ q ∈ Ioo (-τ) τ, HasDerivAt
              (fun h : ℝ => coordinates 2 (Yₐ.value (p + h • b, q))) (coordinates 2 (Yₐᵦ (p, q))) 0) ∧
            ∀ p ∈ O, ∀ q ∈ Icc 0 (τ/2), ∀ w, SmoothEnergy w →
              let Y := F.flow (z p) q
              let g := gradientRate F Y (Yₐ.value (p,q)) w
              let g₂ := gradientSecondRate F Y (Yᵦ.value (p,q)) (Yₐ.value (p,q)) (Yₐᵦ (p,q)) w
              let vel := vectorField (gradientRate F Y (Yᵦ.value (p,q)) w)
              SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B₀ * normAmp w ∧
              normAmp g₂ ≤ 2 * B₀ * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w := by
  obtain ⟨r, hr, _, hRates⟩ := pilotGrazingRates F
  obtain ⟨r', hr', hSigned⟩ := pilotGrazingSigned F
  let R := min r r'
  let T := max (2*τ) (F.time/R)
  have hR : 0 < R := lt_min hr hr'
  have hTwoTime : 2*τ ≤ T := le_max_left _ _
  have hT : 0 < T := (mul_pos zero_lt_two hτ).trans_le hTwoTime
  obtain ⟨d, A, δ, cap, W, hδ, hLong, hcap, hKernel⟩ := pilotGrazingKernelStrip F hT
  have hδR : δ < R := by
    by_contra! h
    have hCmp := div_le_div_of_nonneg_left F.sizes.2.1.le hR h
    have hBound : F.time/δ ≤ T := hCmp.trans (le_max_right _ _)
    linarith
  have hδr : δ < r := hδR.trans_le (min_le_left _ _)
  have hδr' : δ < r' := hδR.trans_le (min_le_right _ _)
  have hShort : 4*τ < F.time/δ := by linarith
  have hFlowTime : T ≤ F.time/δ := by linarith
  obtain ⟨A₁,hA₁,hFlight⟩ := hSigned (T := T) (J := τ) W hδ hτ hLong
  refine ⟨d,A,δ,cap,A₁,W,hδ,hShort,hcap,hA₁,?_⟩
  intro x e χ hχ b center B hSize z
  obtain ⟨U,hU,hCover,hInside,hPos,hDomain,hSmooth⟩ := hKernel B hSize
  let Y (q : Param × ℝ) := F.flow (z q.1) q.2
  have hτT : τ ≤ T := by linarith
  have hWide : Ioo (-(2*τ)) (2*τ) ⊆ Ioo (-T) T :=
    Ioo_subset_Ioo (neg_le_neg hTwoTime) hTwoTime
  have hOnStrip (p : Param) (hp : p ∈ U) (t : ℝ) (ht : |t| ≤ T) :
      SmoothEnergy (Y (p,t)) ∧ xNorm 6 (Y (p,t)) ≤ δ := by
    obtain ⟨hz, hEntrance, hOrbit⟩ := hDomain p hp
    exact ⟨((W.interval hδ hz hEntrance).solved.2 t (abs_le.mp (ht.trans hFlowTime))).2.1,
      hOrbit t ht⟩
  have hBase : ∀ p ∈ U ×ˢ Icc (-τ) τ, SmoothEnergy (Y p) ∧ xNorm 6 (Y p) ≤ δ :=
    fun p hp => hOnStrip p.1 hp.1 p.2 ((abs_le.mpr hp.2).trans hτT)
  obtain ⟨O,hO,hOCover,hOU,M,hM,hBaseJet,hFirst,hMixed⟩ :=
    pilotGrazingJets (Y := Y) hτ hU hCover hδr hBase
      ((hSmooth 3).mono (Set.prod_mono Subset.rfl hWide))
  have hTimeSub : Ioo (-τ) τ ⊆ Ioo (-T) T :=
    Ioo_subset_Ioo (neg_le_neg hτT) hτT
  have hCoord (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ Y) (O ×ˢ Ioo (-τ) τ) :=
    (hSmooth m).mono (Set.prod_mono hOU hTimeSub)
  have hDates : Icc 0 (τ/2) ⊆ Ioo (-τ) τ := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr hτ).trans_le ht.1, ht.2.trans_lt (half_lt_self hτ)⟩
  have hOrbitShort : F.KernelDomain z O δ τ := by
    intro p hp
    obtain ⟨hz, hEntrance, hOrbit⟩ := hDomain p (hOU hp)
    exact ⟨hz,hEntrance,fun t ht => hOrbit t (ht.trans hτT)⟩
  refine ⟨O,hO,hOCover,hOU.trans hInside,fun p hp => hPos p (hOU hp),hOrbitShort,
    fun m => (hCoord m).of_le (by simp), ?_, ?_⟩
  · intro p hp i hi j hj w hw
    obtain ⟨hz,hEntrance,hOrbit⟩ := hDomain p (hOU hp)
    apply hFlight hδr' (S := Icc 0 (τ/2)) hz hEntrance hOrbit _ _ i hi j hj w hw
    · intro s hs
      rw [abs_of_nonneg hs.1]
      linarith [hs.2]
    · intro s hs t ht
      exact abs_lt.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  · obtain ⟨B₀,hB₀,V,hV,hRate⟩ := hRates M hM
    refine ⟨B₀,hB₀,V,hV,?_⟩
    exact hRate (z := z) (O := O) (D := τ) (time := τ/2) hO hDates
      (fun p hp => (hBase p ⟨hOU hp.1, Ioo_subset_Icc_self hp.2⟩).1)
      (fun m => (hCoord m).of_le (by simp))
      (fun p hp => hBaseJet p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
      (fun p hp => hFirst p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
      (fun p hp => hMixed p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)

end QG.Scalar.Measurements.Stations
