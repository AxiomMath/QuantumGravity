import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedPath
import QG.Scalar.Measurements.Stations.Waves.StationWaveForcedNorm
import QG.Scalar.Measurements.Stations.Waves.StationWaveRadialPair

/-! Signed source comparison on one scalar harmonic of the larger ball. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Forcing the two real fields and testing their cut Wronskian
gives one complex advanced response with the full angular gain. -/
theorem stationWaveResponse {B : ℝ} (hB : 1 ≤ B) :
    ∃ D > (0:ℝ), ∀ {a l b : ℝ}, a < l → l < b →
      ∀ {u v : ℝ × ℝ → ℝ}, StationWaveControl b a B 0 u v →
      ∀ {χ : ℝ × ℝ → ℝ}, StationWaveWindow a l b χ →
      ∀ {w : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ w → (∀ s, (s,(0:ℝ)) ∉ tsupport w) →
      ∀ {F : ℝ → Lp ℂ 2 (volume : Measure ℝ)}, Continuous F →
        (∀ s, ⇑(F s) =ᵐ[volume] fun x => w (s,x)) →
      ∀ {m : ModeIndex} {Y Z : ℝ × ℝ → ℝ},
        StationWaveAdvancedField a b (stationWavePotential id u v m) Y
          (stationWaveLoad χ (Complex.re ∘ w)) →
        StationWaveAdvancedField a b (stationWavePotential id u v m) Z
          (stationWaveLoad χ (Complex.im ∘ w)) →
      ∃ U : ℝ → Lp ℂ 2 (volume : Measure ℝ), ContinuousOn U (Icc a l) ∧
        (1+(m.degree:ℝ))^2 * (∫ s in a..l, ‖U s‖^2) ≤ D^2 * (∫ s in a..l, ‖F s‖^2) ∧
        stationWaveAdvancedForm a b Y Z = ∫ s in a..l, (⟪U s,F s⟫_ℂ).im := by
  obtain ⟨D,hD,hBound⟩ := stationWaveForcedNorm hB
  refine ⟨D,hD,?_⟩
  intro a l b ha hl u v hBox χ hχ w hw hZero F hF hRep m Y Z hY hZ
  let f := stationWaveLoad χ (Complex.re ∘ w)
  let g := stationWaveLoad χ (Complex.im ∘ w)
  obtain ⟨hf,_,hs⟩ := hχ.load (Complex.reCLM.contDiff.comp hw)
    (fun s h => hZero s (tsupport_comp_subset Complex.zero_re _ h))
  obtain ⟨hg,_,ht⟩ := hχ.load (Complex.imCLM.contDiff.comp hw)
    (fun s h => hZero s (tsupport_comp_subset Complex.zero_im _ h))
  have hSupp (p : ℝ × ℝ) (hp : p ∈ tsupport f ∪ tsupport g) :
      a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1+p.2 < b := hp.elim (hs p) (ht p)
  obtain ⟨U,hU,hu,hNorm⟩ := stationWaveAdvancedPath ha hl hY hZ hχ.smooth.continuous
    hχ.compact hχ.bound hχ.support
  have hPair (s : ℝ) (hs : s ∈ Icc a l) :
      (⟪U s,F s⟫_ℂ).im = (∫ x in (0:ℝ)..(b-a), Y (s,x) * g (s,x) - Z (s,x) * f (s,x)) ∧
        (∫ x in (0:ℝ)..(b-a), (f (s,x))^2) ≤ ‖F s‖^2 ∧
        (∫ x in (0:ℝ)..(b-a), (g (s,x))^2) ≤ ‖F s‖^2 := by
    refine stationWaveRadialPair (sub_pos.mpr (ha.trans hl))
      (fun x => Y (s,x)) (fun x => Z (s,x)) (fun x => χ (s,x)) (fun x => hχ.bound (s,x))
      ?_ (fun x => w (s,x)) (hχ.smooth.continuous.comp (continuous_const.prodMk continuous_id))
      (hw.continuous.comp (continuous_const.prodMk continuous_id)) (hu s) (hRep s)
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      (hχ.support (s,x) h).2.2.not_ge (by dsimp; linarith only [hs.1,hx])
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  refine ⟨U,hU.continuousOn,hBound ha hl hBox hY hZ hf₁ hg₁ (fun p hp => (hSupp p hp).2.1)
    hU hF hNorm (fun s hs => (hPair s hs).2),?_⟩
  rw [stationWaveAdvancedFlux ha hl hY hZ hf₁ hg₁ hSupp]
  exact intervalIntegral.integral_congr fun s hs =>
    (hPair s (by rwa [uIcc_of_le ha.le] at hs)).1.symm

end QG.Scalar.Measurements.Stations
