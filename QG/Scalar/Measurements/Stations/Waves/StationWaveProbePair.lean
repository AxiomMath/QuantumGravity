import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex

/-! Real probe pairings against the two quadratures of the loaded input. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Both components of the complex pairing with a real cutoff probe
are the physical pairings with the corresponding loaded quadratures. -/
theorem stationWaveProbePair {a l b s : ℝ} (ha : a < l) (hl : l < b) (hs : s ∈ Icc a l)
    {χ : ℝ × ℝ → ℝ} (hχ : StationWaveWindow a l b χ) (W : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℂ)
    {U : Lp ℝ 2 (volume : Measure ℝ)} {F : Lp ℂ 2 (volume : Measure ℝ)}
    (hU : ⇑U =ᵐ[volume] fun x => stationWaveLoad χ W (s,x))
    (hF : ⇑F =ᵐ[volume] fun x => w (s,x)) :
    (⟪stationWaveComplex U,F⟫_ℂ).re =
      (∫ x in (0:ℝ)..(b-a), W (s,x) * stationWaveLoad χ (Complex.re ∘ w) (s,x)) ∧
    (⟪stationWaveComplex U,F⟫_ℂ).im =
      (∫ x in (0:ℝ)..(b-a), W (s,x) * stationWaveLoad χ (Complex.im ∘ w) (s,x)) := by
  let q (x : ℝ) := (stationWaveLoad χ W (s,x) : ℂ) * w (s,x)
  have hPair : (fun x : ℝ => ⟪stationWaveComplex U x,F x⟫_ℂ) =ᵐ[volume] q := by
    filter_upwards [stationWaveComplex_apply U, hU, hF] with x hComplex hUx hFx
    rw [hComplex, hUx, hFx, RCLike.inner_apply', Complex.conj_ofReal]
  have hInt : Integrable q volume := (L2.integrable_inner (𝕜 := ℂ) (stationWaveComplex U) F).congr hPair
  have hOff (x : ℝ) (hx : x ∉ Ioc (0:ℝ) (b-a)) : q x = 0 := by
    by_cases hx₀ : 0 < x
    · have hxB : b-a < x := lt_of_not_ge fun h => hx ⟨hx₀, h⟩
      have hZero : χ (s,x) = 0 := image_eq_zero_of_notMem_tsupport fun hp => by
        have hCone := (hχ.support (s,x) hp).2.2
        dsimp at hCone
        linarith only [hxB, hs.1, hCone]
      simp [q, stationWaveLoad, hZero]
    · simp [q, stationWaveLoad, hx₀]
  have hCut : ⟪stationWaveComplex U,F⟫_ℂ = ∫ x in Ioc (0:ℝ) (b-a), q x := by
    rw [L2.inner_def, integral_congr_ae hPair, setIntegral_eq_integral_of_forall_compl_eq_zero hOff]
  have hComponent (L : ℂ →L[ℝ] ℝ) :
      L ⟪stationWaveComplex U,F⟫_ℂ =
        ∫ x in (0:ℝ)..(b-a), W (s,x) * stationWaveLoad χ (L ∘ w) (s,x) := by
    rw [hCut, ← L.integral_comp_comm hInt.integrableOn,
      intervalIntegral.integral_of_le (sub_nonneg.mpr (ha.trans hl).le)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [q, stationWaveLoad, ite_eq_left hx.1, Function.comp_apply]
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
    ring
  exact ⟨hComponent Complex.reCLM, hComponent Complex.imCLM⟩

end QG.Scalar.Measurements.Stations
