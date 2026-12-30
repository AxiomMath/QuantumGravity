import QG.Scalar.Measurements.Stations.Rays.StationCollarForm
import QG.Scalar.Measurements.Stations.Rays.StationCutConstantRim
import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace

/-! Compact tests for the outer cut from two plateau cuts with matching rims. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private smoothCutRegular from QG.Scalar.Measurements.Stations.Rays.StationCutCompact
open private compactCut_regular from QG.Scalar.Measurements.Stations.Rays.StationCutWeak

private theorem stationCollarModeZero (m : ℕ) : stationCutMode 1 m 0 0 = 0 := by
  have hZero : StationCutRegular 1 0 0 :=
    smoothCutRegular contDiff_zero_fun contDiff_zero_fun rfl
  simpa only [Pi.zero_apply, sub_zero, sub_self] using
    stationCutMode_sub zero_lt_one m hZero hZero hZero (fun _ _ => by simp)

theorem stationCollarGlue {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ y ≥ (3:ℝ)/4, w y = 1)
    {m n : ℕ} {X : StationCutMode b} {Y : StationCutMode 1}
    (hX : StationCutPlateau b n X) (hY : StationCutPlateau 1 m Y)
    (he : stationCutRim b X = stationCutRim 1 Y) :
    ∃ f p g q F P : ℝ → ℝ, StationCutRegular b f p ∧ StationCutRegular 1 g q ∧
      stationCutMode b n f p = X ∧ stationCutMode 1 m g q = Y ∧
      StationCutRegular (b+d) F P ∧ StationCutTest (b+d) n (stationCutMode (b+d) n F P) ∧
      (∀ x ∈ Ioo 0 b, F x = f x ∧ P x = p x) ∧
      (∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = w y * g y ∧
        P (b+d*(1-y)) = d⁻¹ * w y * q y) ∧
      (Y = 0 → g = 0 ∧ q = 0) := by
  obtain ⟨f, p, hf, hp, hfLow, hfRim, hRepX⟩ := hX
  obtain ⟨g, q, hg, hq, hgLow, hgRim, hRepY, hgZero⟩ :
      ∃ g q : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ q ∧
        (∃ ε > (0:ℝ), ∀ y < ε, g y = 0 ∧ q y = 0) ∧
        (∃ ε > (0:ℝ), ∀ y > 1-ε, g y = stationCutRim 1 Y ∧ q y = 0) ∧
        stationCutMode 1 m g q = Y ∧ (Y = 0 → g = 0 ∧ q = 0) := by
    by_cases hYZero : Y = 0
    · refine ⟨0, 0, contDiff_zero_fun, contDiff_zero_fun, ⟨1, zero_lt_one, fun _ _ => ⟨rfl, rfl⟩⟩,
        ⟨1, zero_lt_one, fun _ _ => ?_⟩, (stationCollarModeZero m).trans hYZero.symm,
        fun _ => ⟨rfl, rfl⟩⟩
      simp [hYZero]
    · obtain ⟨g, q, hg, hq, hgLow, hgRim, hRepY⟩ := hY
      exact ⟨g, q, hg, hq, hgLow, hgRim, hRepY, fun h => (hYZero h).elim⟩
  have hR :
      ∃ t : ℝ, (∃ ε > (0:ℝ), ∀ x > b-ε, f x = t ∧ p x = 0) ∧
        ∃ ε > (0:ℝ), ∀ y > 1-ε, g y = t ∧ q y = 0 := by
    refine ⟨stationCutRim b X, hfRim, ?_⟩
    simpa only [he] using hgRim
  obtain ⟨F, P, hF, hP, hFCompact, hPCompact, hFSupport, hPSupport, hInner, hOuter⟩ :=
    stationCollarCompact hb hd hw hw₁ hf hp hg hq hfLow hgLow hR
  obtain ⟨εf, hεf, hLowF⟩ := hfLow
  obtain ⟨εg, hεg, hLowG⟩ := hgLow
  exact ⟨f, p, g, q, F, P,
    smoothCutRegular hf hp (hLowF 0 hεf).1,
    smoothCutRegular hg hq (hLowG 0 hεg).1,
    hRepX, hRepY, compactCut_regular hF hP hFSupport,
    ⟨F, P, hF, hP, hFCompact, hPCompact, hFSupport, hPSupport, rfl⟩, hInner, hOuter, hgZero⟩

end QG.Scalar.Measurements.Stations
