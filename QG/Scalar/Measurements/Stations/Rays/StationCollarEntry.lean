import QG.Scalar.Measurements.Stations.Rays.StationCollarForm
import QG.Scalar.Measurements.Stations.Rays.StationCollarGlue
import QG.Scalar.Measurements.Stations.Rays.StationCollarPush

/-! A compact cut extension with a uniform norm bound and the collar form identity. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCollarEntry {D : ℝ} (hD : 1 ≤ D) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1)
    (hR : ∀ y ≥ (3:ℝ)/4, w y = 1) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ}, 0 < b → b⁻¹ ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {m n : ℕ}, n ≤ m+2 →
      ∀ {X : StationCutMode b} {Y : StationCutMode 1},
      StationCutPlateau b n X → StationCutPlateau 1 m Y →
      stationCutRim b X = stationCutRim 1 Y →
      ∃ F P : ℝ → ℝ, let Z := stationCutMode (b+d) n F P
        StationCutRegular (b+d) F P ∧ StationCutTest (b+d) n Z ∧
        ‖Z‖^2 ≤ K * (‖X‖^2 + ‖Y‖^2) ∧
        (∀ u v : ℝ → ℝ, StationCutRegular (b+d) u v → StationCutRegular b u v →
          let g := fun y => w y * u (b+d*(1-y))
          let q := fun y => d * w y * v (b+d*(1-y))
          StationCutRegular 1 g q →
          (stationCutMode (b+d) n u v).form Z = (stationCutMode b n u v).form X +
            (stationCutMode 1 m g q).form Y) ∧
        (Y = 0 → (∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = 0 ∧ P (b+d*(1-y)) = 0) ∧
          StationCutRegular b F P ∧ stationCutMode b n F P = X) := by
  obtain ⟨K, hK, hPush⟩ := stationCollarPush hD hw hw₁
  refine ⟨K, hK, ?_⟩
  intro b d hb hbInv hd hdD hdInv m n hmn X Y hX hY hRim
  obtain ⟨f, p, g, q, F, P, hfp, hgq, hRepX, hRepY, hFP, hTest, hInner, hOuter, hZero⟩ :=
    stationCollarGlue hb hd hw hR hX hY hRim
  refine ⟨F, P, hFP, hTest, ?_, ?_, ?_⟩
  · rw [← hRepX, ← hRepY]
    exact hPush hb hbInv hd hdD hdInv hmn hfp hgq hFP hInner hOuter
  · intro u v huv huvInner g' q' huvOuter
    rw [← hRepX, ← hRepY]
    exact stationCollarForm hb hd m n huv huvInner huvOuter hfp hgq hFP hInner hOuter
  · intro hy
    obtain ⟨hg0, hq0⟩ := hZero hy
    have hFPInner : StationCutRegular b F P := by
      have hs : Icc 0 b ⊆ Icc 0 (b+d) :=
        Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)
      exact ⟨fun x hx => hFP.1 x (hs hx), hFP.2.1, hFP.2.2.mono hs⟩
    refine ⟨?_, hFPInner, (stationCutMode_congr hb n hFPInner hfp hInner).trans hRepX⟩
    intro y hy'
    simpa only [hg0, hq0, Pi.zero_apply, mul_zero] using hOuter y hy'

end QG.Scalar.Measurements.Stations
