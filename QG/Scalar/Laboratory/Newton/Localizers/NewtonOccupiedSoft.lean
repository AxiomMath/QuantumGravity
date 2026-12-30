import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

/-! Joint deletion of the two occupied actions on the displaced column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (occupiedProjection)
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

set_option autoImplicit false

/-- A single comparison outside the occupied carrier is fixed by both
actions. The product of their inverses pays twice the comparison error. -/
theorem newton_occupied_soft (c : Constants) (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (A B : Unitary completedHilbert completedHilbert)
    (ha : let P := occupiedProjection c W start; ∀ u, A u - u = P (A (P u) - P u))
    (hb : let P := occupiedProjection c W start; ∀ u, B u - u = P (B (P u) - P u))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v z : completedHilbert.E}, Graph ((completedSectors.fock c.hbar).energy.power 16) v z →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        ‖A.symm (B.symm u) - u‖ ≤ 2 * (L^10)⁻¹ * ‖z‖ := by
  obtain ⟨r, hr, hCarrier⟩ := Fields.newton_carrier_bands (c := c) completedSectors W start hP hCompact
  refine ⟨r, hr, ?_⟩
  filter_upwards [hCarrier] with L hCarrierL
  intro p hp f hE hClose hf hfw h₁₇ v z hz u
  obtain ⟨y, hy, hSupport⟩ := hCarrierL p hp hE hClose hf hfw h₁₇ hz
  let C := occupiedProjection c W start
  have hZero : C y = 0 := by
    apply wave_extensionality (base c).F
    intro n
    have hWaveZero : completedSectors.wave n (0 : completedHilbert.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using
        completedSectors.wave_smul n (0 : ℂ) (0 : completedHilbert.E)
    filter_upwards [occupiedProjection_wave c W start n y, hSupport n, hWaveZero]
      with k hWave hk hZeroWave
    change (base c).F.wave n (occupiedProjection c W start y) k =
      completedSectors.wave n (0 : completedHilbert.E) k
    rw [hWave, hZeroWave]
    change _ = (0 : Spins n → ℂ)
    by_cases hOn : Canonical.CellRegion.carrier c W start k
    · rw [ite_eq_left hOn]
      change completedSectors.wave n y k = 0
      by_contra hn
      exact (hk hn).2.1 hOn
    · rw [ite_eq_right hOn]
  have hFixed (V : Unitary completedHilbert completedHilbert)
      (hV : ∀ w, V w - w = C (V (C w) - C w)) : V.symm y = y := by
    have hVy : V y = y := sub_eq_zero.mp (by rw [hV, hZero, map_zero, sub_zero, map_zero])
    exact V.symm_apply_eq.mpr hVy.symm
  let U := B.symm.trans A.symm
  have hUy : U y = y := by
    change A.symm (B.symm y) = y
    rw [hFixed B hb, hFixed A ha]
  change ‖U u - u‖ ≤ 2 * (L^10)⁻¹ * ‖z‖
  calc
    _ ≤ ‖U u - y‖ + ‖y - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖U (u - y)‖ + ‖u - y‖ := by rw [map_sub, hUy, norm_sub_rev y u]
    _ = 2 * ‖u - y‖ := by rw [U.norm_map, two_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hy (by norm_num)

end QG.Scalar.Laboratory
