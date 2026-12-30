import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftEnergy

/-! Energy localization of the scaled, displaced Newton colour input. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- The scaled, displaced load is concentrated in the relative energy
window of radius `ρ * (d / 1000)` for any fixed `ρ > 0`, uniformly on the stated label and graph balls. -/
theorem newton_colour_energy_width {c : Constants} {H : Hilbert} (S : Sectors H)
    {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/4 : ℝ)) →
        let d := L * normAmp (toEnergy c f)^2
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Icc (d - ρ*(d/1000)) (d + ρ*(d/1000))) u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 16
  have hb' : 0 < ρ * (b / 1000) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    carrier_rate (κ := 1) (N := 1) hb' zero_le_one hC zero_le_one] with L hL hRate
  intro f hf hfW hfEnergy he hWeight v hv d u
  obtain ⟨z, hz, hzNorm⟩ := hv
  let E := (S.fock c.hbar).energy
  let A := Icc (d - ρ*(d/1000)) (d + ρ*(d/1000))
  let δ := L * (ρ * (b / 1000))
  let g (s : ℝ) : ℂ := ((s - d : ℝ) : ℂ)^16
  have hLpos := zero_lt_one.trans_le hL
  have hδ : 0 < δ := mul_pos hLpos hb'
  have hRadius : δ ≤ ρ * (d / 1000) := by
    dsimp only [δ, d]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hLpos.le) hρ.le]
  have hA : MeasurableSet A := measurableSet_Icc
  have hg : Measurable g := ((measurable_id.sub_const _).complex_ofReal.pow_const 16)
  obtain ⟨y, hy, hyNorm⟩ := hMoment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  rw [free_center_energy c f hfEnergy] at hy
  change Graph (E.mult g) u y at hy
  have hInv : 0 ≤ (δ^16)⁻¹ := by positivity
  have hDom (s : ℝ) : ‖(1 - ind A) s‖ ≤ (δ^16)⁻¹ * ‖g s‖ := by
    by_cases hs : s ∈ A
    · rw [show (1 - ind A) s = 0 by simp [ind, hs], norm_zero]
      exact mul_nonneg hInv (norm_nonneg _)
    · have hGap : δ ≤ |s - d| := by
        by_cases hLow : d - ρ*(d/1000) ≤ s
        · have hHigh : d + ρ*(d/1000) < s := lt_of_not_ge (fun h => hs ⟨hLow, h⟩)
          have hGapRight : δ ≤ s - d := by linarith only [hHigh, hRadius]
          exact hGapRight.trans (le_abs_self _)
        · have hGapLeft : δ ≤ -(s - d) := by linarith only [lt_of_not_ge hLow, hRadius]
          exact hGapLeft.trans (neg_le_abs _)
      simp only [show (1 - ind A) s = 1 by simp [ind, hs], norm_one, g,
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        1 = (δ^16)⁻¹ * δ^16 := (inv_mul_cancel₀ (pow_ne_zero 16 hδ.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hGap 16) hInv
  have hIndicator := bbSub (X := ℝ) bbOne (indBB hA)
  obtain ⟨q, hq, hqNorm⟩ := graphOfDomination hIndicator.1 hg hy hInv (ae_of_all _ hDom)
  rw [graphUnique hq (graphBounded E hIndicator u), boundedSub E bbOne (indBB hA),
    boundedOne, boundedInd E hA] at hqNorm
  have hBudget := hRate _ (Real.sqrt_nonneg _) hWeight ‖z‖ (norm_nonneg _)
  rw [one_mul] at hBudget
  change ‖u - E.P A u‖ ≤ _
  calc
    _ ≤ (δ^16)⁻¹ * ‖y‖ := hqNorm
    _ ≤ (L^10)⁻¹ * ‖z‖ := (mul_le_mul_of_nonneg_left hyNorm hInv).trans hBudget
    _ ≤ (L^10)⁻¹ * L^2 := by
      refine mul_le_mul_of_nonneg_left (hzNorm.trans ?_) (by positivity)
      rw [← Real.rpow_natCast L 2]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^8)⁻¹ := by field_simp

/-- The scaled, displaced load is concentrated in the relative energy
window of radius `d / 1000`, uniformly on the stated label and graph balls. -/
theorem newton_colour_load_energy {c : Constants} {H : Hilbert} (S : Sectors H)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/4 : ℝ)) →
        let d := L * normAmp (toEnergy c f)^2
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Icc (d - d/1000) (d + d/1000)) u‖ ≤ (L^8)⁻¹ := by
  simpa only [one_mul] using newton_colour_energy_width (c := c) S hb zero_lt_one

end QG.Scalar.Laboratory
