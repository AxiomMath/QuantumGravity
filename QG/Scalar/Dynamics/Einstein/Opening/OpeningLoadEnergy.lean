import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInput

/-! Newton colour load bounds for the moving energy floor. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The load remains concentrated in its relative energy window at the
moving lower threshold for the squared energy label norm. -/
theorem opening_energy_width {c : Constants} {H : Hilbert} (S : Sectors H)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/4 : ℝ)) →
        let d := L * normAmp (toEnergy c f)^2
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Icc (d - ρ*(d/1000)) (d + ρ*(d/1000))) u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 16
  have hWidth : 0 < ρ/1000 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    carrier_rate (κ := 1) (N := 1) hWidth zero_le_one hC zero_le_one]
    with L hL hRate
  intro f hf hfW hfEnergy he hWeight v hv d u
  obtain ⟨z, hz, hzNorm⟩ := hv
  let E := (S.fock c.hbar).energy
  let A := Icc (d - ρ*(d/1000)) (d + ρ*(d/1000))
  let δ := (L * (ρ/1000)) * L^(-1/100 : ℝ)
  let g (s : ℝ) : ℂ := ((s - d : ℝ) : ℂ)^16
  have hLpos := zero_lt_one.trans_le hL
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hRadius : δ ≤ ρ*(d/1000) := by
    calc
      δ = ρ*((L * L^(-1/100 : ℝ))/1000) := by dsimp only [δ]; ring
      _ ≤ ρ*(d/1000) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hLpos.le) (by norm_num)) hρ.le
  have hδInv : (δ^16)⁻¹ = ((L * (ρ/1000))^16)⁻¹ * L^(4/25 : ℝ) := by
    dsimp only [δ]
    rw [mul_pow, mul_inv_rev, mul_comm,
      ← Real.rpow_mul_natCast hLpos.le, ← Real.rpow_neg hLpos.le]
    norm_num
  have hA : MeasurableSet A := measurableSet_Icc
  have hg : Measurable g := (measurable_id.sub_const _).complex_ofReal.pow_const 16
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
  let G := (1 + C * normAmp (weightAmp (labelWeight 17) f))^16 * ‖z‖
  have hBudget := hRate _ (Real.sqrt_nonneg _) hWeight ‖z‖ (norm_nonneg _)
  rw [one_mul] at hBudget
  have hPrice : (δ^16)⁻¹ * G ≤ (L^10)⁻¹ * ‖z‖ * L^(4/25 : ℝ) := by
    rw [hδInv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg hLpos.le _)
  have hzPrice : ‖z‖ ≤ L := hzNorm.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4 : ℝ) ≤ 1))
  have hLoss : L^(4/25 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4/25 : ℝ) ≤ 1)
  change ‖u - E.P A u‖ ≤ _
  calc
    _ ≤ (δ^16)⁻¹ * ‖y‖ := hqNorm
    _ ≤ (L^10)⁻¹ * ‖z‖ * L^(4/25 : ℝ) :=
      (mul_le_mul_of_nonneg_left hyNorm hInv).trans hPrice
    _ ≤ (L^10)⁻¹ * L * L := by gcongr
    _ = (L^8)⁻¹ := by field_simp

/-- The moving-floor load bound at the standard relative width. -/
theorem opening_load_energy {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/4 : ℝ)) →
        let d := L * normAmp (toEnergy c f)^2
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Icc (d - d/1000) (d + d/1000)) u‖ ≤ (L^8)⁻¹ := by
  simpa only [one_mul] using opening_energy_width (c := c) S zero_lt_one

/-- The joint cut preserves the prescribed energy and number support
and retains the same error and dyadic tail at the moving floor. -/
theorem opening_colour_input {c : Constants} :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      let e := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      let E : Spectrum completedHilbert := (base c).F.energy
      let N : Spectrum completedHilbert := (base c).F.number
      let w := newtonColourInput c L f v
      E.P (newtonColourBand e 1) w = w ∧
        finiteCount (base c) ⌈L^4⌉₊ w ∧ ‖w‖ ≤ ‖v‖ ∧ ‖u - w‖ ≤ 2 * (L^8)⁻¹ ∧
        ∀ k : ℕ,
          ‖u - N.P (Iic ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ)) u‖ ≤
            2 * (L^8)⁻¹ * (1/4 : ℝ)^k := by
  filter_upwards [opening_load_energy (c := c) completedSectors,
    newton_colour_dyadic_count c] with L hEnergy hCount
  intro f hf hfWeights hfEnergy hLower hNorm v hv e u E N w
  have hFree := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : 0 ≤ (16 : ℝ)) hv
  have hE : ‖u - E.P (Icc (e - e/1000) (e + e/1000)) u‖ ≤ (L^8)⁻¹ :=
    hEnergy hf hfWeights hfEnergy hLower hNorm hFree
  have hDyadic := hCount hf hfWeights hNorm hv
  have hN : ‖u - N.P (Iic (⌈L^4⌉₊ : ℝ)) u‖ ≤ (L^8)⁻¹ := by
    simpa only [pow_zero, one_mul, mul_one] using hDyadic 0
  obtain ⟨_, hwCount, hwEnergy, hwNorm, hwError⟩ :=
    newton_colour_cut c (e - e/1000) (e + e/1000) ⌈L^4⌉₊ u
  have huNorm : ‖u‖ = ‖v‖ := by simp only [u, LinearIsometryEquiv.norm_map]
  simp only [w, newtonColourInput, newtonColourBand, one_mul]
  refine ⟨hwEnergy, hwCount, hwNorm.trans_eq huNorm, hwError.trans ?_, ?_⟩
  · rw [two_mul]
    exact add_le_add hE hN
  · intro k
    refine (hDyadic k).trans ?_
    rw [two_mul, add_mul]
    exact le_add_of_nonneg_left (mul_nonneg ((norm_nonneg _).trans hN) (by positivity))

end QG.Scalar.Dynamics.Einstein
