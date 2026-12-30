import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierGap
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover

/-! Finite interval tests for carrier exclusion on the displaced and scaled incident
column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical.RadialDelay
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands

set_option autoImplicit false

/-- Uniformly near the compact set of energy-coordinate centres, one finite
measurable family excludes the carrier above energy `b * L`. The replacement
of each incident column satisfies every test with the smaller bound
`b * L^2 / 16`. The family is chosen before the graph vector. -/
theorem newton_global_intervals {c : Constants} {H : Hilbert}
    (S : Sectors H) (W : Windows) (Ec : ℝ) {b : ℝ} (hb : 0 < b)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
        ∃ T : Finset (Set ℝ), (∀ s ∈ T, MeasurableSet s) ∧
          (∀ {n : ℕ} {k : Shell n}, b * L ≤ energy c k →
            (∀ s ∈ T, (∑ j, s.indicator id (legEnergy c (L • k j))) ≤ b * L^2 / 8) →
              ¬ Canonical.CellRegion.carrier c W Ec k) ∧
          ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
            let u := S.scaling L (S.displacement (L • f) v)
            ∃ y : H.E, ‖u - y‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
              ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
                ∀ s ∈ T, (∑ j, s.indicator id (legEnergy c (L • k j))) ≤ b * L^2 / 16 := by
  classical
  refine newton_energy_cover c (fun p hp => (hP p hp).1) hCompact _ ?_
  intro p hp
  have hSlack : 0 < b / 32 := by positivity
  obtain ⟨μ, hμ, hAtomless, ρ, hρ, ε, hε, hSmall⟩ :=
    newton_carrier_density c (hP p hp).1 hSlack
  obtain ⟨δ, hδ, T, hMass, hCover⟩ := newton_carrier_cover μ hε
  let w (s : ↥T) (k : Space3) := s.val.indicator id (legEnergy c k)
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hw (s : ↥T) : Measurable (w s) :=
    (measurable_id.indicator (hMass s.val s.property).1).comp hLeg
  have hMass₀ : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr hMass₀.le
  have hBound (s : ↥T) (k : Space3) : |w s k| ≤ c.mass⁻¹ * (c.hbar * ‖k‖) := by
    have hFreq := mul_nonneg c.quantum.le (norm_nonneg k)
    change |s.val.indicator id (legEnergy c k)| ≤ _
    by_cases hk : legEnergy c k ∈ s.val
    · rw [indicator_of_mem hk, id_eq]
      have hLeg₀ : 0 ≤ legEnergy c k := div_nonneg hFreq hMass₀.le
      rw [abs_of_nonneg hLeg₀, legEnergy, div_eq_mul_inv, mul_comm]
    · rw [indicator_of_notMem hk, abs_zero]
      exact mul_nonneg hκ hFreq
  obtain ⟨M, hM, hCut⟩ := newton_band_intersection_finite (↥T) (c := c) S hκ 16
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [newton_carrier_gap c W Ec hb hδ, eventually_ge_atTop (1 : ℝ),
    carrier_rate hSlack hκ hM (Nat.cast_nonneg (α := ℝ) (Fintype.card (↥T)))]
    with L hGap hL hRate
  intro f hE hClose hf hfW h₁₇
  refine ⟨T, fun s hs => (hMass s hs).1, hGap T hCover, ?_⟩
  intro v z hz u
  have hz' : Graph ((S.fock c.hbar).energy.power ((16 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_ofNat] using hz
  obtain ⟨y, hy, hSupport⟩ := hCut w hw hBound hL hf hfW hz' _ hSlack
  refine ⟨y, hy.trans (hRate _ (Real.sqrt_nonneg _) h₁₇ _ (norm_nonneg _)), fun n => ?_⟩
  filter_upwards [hSupport n] with k hk
  intro hne s hs
  have hCentre := hSmall s (hMass s hs).1 (hMass s hs).2 hE hClose
  refine (hk hne ⟨s, hs⟩).2.trans ?_
  calc
    _ ≤ L^2 * (b / 32 + b / 32) :=
      mul_le_mul_of_nonneg_left (add_le_add hCentre (le_refl (b / 32))) (sq_nonneg L)
    _ = b * L^2 / 16 := by ring

end QG.Scalar.Fields
