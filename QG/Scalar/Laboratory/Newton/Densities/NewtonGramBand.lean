import QG.Scalar.Fields.Newton.Activation.NewtonGramRow
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! The selected Gram row on the small free incident band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral Fields
open Canonical.CellRegion (scale)

set_option autoImplicit false

private theorem gram_band_power {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p q : ℝ} (hp : 0 ≤ p) (hq : p / 256 < q) :
    ∀ᶠ L : ℝ in atTop, ∀ {v : H.E},
      E.P (Iic (L^(1/256 : ℝ))) v = v → ‖v‖ ≤ 1 → E.graphBound p v (L^q) := by
  have hGrowth := tendsto_rpow_atTop (sub_pos.mpr hq)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrowth.eventually_ge_atTop ((2 : ℝ)^p)]
    with L hL hRate
  intro v hv hNorm
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let r := L^(1/256 : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg hL₀.le _
  have hr₁ : 1 ≤ r := Real.one_le_rpow hL (by norm_num)
  obtain ⟨z, hz, hzN⟩ := newton_projected_power hE hp hr v
  rw [show E.P (Iic r) v = v from hv] at hz
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    (1 + r)^p * ‖v‖ ≤ (1 + r)^p := mul_le_of_le_one_right (by positivity) hNorm
    _ ≤ (2 * r)^p := Real.rpow_le_rpow (by positivity) (by linarith only [hr₁]) hp
    _ = (2 : ℝ)^p * L^(p / 256) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      dsimp only [r]
      rw [← Real.rpow_mul hL₀.le, show (1/256 : ℝ) * p = p / 256 by ring]
    _ ≤ L^(q - p / 256) * L^(p / 256) := mul_le_mul_of_nonneg_right hRate (by positivity)
    _ = L^q := by rw [← Real.rpow_add hL₀, sub_add_cancel]

/-- A unit vector in the small free band has the shifted first energy graph
with cost at most `L^(1/32)` for all sufficiently large `L`. -/
theorem newton_gram_band_first {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative) :
    ∀ᶠ L : ℝ in atTop, ∀ {v : H.E},
      E.P (Iic (L^(1/256 : ℝ))) v = v → ‖v‖ ≤ 1 → E.graphBound 1 v (L^(1/32 : ℝ)) :=
  gram_band_power hE (p := 1) (q := 1/32) zero_le_one (by norm_num)

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- On the small free incident band, the middle error gives the actual
row error with both exteriors and the dyadic scale included. -/
theorem newton_gram_band (P : EinsteinStages A b ℓ C₀)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      let e := normAmp (toEnergy c f)^2
      ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
        ∀ {v : x.H.E}, (S.fock c.hbar).energy.P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
          let u := S.scaling L (S.displacement (L • f) v)
          ∀ (t : ℝ), ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-449/512:ℝ) →
            ‖P.rows d i u - (L * newtonGramTerm d A f L i t) • u‖ ≤ L^(1/8:ℝ) := by
  obtain ⟨ρ, hρ, hRows⟩ := newton_gram_row d P S hFree hQ hCompact
  have hPower := gram_band_power (S.energyScale c.quantum).nonnegative
    (p := 16) (q := 31/256) (by norm_num) (by norm_num)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hRows, hPower, eventually_gt_atTop (0 : ℝ)] with L hRowsL hPowerL hL
  intro p hp f hE hClose hf hfw h₁₇ h₂ e i hNear v hv hNorm u t hMiddle
  have hMiddleScale : L^(-1 + 1/512 : ℝ) * L^(31/256 : ℝ) = L^(-449/512 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  calc
    _ ≤ L^(1/256 : ℝ) * L^(31/256 : ℝ) :=
      hRowsL p hp hE hClose hf hfw h₁₇ h₂ i hNear (hPowerL hv hNorm)
        (hMiddle.trans_eq hMiddleScale.symm)
    _ = L^(1/8 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Laboratory
