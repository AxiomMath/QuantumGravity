import QG.Scalar.Fields.Newton.Activation.NewtonGramDyad
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

/-! The measured Gram dyad on the small fitted joint band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical Canonical.RadialDelay Fields
open Canonical.CellRegion (scale)
open private gram_band_power from QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- The joint incident band bounds the free marginal graph needed by the
measured dyad estimate, with the same fitted column and row value. -/
theorem newton_measured_band (P : EinsteinStages A b ℓ C₀) (hP : P.controls)
    (hC : 0 < C₀) (hb : Tendsto b atTop atTop)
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
        ∀ {v : x.H.E}, (S.jointEnergy c.hbar 1).P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
          let u := S.scaling L (S.displacement (L • f) v)
          ∀ w : ℝ → ℝ × ℝ × ℝ, NewtonDyadColumns d P f L i w u (L^(31/256:ℝ)) →
            ‖P.rows d i u - (L * newtonDyadValue d P f L i w) • u‖ ≤ L^(1/8:ℝ) := by
  obtain ⟨ρ, hρ, hRows⟩ := newton_gram_dyad d P hP hC hb S hFree hQ hCompact
  have hp₀ : 0 ≤ (16 : ℝ) := by norm_num
  have hPower := gram_band_power (S.joint_nonnegative c.quantum zero_le_one)
    (p := 16) (q := 31/256) hp₀ (by norm_num)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hRows, hPower, eventually_gt_atTop (0 : ℝ)] with L hRowsL hPowerL hL
  intro p hp f hE hClose hf hfw h₁₇ h₂ e i hNear v hv hNorm u w hColumns
  obtain ⟨y, hy, hyNorm⟩ := hPowerL hv hNorm
  obtain ⟨q, hq, hqNorm⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum hp₀ hy).2
  have hFreeGraph : (S.fock c.hbar).energy.graphBound 16 v (L^(31/256:ℝ)) :=
    ⟨q, hq, hqNorm.trans hyNorm⟩
  calc
    _ ≤ L^(1/256:ℝ) * L^(31/256:ℝ) :=
      hRowsL p hp hE hClose hf hfw h₁₇ h₂ i hNear hFreeGraph w hColumns
    _ = L^(1/8:ℝ) := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Laboratory
