import QG.Scalar.Fields.Newton.Spin.NewtonInstalledColumns
import QG.Scalar.Laboratory.NewtonMeasuredBand
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! The signed Gram row on the fitted joint band, after applying the
six actual Wick columns and both Taylor margins on its mass support. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Fields
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private gram_band_power from QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ}
  {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
  (P : EinsteinStages A b ℓ C₀) (S : Sectors x.H)

/-- The whole selected row, centred at its own physical scalar. All
six entries are fixed by the incident label before testing a vector. -/
def TrialPlanckBand : Prop :=
  ∀ Q : Set Amp, (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' Q) →
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      let e := normAmp (toEnergy c f)^2
      ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
        let w := newtonDyadWick d a b ℓ f L i
        ∀ {v : x.H.E}, (S.jointEnergy c.hbar 1).P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
          let u := S.scaling L (S.displacement (L • f) v)
          ‖P.rows d i u - (L * newtonDyadValue d P f L i w) • u‖ ≤ L^(1/8:ℝ)

set_option maxHeartbeats 1200000 in
theorem trialPlanckBand (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop)
    (hFree : x.F = S.fock c.hbar)
    (hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hℓ : ∀ᶠ j in atTop, 1 ≤ ℓ j)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r) :
    TrialPlanckBand d P S := by
  intro Q hQ hcompact
  obtain ⟨s,hs,hcolumns⟩ := newton_installed_columns d P S hFree hSmall hℓ hCost hQ hcompact
  obtain ⟨r,hr,htest⟩ := QG.Scalar.Laboratory.newton_measured_band d P hP hC hb S hFree hQ hcompact
  have hpower := gram_band_power (S.joint_nonnegative c.quantum zero_le_one)
    (p := 16) (q := 31/256) (by norm_num) (by norm_num)
  refine ⟨min s r,lt_min hs hr,?_⟩
  filter_upwards [hcolumns,htest,hpower] with L hcol hrow hpow
  intro p hp f hy hY hclose hf hW h₁₇ h₂ e i hi w v hv hnorm
  have hgraph := QG.Scalar.Laboratory.NewtonWeight.joint.free (c := c) (S := S)
    (by norm_num) (hpow hv hnorm)
  exact hrow p hp (amplitude_norm_of_X hy).1 (hclose.trans (min_le_right _ _))
    hf hW h₁₇ h₂ i hi hv hnorm w
    (hcol p hp hy hY (hclose.trans (min_le_left _ _)) hf hW h₁₇ i hi hgraph)

end QG.Scalar.Scattering
