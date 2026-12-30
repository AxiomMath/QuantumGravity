import QG.Scalar.Fields.Newton.Spin.NewtonWickColumns
import QG.Scalar.Fields.Newton.Activation.NewtonGramDyad
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule

/-! The six raw columns at the selected physical radii of a compact opening. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀)

/-- The fitted Taylor and Gram values are computed before the incident
vector is chosen. Both copies use the same shell dilation. -/
def newtonDyadWick (a : ℝ) (b ℓ : ℕ → ℝ) (f : Amp) (L : ℝ) (i : ℕ) : ℝ → ℝ × ℝ × ℝ :=
  newtonWickValues c a b ℓ (d.windows.stage (scale i)) (newtonShellLabel f L (scale i))

set_option maxHeartbeats 1300000 in
/-- On the selected trial the count and energy cuts and all six column
estimates hold uniformly. Only the scalar Taylor margin is tested here. -/
theorem newton_wick_dyad (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      let e := normAmp (toEnergy c f)^2
      ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
        let w := newtonDyadWick d a b ℓ f L i
        (newtonGramValue d A f L i ≠ 0 → ∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ (P.b₀*a^3)/2) →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          NewtonDyadColumns d P f L i w (S.scaling L (S.displacement (L • f) v)) N := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨b₁,hb₁,B,hB,ρ,hρ,hRange⟩ := newton_energy_range hQ hCompact
  have hR : 0 < 4*(c.mass*a)/b₁ := by positivity
  have hT : 1 ≤ max 1 (4*B/(c.mass*a)) := le_max_left _ _
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [newton_wick_columns S hFree ha b ℓ hR hT hb₁, eventually_gt_atTop (0:ℝ),
    near_dyad_tail (B := B) hb₁ (mul_pos hm ha) (hScale.eventually hCost)] with L hWick hL hTail
  intro p hp f hE hClose hf hfW h₁₇ e i hNear w hMargin v N hv hi hActive
  obtain ⟨hPaid,hHi⟩ := hTail e (hRange p hp hE hClose) i hNear
  have he := (hRange p hp hE hClose).1
  have hLo : L ≤ 4*(c.mass*a)/b₁ * scale i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₁]
    exact (mul_le_mul_of_nonneg_left he hL.le).trans (by linarith only [hNear.1])
  have hMass := left_ne_zero_of_mul (show movingOrderedWaitTaylorMassProfile c a (L/scale i*e) *
    newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L ≠ 0 from hActive)
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
  have hr := (P.words j).onset_le.trans (P.onset i hi).choose_spec
  refine ⟨hMargin hActive,?_⟩
  rw [high_trial_inner P]
  exact hWick hf hfW hE h₁₇ he j (P.start.trans j.property) (P.lower j j.property)
    (P.upper j j.property) (P.widths j j.property) hr hLo
    (hHi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)) hPaid hMass hv

end QG.Scalar.Fields
