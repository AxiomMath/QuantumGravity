import QG.Scalar.Fields.Newton.Activation.NewtonExteriorValue
import QG.Scalar.Fields.Newton.Activation.NewtonGramExterior
import QG.Scalar.Fields.Newton.Activation.NewtonGramPrice
import QG.Scalar.Fields.Transfers.NewtonNearOrdinary

/-! Transfer from the middle of the selected Gram word to its actual row. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}

open private newton_gram_price_active from QG.Scalar.Fields.Newton.Activation.NewtonGramPrice
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

/-- The middle of the selected row, with the fitted two polynomials. -/
def newtonGramMiddle (P : EinsteinStages A b ℓ C₀) (i : ℕ) : Op x.H :=
  trialOrderedGramDyadic x d A b ℓ (trialOrderedEinsteinTerms c) P.start P.lower P.upper
    P.widths P.words P.onset i

/-- Scalar contribution of one middle value to the fitted Hamiltonian. -/
def newtonGramTerm (A : CellRegion.Data x d.windows a m) (f : Amp) (L : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  scale i / L * newtonGramValue d A f L i ^ 2 * t

set_option maxHeartbeats 1600000 in
/-- Both measured exteriors and the correct dyadic scale are included.
The middle estimate is on the original column at nonzero exterior values. -/
theorem newton_gram_row_active (P : EinsteinStages A b ℓ C₀)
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
        ∀ {v : x.H.E} {N t : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling L (S.displacement (L • f) v)
          (newtonGramValue d A f L i ≠ 0 →
            ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-1+1/512:ℝ) * N) →
          ‖P.rows d i u - (L * newtonGramTerm d A f L i t) • u‖ ≤ L^(1/256:ℝ) * N := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨b₁,hb₁,B,hB,r,hr,hRange⟩ := newton_energy_range hQ hCompact
  have hR : 0 < 4*(c.mass*a)/b₁ := by positivity
  have hT : 0 < 4*B/(c.mass*a) := by positivity
  obtain ⟨ρ,hρ,hExt⟩ := newton_exterior_value d P S hFree hQ hCompact hR hT
  have hGram := newton_gram_price_active (H := x.H) (by positivity : 0 ≤ 2/a) hT.le
    (by positivity : 0 ≤ c.mass/4800*a^3)
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [hExt,hGram,eventually_gt_atTop (0:ℝ),
    near_dyad_tail (B := B) hb₁ (mul_pos hm ha) (eventually_ge_atTop m)]
    with L hOuter hPrice hL hTail
  intro p hp f hE hClose hf hfW h₁₇ h₂ e i hNear v N t hv u hMiddle
  have hRangeL := hRange p hp hE (hClose.trans (min_le_left _ _))
  obtain ⟨hi,hHi⟩ := hTail e hRangeL i hNear
  have hLo : L ≤ 4*(c.mass*a)/b₁ * scale i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₁]
    exact (mul_le_mul_of_nonneg_left hRangeL.1 hL.le).trans (by linarith only [hNear.1])
  obtain ⟨hE₁,hs,hCol⟩ := hOuter p hp hE (hClose.trans (min_le_right _ _)) hf hfW h₁₇ h₂
    i hi hLo hHi hNear.1
  have hT₁ : ‖newtonGramMiddle d P i‖ ≤ c.mass/4800*a^3 :=
    (trialOrderedGramDyadic_spec x d A b ℓ (trialOrderedEinsteinTerms c) P.start P.lower P.upper
      P.widths P.words P.onset i hi).2.2.2.1
  obtain ⟨z,hz,hzN⟩ := hv
  rw [EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i _ (c.mass*a/16)]
  exact hPrice (by unfold scale; positivity) hHi ((norm_nonneg z).trans hzN) hE₁ hs hT₁
    ((hCol hz).trans (mul_le_mul_of_nonneg_left hzN (by positivity))) hMiddle

/-- Specialize the active-row estimate to a middle test on the entire band. -/
theorem newton_gram_row (P : EinsteinStages A b ℓ C₀)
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
        ∀ {v : x.H.E} {N t : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling L (S.displacement (L • f) v)
          ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-1+1/512:ℝ) * N →
          ‖P.rows d i u - (L * newtonGramTerm d A f L i t) • u‖ ≤ L^(1/256:ℝ) * N := by
  obtain ⟨ρ,hρ,h⟩ := newton_gram_row_active d P S hFree hQ hCompact
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with L hRow
  intro p hp f hE hClose hf hfW h₁₇ h₂ e i hNear v N t hv u hMiddle
  exact hRow p hp hE hClose hf hfW h₁₇ h₂ i hNear hv (fun _ => hMiddle)

end QG.Scalar.Fields
