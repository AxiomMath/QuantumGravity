import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft
import QG.Scalar.Fields.Newton.Activation.NewtonGramRow

/-! A selected physical dyad with both lower edges on the same incoming column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀)

/-- The scalar of the fitted shell divided by L, with the same polynomials
and measured values as the physical row. -/
def newtonDyadValue (f : Amp) (L : ℝ) (i : ℕ) (w : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    newtonGramTerm d A f L i (newtonGramSoftValue (P.words j) f L (scale i) w)
  else 0

/-- The only tests inside a nonzero exterior are the Taylor mass and
the two raw Gram insertions, at the two lower edges. -/
def NewtonDyadColumns (f : Amp) (L : ℝ) (i : ℕ) (w : ℝ → ℝ × ℝ × ℝ)
    (u : x.H.E) (N : ℝ) : Prop :=
  ∀ hi : m ≤ i, newtonGramValue d A f L i ≠ 0 →
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    let hr := (P.words j).onset_le.trans (P.onset i hi).choose_spec
    (∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ (P.b₀*a^3)/2) ∧
      NewtonGramColumns x A.profiles (P.start.trans j.property) A.a_pos
        (P.lower j j.property) (P.upper j j.property) (P.widths j j.property)
        (trialOrderedEinsteinTerms c j) hr w u (L^(-1+5/4096:ℝ)*N)

set_option maxHeartbeats 1800000 in
/-- The whole ordinary row on a displaced column at a near radius. Both
spectral bounds come from the controlled selection of this very row. -/
theorem newton_gram_dyad (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop)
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
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling L (S.displacement (L • f) v)
          ∀ w : ℝ → ℝ × ℝ × ℝ, NewtonDyadColumns d P f L i w u N →
            ‖P.rows d i u - (L * newtonDyadValue d P f L i w) • u‖ ≤ L^(1/256:ℝ)*N := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨b₁,hb₁,B,hB,r,hr,hRange⟩ := newton_energy_range hQ hCompact
  obtain ⟨ρ,hρ,hOuter⟩ := newton_gram_row_active d P S hFree hQ hCompact
  have hR : 0 < 4*(c.mass*a)/b₁ := by positivity
  have hT : 0 < 4*B/(c.mass*a) := by positivity
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbLate := (hb.comp (d.windows.unbounded.comp hScale)).eventually_ge_atTop 1
  have h₀ := hP ⟨P.first,le_rfl⟩
  have hSoft := newton_gram_soft S hFree hR hT ha P.positive h₀.1.1 (h₀.2.1 hC)
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [hSoft,hOuter,eventually_gt_atTop (0:ℝ),
    near_dyad_tail (B := B) hb₁ (mul_pos hm ha) ((eventually_ge_atTop m).and hbLate)]
    with L hMid hRow hL hTail
  intro p hp f hE hClose hf hfW h₁₇ h₂ e i hNear v N hv u w hCols
  have hRangeL := hRange p hp hE (hClose.trans (min_le_left _ _))
  obtain ⟨⟨hi,hb'⟩,hHi⟩ := hTail e hRangeL i hNear
  have hLo : L ≤ 4*(c.mass*a)/b₁ * scale i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₁]
    exact (mul_le_mul_of_nonneg_left hRangeL.1 hL.le).trans (by linarith only [hNear.1])
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
  have hPaid : (P.words j).onset ≤ scale i := (P.onset i hi).choose_spec
  have hRad := (P.words j).onset_le.trans hPaid
  rw [newtonDyadValue, dite_eq_left hi]
  refine hRow p hp hE (hClose.trans (min_le_right _ _)) hf hfW h₁₇ h₂ i hNear hv ?_
  intro hActive
  obtain ⟨hVal,hSix⟩ := hCols hi hActive
  rw [newtonGramMiddle, trialOrderedGramDyadic, dite_eq_left hi]
  exact hMid A.profiles j (P.start.trans j.property) (P.lower j j.property)
    (P.upper j j.property) hb' (P.widths j j.property) _ (P.words j) (hP j) hPaid hRad
    hLo hHi (P.count i hi) hf hfW hE h₂ hNear.1 hv w hVal hSix

end QG.Scalar.Fields
