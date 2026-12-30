import QG.Scalar.Fields.Newton.Spin.NewtonWickColumns
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.Fields.Newton.Spin.NewtonSingletonMarks

/-! Bounds on the two Gram values in the active Newton Wick comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem abs_value_le_of_column {H : Hilbert} {T : Op H} {u : H.E}
    {s δ M : ℝ} (hu : ‖u‖ = 1) (hT : ‖T‖ ≤ M)
    (hcol : ‖T u - s • u‖ ≤ δ) : |s| ≤ M + δ := by
  have hTu : ‖T u‖ ≤ M :=
    (T.le_opNorm u).trans (by simpa only [hu, mul_one] using hT)
  calc
    |s| = ‖s • u‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    _ ≤ ‖s • u - T u‖ + ‖T u‖ := norm_le_norm_sub_add _ _
    _ ≤ δ + M := add_le_add (by simpa only [norm_sub_rev (s • u) (T u)] using hcol) hTu
    _ = M + δ := add_comm _ _

/-- Each scalar Gram value lies within the Wick error of its operator
norm budget, as tested on the displaced and scaled unit vacuum. -/
theorem newton_wick_gram_bounds {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hFree : x.F = S.fock c.hbar) {a : ℝ} (ha : 0 < a) (b ℓ : ℕ → ℝ)
    {A B b₁ : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hb₁ : 0 < b₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
      b₁ ≤ e → ∀ (j : ℕ) (_hj : 3 ≤ j) (_hb : 0 < b j) (_hbj : b j ≤ (j : ℝ)^18)
        (_hℓ : 0 < ℓ j) {r : ℝ} (_hr : 1 ≤ r), L ≤ A*r → r ≤ B*L →
        newtonWickCost c a b ℓ j ≤ r → movingOrderedWaitTaylorMassProfile c a (L/r*e) ≠ 0 →
        let w := newtonWickValues c a b ℓ j (newtonShellLabel f L r)
        ∀ q, q = 1 ∨ q = 2 →
          |(w q).2.1| ≤ (4*c.mass*a)^3 + L^(-1+5/4096 : ℝ) ∧
          |(w q).2.2| ≤ (b j)⁻¹ * (4*c.mass*a)^3 + L^(-1+5/4096 : ℝ) := by
  have hVac : (S.fock c.hbar).energy.graphBound 16 S.vac 1 := by
    refine ⟨S.vac, ?_, S.vac_norm.le⟩
    apply (S.energy_graph (hbar := c.hbar) (powerMeas 16) S.vac S.vac).mpr
    intro n
    by_cases hn : n = 0
    · subst n
      exact Filter.Eventually.of_forall fun k => by simp [freeTotal, powerSymbol]
    · filter_upwards [vacuum_positive (S.fock c.hbar) hn] with k hk
      change S.wave n S.vac k = 0 at hk
      rw [hk, smul_zero]
  filter_upwards [newton_wick_columns S hFree ha b ℓ hA hB hb₁] with L hCols
  intro f hf hfW hE h₁₇ e he j hj hb hbj hℓ r hr hLo hHi hCost hMass w q hq₂
  have hq : 1 ≤ q := by rcases hq₂ with rfl | rfl <;> norm_num
  let u := S.scaling L (S.displacement (L • f) S.vac)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [(S.scaling L).norm_map, (S.displacement (L • f)).norm_map, S.vac_norm]
  have h := hCols hf hfW hE h₁₇ he j hj hb hbj hℓ hr hLo hHi hCost hMass hVac q hq₂ hq
  obtain ⟨h₀, hν⟩ := trialStagePhysicalWeightedGram_pair_bound x trialProfiles j hj ha hq hr
    (ℓ j) hℓ hb hbj
  constructor
  · apply abs_value_le_of_column (T := trialOrderedOneGram x trialProfiles j hj ha hr
      (ℓ j) hℓ hq) hu
    · simpa only [trialOrderedOneGram] using h₀
    · simpa only [mul_one] using h.2.1
  · apply abs_value_le_of_column (T := trialOrderedReserveGram x trialProfiles j hj ha hr
      hb hbj (ℓ j) hℓ hq) hu
    · simpa only [trialOrderedReserveGram] using hν
    · simpa only [mul_one] using h.2.2

end QG.Scalar.Fields
