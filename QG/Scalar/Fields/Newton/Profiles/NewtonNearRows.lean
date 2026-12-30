import QG.Scalar.Fields.Transfers.NewtonNearOrdinary

/-! Common form of the five-dyad estimate before or after removing a collision. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open Canonical.CellRegion (scale)
open private trialShellBounds_operator_congr from QG.Scalar.Fields.Transfers.MovingOrderedWaitRegisteredWait

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {a ζ : ℝ} {C : ℕ → Op x.H}
    (S : Sectors x.H) (D : TrialShellBounds x.F.energy C a ζ)

private def near_rows (O : ℕ → Op x.H) (P : Set Amp) : Prop :=
  ∃ M ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
    ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
        ∃ I : Finset ℕ, I.card ≤ 5 ∧
          (∀ i, i ∈ I ↔ L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e)) ∧
          ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
            let u := S.scaling L (S.displacement (L • f) v)
            ∃ y, Graph (S.fock c.hbar).energy.operator u y ∧
              ‖y - (L*e) • u‖ ≤ (1 + M * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖ ∧
              ∃ w, Graph D.operator u w ∧ ‖w - (y + ∑ i ∈ I, O i u)‖ ≤ (L^3)⁻¹ * ‖z‖

private theorem near_rows_self (hFree : x.F = S.fock c.hbar)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) : near_rows S D C P := by
  obtain ⟨b,hb,_,_,r,hr,hRange⟩ := newton_energy_range hP hCompact
  have D' : TrialShellBounds (S.fock c.hbar).energy C a ζ := hFree ▸ D
  have hOp : D'.operator = D.operator := trialShellBounds_operator_congr
    (congrArg (fun F : Fock x.H c.hbar => F.energy.operator) hFree.symm) D D'
  obtain ⟨M,hM,hNear⟩ := newton_near_shell (c := c) S D' hb
  refine ⟨M,hM,r,hr,?_⟩
  filter_upwards [hNear, eventually_ge_atTop (1:ℝ)] with L hNearL hL
  intro p hp f hE hClose hf hfW h₁₇ e
  obtain ⟨I,hCard,hI,hFull⟩ := hNearL hf hfW hE h₁₇ (hRange p hp hE hClose).1
  refine ⟨I,hCard,hI,?_⟩
  intro v z hz u
  obtain ⟨y,hy,hyN,w,hw,hwN⟩ := hFull hz
  rw [hOp] at hw
  refine ⟨y,hy,hyN,w,hw,hwN.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hL (by decide))) (norm_nonneg _)

end QG.Scalar.Fields
