import QG.Scalar.Fields.SplitStress.LabSplitSingleGraph
import QG.Scalar.Fields.SplitStress.LabSplitSingleFubini

/-! The one-leg Wick correction on the laboratory energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants}

/-- Contract the second Wick leg against the opposite linear leg.
The first leg is evaluated on the outgoing or incident free flight.
The same operator norm price works for every stage and for the limit. -/
theorem labSplitSingle_applied (S : Sectors H) {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    let E := (S.fock c.hbar).energy
    let J := S.jointEnergy c.hbar 1
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (i j : Index) (s : Spins 3) (e b : Bool),
      ∃ (W : ℕ → Op H) (T : Op H), Tendsto W atTop (𝓝 T) ∧
        (∀ n, ‖W n‖ ≤ D * ρ^(-3 : ℤ)) ∧
        (∀ n (f g : Amp), Amplitude f → Amplitude g → ∀ y,
          Graph (E.power 3) (S.expVec g) y →
          let d (p : ℝ × Space3) := ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
            (labSplitSingleFlight c K h i j s e b R n f g p * Complex.exp (pairAmp f g))
          Integrable d ∧ ⟪S.expVec f, W n y⟫_ℂ = ∫ p, d p) ∧
        ∀ v y z, Graph (E.power 3) v y → Graph (J.power 5) v z →
          Tendsto (fun n => W n y) atTop (𝓝 (T y)) ∧ ‖T y‖ ≤ D * ρ^(-3 : ℤ) * ‖z‖ := by
  intro E J
  obtain ⟨D, hD, price⟩ := labSplitSingle_convergence S (c := c) hC hK hlog hzero R
  refine ⟨D, hD, ?_⟩
  intro ρ hρ r h hh hClose i j s e b
  obtain ⟨W, T, ht, hW, entry, limit⟩ := labSplitSingle_third S c
    (price ρ hρ r h hh hClose i j s e b E (.inl rfl))
  refine ⟨W, T, ht, hW, ?_, limit⟩
  intro n f g hf hg y hy d
  obtain ⟨hi, he⟩ := labSplitSingle_fubini (c := c) hC hK hlog hzero R hρ r h hh hClose
    i j s e b n hf hg
  dsimp only [d]
  simp_rw [← mul_assoc]
  exact ⟨hi.mul_const _, by rw [entry n f g hf hg y hy, integral_mul_const, he]⟩

end QG.Scalar.Fields
