import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedEnergy
import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedSupport

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Fields

open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn

set_option autoImplicit false

/-- Signed free flight preserves the retained group's ordinary energy
cutoff and the retained tests on its nonzero spin waves. -/
theorem response_retained_group_free {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (A : ℝ)
        (order : ResponseRetainedRow ≃ ℕ) (v : x.H.E) (t : ℝ) (j : ℕ),
      let g := x.F.free t (responseRetainedGroup S C R₀ patch A order v j)
      x.F.energy.P (Iic (D * r j ^ (5/3 : ℝ))) g = g ∧
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n g k σ ≠ 0 →
          ∃ i l, responseRetainedTest c C R₀ patch (i, j, l) k σ := by
  obtain ⟨D, hD, hCap⟩ := response_retained_group_energy S hF hC
  refine ⟨D, hD, ?_⟩
  intro R₀ hR₀ patch A order v t j g
  refine ⟨response_free_boundedEnergy t (hCap hR₀ patch A order v j), ?_⟩
  intro n
  let u := responseRetainedGroup S C R₀ patch A order v j
  have hWave := free_wave S c.hbar t n u
  rw [← hF] at hWave
  filter_upwards [hWave, response_retained_group_support S C R₀ patch A order v j n]
    with k hPhase hSupport σ hσ
  apply hSupport σ
  intro hz
  apply hσ
  change S.wave n (x.F.free t u) k σ = 0
  rw [hPhase, Pi.smul_apply, hz, smul_zero]

end QG.Scalar.Fields
