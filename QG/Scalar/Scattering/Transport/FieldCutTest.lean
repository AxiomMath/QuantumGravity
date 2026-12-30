import QG.Scalar.Scattering.Transport.FieldCutEnergy

/-! A scalar test on each occupation of a changed placement range.
The test vector can move along the date sequence. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

structure FieldCutTest (c : Constants) (g : ℕ) {k : ℕ} (v : ℕ → Shell k → ℂ) : Prop where
  square : ∀ j, MemLp (v j) 2 volume
  pair : ∀ (u : ℝ → Sector k), FieldCutPhase c g u →
    (∀ t s, MemLp (fun q => u t q s) 2 volume) →
    ∀ (t : ℕ → ℝ), Tendsto t atTop (cocompact ℝ) → ∀ s : Spins k,
      Tendsto (fun j => ∫ q, conj (v j q) * u (t j) q s) atTop (𝓝 0)

end QG.Scalar.Scattering
