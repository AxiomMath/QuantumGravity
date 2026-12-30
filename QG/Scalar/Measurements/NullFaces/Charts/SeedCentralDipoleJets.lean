import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralLinear
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleLimit

/-! Proper-time central derivatives of the original Bondi scalar. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The central scalar jets in the dipole coefficient are the exact
iterated rates on the same observer proper-time path. -/
theorem seedCentralDipoleJets {Φ : QuotientPoint → ℝ} {F v : ℝ × ℝ → ℝ}
    {η : ℝ} {T : ℝ → ℝ}
    (hF : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ F (η,T s))
    (hv : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ v (η,T s))
    (hT : ∀ᶠ s in 𝓝 0, HasDerivAt T (v (η,T s)) s)
    (hRead : (fun s => Φ (s,0)) =ᶠ[𝓝 0] fun s => F (η,T s)) :
    let J s := angularSliceDeriv Φ (s,0)
    J 0 = centralProperJet v F 1 (η,T 0) ∧
      deriv J 0 = centralProperJet v F 2 (η,T 0) ∧
      deriv (deriv J) 0 = centralProperJet v F 3 (η,T 0) := by
  intro J
  have h₁ : J =ᶠ[𝓝 0] iteratedDeriv 1 (fun s => F (η,T s)) := by
    simpa only [J, angularSliceDeriv, iteratedDeriv_succ, iteratedDeriv_zero] using hRead.deriv
  have h₂ : deriv J =ᶠ[𝓝 0] iteratedDeriv 2 (fun s => F (η,T s)) := by rw [iteratedDeriv_succ]; exact h₁.deriv
  have h₃ : deriv (deriv J) =ᶠ[𝓝 0] iteratedDeriv 3 (fun s => F (η,T s)) := by rw [iteratedDeriv_succ]; exact h₂.deriv
  exact ⟨(h₁.trans (centralProperJet_eq_clock hF hv hT 1)).eq_of_nhds,
    (h₂.trans (centralProperJet_eq_clock hF hv hT 2)).eq_of_nhds,
    (h₃.trans (centralProperJet_eq_clock hF hv hT 3)).eq_of_nhds⟩

end QG.Scalar.Laboratory
