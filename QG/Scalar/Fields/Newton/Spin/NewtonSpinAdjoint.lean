import QG.Scalar.Fields.Newton.Spin.NewtonSpinComponents
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianAdjoint

/-! The zero-time Newton spin pairing under reversal of the kernel. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound
  trialReverseSpinKernel_support from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

set_option autoImplicit false

/-- Reversing both active slots and conjugating the kernel conjugates the
zero-time pairing when the test and input amplitudes are exchanged. -/
theorem newton_spin_adjoint (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hCont : ∀ d e, Continuous (K d e))
    (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪newtonSpinProduct (n+2) hg,
      newtonSpinRow c hR (trialReverseSpinKernel_measurable hmK)
        (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK)
        (newtonSpinProduct (m+2) hf)⟫_ℂ =
      conj ⟪newtonSpinProduct (m+2) hf,
        newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) hg)⟫_ℂ := by
  rw [newton_spin_components c hR (trialReverseSpinKernel_measurable hmK)
    (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) hg hf,
    newton_spin_components c hR hmK hC hK hf hg]
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  let T := spatialTrialCartesianRow c hR (hmK d e) (hC d e) (hK d e) 0
  have hAdjoint : T.adjoint = spatialTrialCartesianRow c hR
      (trialReverseSpinKernel_measurable hmK e d) (trialReverseSpinKernel_bound hC e d)
      (trialReverseSpinKernel_support hK e d) 0 :=
    spatialTrialCartesianRow_adjoint c hR (hCont d e) (hC d e) (hK d e)
  rw [← hAdjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (T (newtonSpinComponent (n+2) hg e))
    (newtonSpinComponent (m+2) hf d)).symm

end QG.Scalar.Fields
