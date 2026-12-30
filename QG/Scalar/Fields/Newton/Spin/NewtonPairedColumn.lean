import QG.Scalar.Fields.Newton.Spin.NewtonCartesianColumn
import QG.Scalar.Fields.Newton.Spin.NewtonSpinAdjoint
import QG.Scalar.Fields.Newton.Spin.NewtonSpinMask

/-! Reversed Cartesian kernels on the same annulus and the same count window. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound
  trialReverseSpinKernel_support from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

set_option autoImplicit false
set_option maxRecDepth 4096

variable (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- The unmasked scalar of a kernel and its opposite polarization. -/
def newtonPairedValue (f : {f : Amp // Amplitude f}) : ℂ :=
  let z := ⟪newtonSpinProduct (m+2) f.property,
    newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) f.property)⟫_ℂ
  z + conj z

set_option maxHeartbeats 900000 in
/-- Continuous kernels supported on the physical annulus have a paired
column comparison with the unmasked input symbol. -/
theorem newton_paired_wick_column (hCont : ∀ d e, Continuous (K d e))
    (hAnn : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j 1))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    NewtonWickColumn c j a
      (fun x _ hr => trialPairedWindowedFockRow x hV hR hmK hC hK hr hB
        (trialAnnularEnergyWindow j a))
      (newtonPairedValue c hR hmK hC hK) := by
  have hh := (newton_cartesian_column c j hR hmK hC hK ha hB hSupport).add
    (newton_cartesian_column c j hR (trialReverseSpinKernel_measurable hmK)
      (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) ha hB hSupport)
  have he : (fun f => newtonCartesianValue c j hR hmK hC hK f +
      newtonCartesianValue c j hR (trialReverseSpinKernel_measurable hmK)
        (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) f) =
      newtonPairedValue c hR hmK hC hK := by
    funext f
    unfold newtonCartesianValue newtonPairedValue
    rw [newton_spin_adjoint c hR hmK hCont hC hK,
      newton_spin_mask c hR hmK hC hK hV hAnn]
  rw [he] at hh
  exact hh

end QG.Scalar.Fields
