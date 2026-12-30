import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryMate
import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryRotation

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding FittedOrderedSymmetry

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable (hInv : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

include hInv in
theorem trialCartesianFockSeries_physical (hRot : RotationLaw c K)
    (hSign : ScalarSignLaw c K) (hMate : MomentumMateLaw c K) :
    Physical x (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL 0) :=
  ⟨fun g => trialCartesianFockSeries_rotation x hV hR hmK hC hK hr hL g
      (hInv (BindingInternalRotation.spatial g)) hRot,
    trialCartesianFockSeries_sign x hV hR hmK hC hK hr hL hSign,
    trialCartesianFockSeries_mate x hV (hInv _) hR hmK hC hK hr hL hMate⟩

include hInv in
/-- On the physical momentum-conservation locus, covariance of the zero-time
kernel in the actual spin matrices passes through every occupation slice and
the two count windows. The coefficient may be merely measurable. -/
theorem trialWindowedCartesianFockSeries_physical (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (hRot : RotationLaw c K) (hSign : ScalarSignLaw c K) (hMate : MomentumMateLaw c K) :
    Physical x (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f 0) := by
  have hW := trialAnnularCountWindow_physical (x := x) hV hInv f hf r
  exact physical_mul (physical_mul hW
    (trialCartesianFockSeries_physical x hV hInv hR hmK hC hK hr hL hRot hSign hMate)) hW

end FittedCartesianSymmetry
end QG.Scalar.Scattering
