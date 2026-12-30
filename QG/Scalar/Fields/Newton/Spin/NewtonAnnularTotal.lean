import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses

/-! The annular occupation projections resolve the identity and its pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private hasSum_of_complete_projections from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses

set_option autoImplicit false

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V)

/-- The active and complementary occupations resolve the full Fock identity. -/
theorem newton_annular_total (v : H.E) :
    HasSum (fun z : ℕ × ℕ => trialAnnularProjection F hV z.1 z.2 v) v := by
  apply hasSum_of_complete_projections
    (fun z : ℕ × ℕ => trialAnnularProjection F hV z.1 z.2) _ _ _ v
  · intro z
    exact ⟨trialAnnularProjection_selfAdjoint F hV z.1 z.2,
      ContinuousLinearMap.ext (trialAnnularProjection_idempotent F hV z.1 z.2)⟩
  · intro z w hzw
    exact ContinuousLinearMap.ext fun u => trialAnnularProjection_disjoint F hV hzw u
  · intro u hu
    apply wave_extensionality F
    intro m
    have hWave := ae_all_iff.mpr
      (fun z : ℕ × ℕ => trialAnnularProjection_wave F hV z.1 z.2 m u)
    filter_upwards [hWave] with k hk
    let p := (trialActiveLegs V k).card
    have hp : p ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (trialActiveLegs V k)
    have he : k ∈ trialAnnularSectorEvent V p (m-p) m := ⟨(Nat.add_sub_of_le hp).symm, rfl⟩
    have hw := hk (p, m-p)
    rw [hu (p, m-p), indicator_of_mem he] at hw
    exact hw.symm

/-- The Fock inner product is the sum of the pairings within each annular occupation. -/
theorem newton_annular_pair (u v : H.E) :
    HasSum (fun z : ℕ × ℕ =>
      ⟪trialAnnularProjection F hV z.1 z.2 u, trialAnnularProjection F hV z.1 z.2 v⟫_ℂ)
      ⟪u, v⟫_ℂ := by
  refine ((innerSL ℂ u).hasSum (newton_annular_total F hV v)).congr_fun fun z => ?_
  let P := trialAnnularProjection F hV z.1 z.2
  change ⟪P u, P v⟫_ℂ = ⟪u, P v⟫_ℂ
  rw [← P.adjoint_inner_right, (trialAnnularProjection_selfAdjoint F hV z.1 z.2).adjoint_eq,
    trialAnnularProjection_idempotent F hV z.1 z.2]

end QG.Scalar.Fields
