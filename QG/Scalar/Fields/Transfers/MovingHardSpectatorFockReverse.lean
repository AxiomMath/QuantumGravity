import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockCharge
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinAdjoint

/-! Reversal of the exact measured Cartesian collision on the screened Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass

variable {m n l : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}

variable (c : Constants) (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable (hmJ : ∀ d e, Measurable (trialReverseSpinKernel K d e))
variable (hCJ : ∀ d e z, ‖trialReverseSpinKernel K d e z‖ ≤ C)
variable (hJ : ∀ d e {z}, trialReverseSpinKernel K d e z ≠ 0 →
  (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 900000 in
/-- Taking the adjoint on the original sector exchanges the labelled lists
and conjugates the reversed, spin-transposed Cartesian entries. -/
theorem hardSpectatorCartesianRow_adjoint :
    (hardSpectatorCartesianRow c hE hR hmK hC hK).adjoint =
      hardSpectatorCartesianRow c hE hR hmJ hCJ hJ := by
  simp only [hardSpectatorCartesianRow, ContinuousLinearMap.adjoint_comp]
  have inAdj : (hardSpectatorCarrier (n+2) l).toLinearIsometry.toContinuousLinearMap.adjoint =
      (hardSpectatorCarrier (n+2) l).symm.toLinearIsometry.toContinuousLinearMap :=
    (hardSpectatorCarrier (n+2) l).adjoint_eq_symm
  have outAdj : (hardSpectatorCarrier (m+2) l).symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      (hardSpectatorCarrier (m+2) l).toLinearIsometry.toContinuousLinearMap :=
    (hardSpectatorCarrier (m+2) l).symm.adjoint_eq_symm
  rw [inAdj, outAdj, spatialTrialActiveSpinRow_adjoint c (dm l) hE hR hmK hC hK hmJ hCJ hJ,
    ContinuousLinearMap.comp_assoc]


variable {H : Hilbert} (F : Fock H c.hbar)

theorem hardMixedCollisionBlock_reverse (r : ℝ)
    (I : Finset (Fin (n+2))) (O : Finset (Fin (m+2))) :
    (hardMixedCollisionBlock F r I O (hardSpectatorCartesianRow c hE hR hmK hC hK)).adjoint =
      hardMixedCollisionBlock F r O I (hardSpectatorCartesianRow c hE hR hmJ hCJ hJ) := by
  rw [hardMixedCollisionBlock_adjoint,
    hardSpectatorCartesianRow_adjoint c hE hR hmK hC hK hmJ hCJ hJ]

include hmJ hCJ hJ in
/-- The reverse block also has both strong free limits, on the same Fock
realization and with the original spectator variables. -/
theorem hardMixedCollisionBlock_adjoint_decay (r : ℝ) (ϑ : Cutoff)
    (I : Finset (Fin (n+2))) (O : Finset (Fin (m+2))) (v : H.E) :
    Tendsto (fun t => (hardMixedCollisionBlock F r I O
          (hardSpectatorCartesianRow c hE hR hmK hC hK)).adjoint (F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  simp only [hardMixedCollisionBlock_reverse c hE hR hmK hC hK hmJ hCJ hJ]
  exact hardMixedCollisionBlock_decay c F hE hR hmJ hCJ hJ r ϑ O I v

end QG.Scalar.Fields
