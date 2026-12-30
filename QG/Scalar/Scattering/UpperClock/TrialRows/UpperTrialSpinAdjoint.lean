import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! The spin-valued Wick adjoint exchanges both momentum and spin lists. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- Reverse the momentum lists and transpose the polarization indices. -/
def trialReverseSpinKernel (K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ) :
    Spins (n+2) → Spins (m+2) → Shell (n+2) × Shell (m+2) → ℂ :=
  fun d e => trialReverseKernel (K e d)

variable (hmJ : ∀ d e, Measurable (trialReverseSpinKernel K d e))
variable (hCJ : ∀ d e z, ‖trialReverseSpinKernel K d e z‖ ≤ C)
variable (hJ : ∀ d e {z}, trialReverseSpinKernel K d e z ≠ 0 →
  (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

theorem spatialTrialSpinRow_adjoint :
    (spatialTrialSpinRow c τ hE hR hmK hC hK 0).adjoint =
      spatialTrialSpinRow c τ hE hR hmJ hCJ hJ 0 := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  simp_rw [PiLp.inner_apply, spatialTrialSpinRow_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  let T := spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) 0
  let U := spatialTrialSpectatorRow c τ hE hR (hmJ e d) (hCJ e d) (hJ e d) 0
  have hTU : T.adjoint = U := spatialTrialSpectatorRow_adjoint c τ hE hR
    (hmK d e) (hC d e) (hK d e) (hmJ e d) (hCJ e d) (hJ e d)
  change ⟪U (v d), u e⟫_ℂ = ⟪v d, T (u e)⟫_ℂ
  rw [← hTU, ContinuousLinearMap.adjoint_inner_left]

/-- The measured, vector-valued Cartesian row has the literal adjoint
of its transposed entries on every polarization and spectator amplitude. -/
theorem spatialTrialActiveSpinRow_adjoint :
    (spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0).adjoint =
      spatialTrialActiveSpinRow c τ hE hR hmJ hCJ hJ 0 := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  let ei := trialSpinComponentEquiv (I := Spins (n+2)) (τ.prod (volume : Measure (Shell (n+2))))
  let eo := trialSpinComponentEquiv (I := Spins (m+2)) (τ.prod (volume : Measure (Shell (m+2))))
  rw [← ei.inner_map_map, ← eo.inner_map_map]
  change ⟪ei (ei.symm (spatialTrialSpinRow c τ hE hR hmJ hCJ hJ 0 (eo v))),ei u⟫_ℂ =
    ⟪eo v,eo (eo.symm (spatialTrialSpinRow c τ hE hR hmK hC hK 0 (ei u)))⟫_ℂ
  rw [ei.apply_symm_apply, eo.apply_symm_apply, ← spatialTrialSpinRow_adjoint c τ hE hR hmK hC hK hmJ hCJ hJ,
    ContinuousLinearMap.adjoint_inner_left]

end QG.Scalar.Scattering
