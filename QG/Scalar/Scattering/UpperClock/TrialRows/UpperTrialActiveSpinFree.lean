import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! Identify the time-dependent Cartesian row with the zero-time row
on the physical incoming free wave. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The phase in the Cartesian integral is the free phase of all incoming
legs, with the contribution of spectators given by their additive energy. -/
theorem spatialTrialActiveSpinRow_apply_free (t : ℝ) (u u' : TrialActiveSpinL2 τ ((n+1)+1))
    (h : ∀ᵐ z ∂τ.prod (volume : Measure (Shell ((n+1)+1))), ∀ e : Spins ((n+1)+1),
      u' z e = cis (-(t * (E z.1 + ∑ j, ‖z.2 j‖))) * u z e) :
    spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u' =
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u := by
  let ρ := (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))
  let e := spectatorOutgoing c (S := S) (m := m)
  have hOut := spectatorOutgoing_preserving c τ (m := m)
  have hRow : ∀ᵐ y ∂ρ,
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u' (e y) =
        spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u (e y) := by
    have hin := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae h
    have hf := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
      (ae_ae_of_ae_prod hin)
    have h0 := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK 0 u')
    have ht := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK t u)
    filter_upwards [h0, ht, hf] with y hy0 hyt hyin
    ext d
    change spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u' (y.1.1, atSpatial c y.1.2 y.2) d =
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u (y.1.1, atSpatial c y.1.2 y.2) d
    rw [hy0 d, hyt d]
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hyin] with z hz
    specialize hz j
    change u' (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) j =
      cis (-(t * (E y.1.1 + ∑ k, ‖atSpatial c y.1.2 (Fin.snoc z.1 z.2) k‖))) *
        u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) j at hz
    rw [hz, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul]
    have hsum : (∑ k, ‖atSpatial c y.1.2 (Fin.snoc z.1 z.2) k‖) =
        (∑ k, ‖z.1 k‖) + (‖z.2‖ + ‖trialPairTotal c y.1.2 z.1 - z.2‖) := by
      have he := trialCartesianEnergy c y.1.2 z.1 z.2
      simp only [Boson.freeTotal_time, ← Finset.mul_sum] at he
      exact mul_left_cancel₀ c.quantum.ne' he
    rw [hsum, ← add_assoc, mul_left_comm]

  apply Lp.ext
  filter_upwards [(hOut.symm e).quasiMeasurePreserving.ae hRow] with y hy
  simpa only [e.apply_symm_apply] using hy

end QG.Scalar.Scattering
