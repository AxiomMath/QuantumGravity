import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! Propagation of support through the measured polarized Wick row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- A pointwise kernel support implication passes to the full spin row
on the original measure, including its unchanged spectator labels. -/
theorem spatialTrialActiveSpinRow_support_ae (t : ℝ)
    {I : Set (S × Shell (n+2))} {O : Set (S × Shell (m+1))}
    (u : TrialActiveSpinL2 τ (n+2))
    (hu : ∀ᵐ z ∂τ.prod (volume : Measure (Shell (n+2))), z ∉ I → u z = 0)
    (hIO : ∀ s k l d e, K d e (k,l) ≠ 0 → (s,l) ∈ I → (s,k) ∈ O) :
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))),
      z ∉ O → spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u z = 0 := by
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  let eo := spectatorOutgoing c (S := S) (m := m)
  have heo := spectatorOutgoing_preserving c τ (m := m)
  have hIn := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae hu
  have hi := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod hIn)
  have ho : ∀ᵐ y ∂(τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m)),
      eo y ∉ O → T u (eo y) = 0 := by
    filter_upwards [hi, ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK t u)]
      with y hy hT hyO
    ext d
    change T u (y.1.1, atSpatial c y.1.2 y.2) d = 0
    rw [hT d]
    apply Finset.sum_eq_zero
    intro e _
    apply integral_eq_zero_of_ae
    filter_upwards [hy] with z hz
    let l := atSpatial c y.1.2 (Fin.snoc z.1 z.2)
    let k := atSpatial c y.1.2 y.2
    by_cases h : K d e (k,l) = 0
    · simp only [k, l] at h
      simp only [h, zero_mul, mul_zero, Pi.zero_apply]
    · have hzero : u (y.1.1,l) = 0 := hz fun hmem => hyO (hIO y.1.1 k l d e h hmem)
      simp only [l] at hzero
      simp only [hzero, PiLp.zero_apply, mul_zero, Pi.zero_apply]
  filter_upwards [(heo.symm eo).quasiMeasurePreserving.ae ho] with y hy
  simpa only [eo.apply_symm_apply] using hy

end QG.Scalar.Scattering
