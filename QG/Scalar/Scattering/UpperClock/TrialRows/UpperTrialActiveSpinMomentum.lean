import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

/-! Cartesian rows preserve the common spatial momentum of the changed
legs, with an arbitrary measured dependence on the unchanged legs. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialProductMomentum trialProductMomentum_atSpatial
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The same event in spectator labels and active total momentum cuts
both sides of the full polarization matrix. -/
theorem spatialTrialActiveSpinRow_momentumCut_ae (t : ℝ) (B : Set (S × Space3))
    (u u' : TrialActiveSpinL2 τ ((n+1)+1))
    (hu : (u' : _ → _) =ᵐ[τ.prod (volume : Measure (Shell ((n+1)+1)))]
      (trialProductMomentum c ((n+1)+1) ⁻¹' B).indicator u) :
    (spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u' : _ → _) =ᵐ[
      τ.prod (volume : Measure (Shell (m+1)))]
      (trialProductMomentum c (m+1) ⁻¹' B).indicator
        (spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u) := by
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  let eo := spectatorOutgoing c (S := S) (m := m)
  have heo := spectatorOutgoing_preserving c τ (m := m)
  have hin := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae hu
  have hi := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod hin)
  have hOut : ∀ᵐ y ∂(τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m)),
      T u' (eo y) = (trialProductMomentum c (m+1) ⁻¹' B).indicator (T u) (eo y) := by
    filter_upwards [hi, ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK t u'),
      ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK t u)] with y hy ha hb
    have ho : eo y ∈ trialProductMomentum c (m+1) ⁻¹' B ↔ (y.1.1,y.1.2) ∈ B := by
      change trialProductMomentum c (m+1) (y.1.1, atSpatial c y.1.2 y.2) ∈ B ↔ _
      rw [trialProductMomentum_atSpatial]
    have hIn (z : Shell n × Space3) :
        (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) ∈
          trialProductMomentum c ((n+1)+1) ⁻¹' B ↔ (y.1.1,y.1.2) ∈ B := by
      change trialProductMomentum c ((n+1)+1) (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) ∈ B ↔ _
      rw [trialProductMomentum_atSpatial]
    by_cases hyB : (y.1.1,y.1.2) ∈ B
    · rw [indicator_of_mem (ho.mpr hyB)]
      ext d
      change spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u'
          (y.1.1, atSpatial c y.1.2 y.2) d = spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u
          (y.1.1, atSpatial c y.1.2 y.2) d
      rw [ha d, hb d]
      apply Finset.sum_congr rfl
      intro e _
      apply integral_congr_ae
      filter_upwards [hy] with z hz
      change u' (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
        (trialProductMomentum c ((n+1)+1) ⁻¹' B).indicator u
          (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
      rw [indicator_of_mem ((hIn z).mpr hyB)] at hz
      rw [hz]
    · rw [indicator_of_notMem (fun h => hyB (ho.mp h))]
      ext d
      change spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u'
          (y.1.1, atSpatial c y.1.2 y.2) d = 0
      rw [ha d]
      apply Finset.sum_eq_zero
      intro e _
      apply integral_eq_zero_of_ae
      filter_upwards [hy] with z hz
      change u' (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
        (trialProductMomentum c ((n+1)+1) ⁻¹' B).indicator u
          (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
      rw [indicator_of_notMem (fun h => hyB ((hIn z).mp h))] at hz
      simp only [hz, PiLp.zero_apply, mul_zero, Pi.zero_apply]
  filter_upwards [(heo.symm eo).quasiMeasurePreserving.ae hOut] with y hy
  change T u' (eo (eo.symm y)) = _ at hy
  simpa only [eo.apply_symm_apply] using hy

end QG.Scalar.Scattering
