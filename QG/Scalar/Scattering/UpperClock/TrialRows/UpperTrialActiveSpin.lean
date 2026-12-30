import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinCarrier

/-! The polarized Cartesian Wick row on vector-valued physical
amplitudes, with spectator labels retained in the base measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorIncoming_preserving spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The Cartesian L² carrier with its literal active polarization fibre. -/
abbrev TrialActiveSpinL2 {S : Type*} [MeasurableSpace S] (τ : Measure S) (j : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins j)) 2 (τ.prod (volume : Measure (Shell j)))

local notation "ei" => trialSpinComponentEquiv (τ.prod (volume : Measure (Shell ((n+1)+1))))
local notation "eo" => trialSpinComponentEquiv (τ.prod (volume : Measure (Shell (m+1))))

/-- Act on the physical spin-valued amplitudes using the exact finite
active-spin matrix of a Cartesian coefficient. -/
def spatialTrialActiveSpinRow (t : ℝ) : TrialActiveSpinL2 τ ((n+1)+1) →L[ℂ] TrialActiveSpinL2 τ (m+1) :=
  (eo).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((spatialTrialSpinRow c τ hE hR hmK hC hK t).comp (ei).toLinearIsometry.toContinuousLinearMap)

theorem spatialTrialActiveSpinRow_norm_le (t : ℝ) :
    ‖spatialTrialActiveSpinRow c τ hE hR hmK hC hK t‖ ≤
      Real.sqrt (Fintype.card (Spins (m+1))) *
        (Fintype.card (Spins ((n+1)+1)) * Real.sqrt (spatialTrialRowPrice m n R C)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖(eo).symm (spatialTrialSpinRow c τ hE hR hmK hC hK t (ei u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((spatialTrialSpinRow c τ hE hR hmK hC hK t).le_opNorm (ei u)).trans
    (by rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (spatialTrialSpinRow_norm_le c τ hE hR hmK hC hK t) (norm_nonneg _))

theorem spatialTrialActiveSpinRow_tendsto (ϑ : Cutoff) (u : TrialActiveSpinL2 τ ((n+1)+1)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u) (cocompact ℝ) (𝓝 0) := by
  have h := ((eo).symm.continuous.tendsto 0).comp
    (spatialTrialSpinRow_tendsto c τ hE hR hmK hC hK ϑ (ei u))
  rw [map_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => rfl)

/-- The literal active components of the spin-valued image are the
signed Cartesian integrals with the unchanged spectator coordinates. -/
theorem spatialTrialActiveSpinRow_ae_eq (t : ℝ)
    (u : TrialActiveSpinL2 τ ((n+1)+1)) (d : Spins (m+1)) :
    (fun y : (S × Space3) × Shell m =>
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK t u (y.1.1, atSpatial c y.1.2 y.2) d) =ᵐ[
      (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))]
      fun y => ∑ e, ∫ z : Shell n × Space3,
        cis (-(t * (E y.1.1 + (∑ i, ‖z.1 i‖) +
          (‖z.2‖ + ‖trialPairTotal c y.1.2 z.1 - z.2‖)))) *
          (K d e (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
            u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) e) ∂(volume : Measure (Shell n)).prod volume := by
  let T := spatialTrialSpinRow c τ hE hR hmK hC hK t (ei u)
  have hv := (spectatorOutgoing_preserving c τ (m := m)).quasiMeasurePreserving.ae
    (trialSpinComponentEquiv_symm_ae_eq (τ.prod (volume : Measure (Shell (m+1)))) T d)
  have hrow := spatialTrialSpinRow_ae_eq c τ hE hR hmK hC hK t (ei u) d
  have hin (e : Spins ((n+1)+1)) :=
    (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae
      (trialSpinComponentEquiv_ae_eq (τ.prod (volume : Measure (Shell ((n+1)+1)))) u e)
  have hi := ae_all_iff.mpr fun e => (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod (hin e))
  filter_upwards [hv, hrow, hi] with y hyv hyr hyi
  change (eo).symm T (y.1.1, atSpatial c y.1.2 y.2) d =
    T d (y.1.1, atSpatial c y.1.2 y.2) at hyv
  change (eo).symm T (y.1.1, atSpatial c y.1.2 y.2) d = _
  rw [hyv, show T = spatialTrialSpinRow c τ hE hR hmK hC hK t (ei u) from rfl, hyr]
  apply Finset.sum_congr rfl
  intro e _
  apply integral_congr_ae
  filter_upwards [hyi e] with z hz
  change (ei u) e (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
    u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) e at hz
  rw [hz]

end QG.Scalar.Scattering
