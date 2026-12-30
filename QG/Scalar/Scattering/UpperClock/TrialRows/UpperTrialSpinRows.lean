import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

/-! The active spin matrix of a Cartesian Wick row. Spectator spins
can be included in the unchanged measured base without entering the bound. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorOutgoing spectatorOutgoing_preserving from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The squared-sum norm uses the active spin configurations alone.
The base may include momenta and spins of arbitrary spectators. -/
abbrev TrialSpinProduct {S : Type*} [MeasurableSpace S] (τ : Measure S) (j : ℕ) :=
  PiLp 2 (fun _ : Spins j => Lp ℂ 2 (τ.prod (volume : Measure (Shell j))))

/-- Sum over the incoming active spin slots in the literal component basis. -/
def spatialTrialSpinRow (t : ℝ) : TrialSpinProduct τ ((n+1)+1) →L[ℂ] TrialSpinProduct τ (m+1) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun d =>
      ∑ e, (spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) t).comp
        (PiLp.proj 2 _ e))

theorem spatialTrialSpinRow_apply (t : ℝ) (u : TrialSpinProduct τ ((n+1)+1)) (d : Spins (m+1)) :
    spatialTrialSpinRow c τ hE hR hmK hC hK t u d =
      ∑ e, spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) t (u e) := by
  simp [spatialTrialSpinRow]

/-- The price depends only on active creation and annihilation labels.
The same bound works even if the spectator spin measure has infinitely many labels. -/
theorem spatialTrialSpinRow_norm_le (t : ℝ) :
    ‖spatialTrialSpinRow c τ hE hR hmK hC hK t‖ ≤
      Real.sqrt (Fintype.card (Spins (m+1))) *
        (Fintype.card (Spins ((n+1)+1)) * Real.sqrt (spatialTrialRowPrice m n R C)) := by
  let a : ℝ := Fintype.card (Spins ((n+1)+1)) * Real.sqrt (spatialTrialRowPrice m n R C)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) ha) fun u => ?_
  have h (d : Spins (m+1)) :
      ‖spatialTrialSpinRow c τ hE hR hmK hC hK t u d‖ ≤ a * ‖u‖ := by
    rw [spatialTrialSpinRow_apply]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Spins ((n+1)+1), Real.sqrt (spatialTrialRowPrice m n R C) * ‖u‖ := by
        apply Finset.sum_le_sum
        intro e _
        let T := spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) t
        exact (T.le_opNorm (u e)).trans (mul_le_mul
          (spatialTrialSpectatorRow_norm_le c τ hE hR (hmK d e) (hC d e) (hK d e) t)
          (PiLp.norm_apply_le u e) (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by simp [a, mul_assoc]
  rw [PiLp.norm_eq_of_L2, mul_assoc]
  calc
    _ ≤ Real.sqrt ((Fintype.card (Spins (m+1)) : ℝ) * (a * ‖u‖)^2) := by
      apply Real.sqrt_le_sqrt
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Spins (m+1))))
        (fun d _ => pow_le_pow_left₀ (norm_nonneg _) (h d) 2)
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg ha (norm_nonneg _))]

/-- The strong limits include every input vector in the squared-sum
spin carrier, with unchanged spectators. -/
theorem spatialTrialSpinRow_tendsto (ϑ : Cutoff) (u : TrialSpinProduct τ ((n+1)+1)) :
    Tendsto (fun t => spatialTrialSpinRow c τ hE hR hmK hC hK t u) (cocompact ℝ) (𝓝 0) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Spins (m+1) => Lp ℂ 2 (τ.prod (volume : Measure (Shell (m+1)))))
  have h : Tendsto (fun t => e (spatialTrialSpinRow c τ hE hR hmK hC hK t u)) (cocompact ℝ) (𝓝 (e 0)) := by
    apply tendsto_pi_nhds.mpr
    intro d
    change Tendsto (fun t => spatialTrialSpinRow c τ hE hR hmK hC hK t u d) (cocompact ℝ) (𝓝 0)
    simp_rw [spatialTrialSpinRow_apply]
    simpa using tendsto_finsetSum Finset.univ (fun j _ =>
      spatialTrialSpectatorRow_tendsto c τ hE hR (hmK d j) (hC d j) (hK d j) ϑ (u j))
  have h' := (e.symm.continuous.tendsto (e 0)).comp h
  change Tendsto (fun t => e.symm (e (spatialTrialSpinRow c τ hE hR hmK hC hK t u)))
    (cocompact ℝ) (𝓝 (e.symm (e 0))) at h'
  simpa only [e.symm_apply_apply] using h'

/-- The finite spin sum and the measured Cartesian integral give the
actual component representative of the Hilbert-space row. -/
theorem spatialTrialSpinRow_ae_eq (t : ℝ) (u : TrialSpinProduct τ ((n+1)+1)) (d : Spins (m+1)) :
    (fun y : (S × Space3) × Shell m =>
      spatialTrialSpinRow c τ hE hR hmK hC hK t u d (y.1.1, atSpatial c y.1.2 y.2)) =ᵐ[
      (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))]
      fun y => ∑ e, ∫ z : Shell n × Space3,
        cis (-(t * (E y.1.1 + (∑ i, ‖z.1 i‖) +
          (‖z.2‖ + ‖trialPairTotal c y.1.2 z.1 - z.2‖)))) *
          (K d e (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
            u e (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2))) ∂(volume : Measure (Shell n)).prod volume := by
  let F (e : Spins ((n+1)+1)) := spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) t (u e)
  have h := (spectatorOutgoing_preserving c τ (m := m)).quasiMeasurePreserving.ae
    (Lp.coeFn_finsetSum Finset.univ F)
  have hi := ae_all_iff.mpr fun e =>
    spatialTrialSpectatorRow_ae_eq c τ hE hR (hmK d e) (hC d e) (hK d e) t (u e)
  filter_upwards [h, hi] with y hy hiy
  rw [spatialTrialSpinRow_apply]
  change (∑ e, F e) (spectatorOutgoing c y) = _
  rw [hy, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => hiy e

end QG.Scalar.Scattering
