import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianAdjoint

/-! The zero-time Wick row has its conjugate-transposed adjoint on the
same Cartesian carriers, including arbitrary measured spectators. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorOutgoing spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialShellSnoc from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "vol" j => (volume : Measure (Shell j))

private def trialSpectatorPullback (j : ℕ) :
    Lp ℂ 2 (τ.prod (vol (j+1))) →ₗᵢ[ℂ] Lp ℂ 2 ((σ).prod (vol j)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (spectatorOutgoing c (m := j))
    (spectatorOutgoing_preserving c τ)

private theorem trialSpectatorPullback_ae (j : ℕ) (u : Lp ℂ 2 (τ.prod (vol (j+1)))) :
    (trialSpectatorPullback c τ j u : _ → ℂ) =ᵐ[(σ).prod (vol j)]
      fun z => u (z.1.1, atSpatial c z.1.2 z.2) :=
  Lp.coeFn_compMeasurePreserving u (spectatorOutgoing_preserving c τ)

private def trialReducedDensity (K : Shell (m+1) × Shell ((n+1)+1) → ℂ)
    (b : S × Space3) (z : Shell m × Shell (n+1)) : ℂ :=
  K (atSpatial c b.2 z.1, atSpatial c b.2 z.2)

include hR hmK hC hK in
omit [SFinite τ] [MeasurableSpace S] in
private theorem trialReducedDensity_memLp (b : S × Space3) :
    MemLp (trialReducedDensity c K b) 2 ((vol m).prod (vol (n+1))) := by
  let e : Shell m × (Shell n × Space3) ≃ᵐ Shell m × Shell (n+1) :=
    (MeasurableEquiv.refl (Shell m)).prodCongr (trialShellSnoc n)
  have he : MeasurePreserving e ((vol m).prod ((vol n).prod volume)) ((vol m).prod (vol (n+1))) :=
    (MeasurePreserving.id (vol m)).prod (shell_snoc_volume_preserving n)
  have hp := (spatialTrialCoefficient_HilbertSchmidt c hR hmK hC hK b.2).1
  have hs := hp.comp_measurePreserving (he.symm e)
  refine hs.ae_eq (Eventually.of_forall fun z => ?_)
  change trialReducedDensity c K b (e (e.symm z)) = _
  rw [e.apply_symm_apply]

include hE hR hmK hC hK in
private theorem trialSpectatorPullback_row (u : Lp ℂ 2 (τ.prod (vol ((n+1)+1)))) :
    (trialSpectatorPullback c τ m (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u) : _ → ℂ)
      =ᵐ[(σ).prod (vol m)] fun z => ∫ l : Shell (n+1),
        trialReducedDensity c K z.1 (z.2,l) *
          trialSpectatorPullback c τ (n+1) u (z.1,l) ∂(vol (n+1)) := by
  have h := (trialSpectatorPullback_ae c τ m _).trans
    (spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK 0 u)
  have hi := (quasiMeasurePreserving_fst (ν := vol m)).ae
    (ae_ae_of_ae_prod (trialSpectatorPullback_ae c τ (n+1) u))
  filter_upwards [h, hi] with z hz hi
  rw [hz, ← (shell_snoc_volume_preserving n).integral_comp (trialShellSnoc n).measurableEmbedding]
  apply integral_congr_ae
  have he := (shell_snoc_volume_preserving n).quasiMeasurePreserving.ae hi
  filter_upwards [he] with l hl
  change trialSpectatorPullback c τ (n+1) u (z.1,Fin.snoc l.1 l.2) =
    u (z.1.1, atSpatial c z.1.2 (Fin.snoc l.1 l.2)) at hl
  simp [trialReducedDensity, hl, cis]

/-- The adjoint reverses the active lists and conjugates the coefficient.
It acts on the full Cartesian spaces with the original spectator measure. -/
theorem spatialTrialSpectatorRow_adjoint {m n : ℕ}
    {K : Shell ((m+1)+1) × Shell ((n+1)+1) → ℂ}
    (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hmJ : Measurable (trialReverseKernel K))
    (hCJ : ∀ z, ‖trialReverseKernel K z‖ ≤ C)
    (hJ : ∀ {z}, trialReverseKernel K z ≠ 0 →
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R)) :
    (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0).adjoint =
      spatialTrialSpectatorRow c τ hE hR hmJ hCJ hJ 0 := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  rw [← (trialSpectatorPullback c τ (n+1)).inner_map_map,
    ← (trialSpectatorPullback c τ (m+1)).inner_map_map]
  exact trialFibre_inner (K := trialReducedDensity c K)
    (Eventually.of_forall (trialReducedDensity_memLp c hR hmK hC hK))
    (trialSpectatorPullback_row c τ hE hR hmK hC hK u)
    (trialSpectatorPullback_row c τ hE hR hmJ hCJ hJ v)

end QG.Scalar.Scattering
