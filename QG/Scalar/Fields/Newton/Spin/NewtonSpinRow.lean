import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

/-! The zero-time active-spin row on separable spectator inputs. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

set_option autoImplicit false

private abbrev spinVolume (j : ℕ) : Measure (Shell j) := volume
private abbrev spinBlock (j : ℕ) := Lp (EuclideanSpace ℂ (Spins j)) 2 (spinVolume j)
private abbrev spinUnitMeasure : Measure Unit := Measure.dirac ()

private theorem spinUnitPair_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] :
    MeasurePreserving (Prod.mk () : X → Unit × X) μ (spinUnitMeasure.prod μ) :=
  ⟨measurable_const.prodMk measurable_id, (Measure.dirac_prod ()).symm⟩

private theorem spinUnitSnd_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] : MeasurePreserving (Prod.snd : Unit × X → X) (spinUnitMeasure.prod μ) μ :=
  measurePreserving_snd

private def spinUnitLift (j : ℕ) : spinBlock j →ₗᵢ[ℂ] TrialActiveSpinL2 spinUnitMeasure j :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (spinUnitSnd_preserving (spinVolume j))

private def spinUnitRead (j : ℕ) : TrialActiveSpinL2 spinUnitMeasure j →ₗᵢ[ℂ] spinBlock j :=
  Lp.compMeasurePreservingₗᵢ ℂ (Prod.mk ()) (spinUnitPair_preserving (spinVolume j))

variable (c : Constants) {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "unitRow" => spatialTrialActiveSpinRow c spinUnitMeasure
  (E := fun _ => 0) measurable_const hR hmK hC hK 0

/-- The active one-block row, obtained by lifting to a unit-mass spectator
and reading the result at that spectator. -/
def newtonSpinRow : spinBlock ((n+1)+1) →L[ℂ] spinBlock (m+1) :=
  (spinUnitRead (m+1)).toContinuousLinearMap.comp
    ((unitRow).comp (spinUnitLift ((n+1)+1)).toContinuousLinearMap)

/-- The active row has the same norm price as the row with spectators. -/
theorem newtonSpinRow_norm_le : ‖newtonSpinRow c hR hmK hC hK‖ ≤
    Real.sqrt (Fintype.card (Spins (m+1))) *
      (Fintype.card (Spins ((n+1)+1)) * Real.sqrt (spatialTrialRowPrice m n R C)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖spinUnitRead (m+1) (unitRow (spinUnitLift ((n+1)+1) u))‖ ≤ _
  rw [LinearIsometry.norm_map, ← (spinUnitLift ((n+1)+1)).norm_map u]
  exact ((unitRow).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (spatialTrialActiveSpinRow_norm_le c spinUnitMeasure measurable_const hR hmK hC hK 0)
    (norm_nonneg _))

private def spinColumn (u : spinBlock ((n+1)+1)) (d : Spins (m+1)) (y : Space3 × Shell m) : ℂ :=
  ∑ e, ∫ z : Shell n × Space3,
    K d e (atSpatial c y.1 y.2, atSpatial c y.1 (Fin.snoc z.1 z.2)) *
      u (atSpatial c y.1 (Fin.snoc z.1 z.2)) e ∂(spinVolume n).prod volume

private theorem newtonSpinRow_column_ae (u : spinBlock ((n+1)+1)) (d : Spins (m+1)) :
    (fun y : Space3 × Shell m => newtonSpinRow c hR hmK hC hK u (atSpatial c y.1 y.2) d)
      =ᵐ[(trialSpatialMeasure c).prod (spinVolume m)] spinColumn c (K := K) u d := by
  let lifted := spinUnitLift ((n+1)+1) u
  have hChart := (trialSpatialChart_measurePreserving c m).quasiMeasurePreserving
  have hRead := hChart.ae (Lp.coeFn_compMeasurePreserving (unitRow lifted)
    (spinUnitPair_preserving (spinVolume (m+1))))
  have hEmbed := ((spinUnitPair_preserving (trialSpatialMeasure c)).prod
    (MeasurePreserving.id (spinVolume m))).quasiMeasurePreserving
  have hRow := hEmbed.ae (spatialTrialActiveSpinRow_ae_eq c spinUnitMeasure (E := fun _ => 0) measurable_const
    hR hmK hC hK 0 lifted d)
  have hLift := (spectatorIncoming_preserving c spinUnitMeasure (n := n)).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving u (spinUnitSnd_preserving (spinVolume ((n+1)+1))))
  have hFiber := hEmbed.ae ((quasiMeasurePreserving_fst (ν := spinVolume m)).ae
    (ae_ae_of_ae_prod hLift))
  filter_upwards [hRead, hRow, hFiber] with y hyRead hyRow hyLift
  change spinUnitRead (m+1) (unitRow lifted) (atSpatial c y.1 y.2) =
    unitRow lifted ((), atSpatial c y.1 y.2) at hyRead
  change spinUnitRead (m+1) (unitRow lifted) (atSpatial c y.1 y.2) d = _
  simp only [Prod.map, id_eq] at hyRow
  rw [hyRead, hyRow]
  unfold spinColumn
  apply Finset.sum_congr rfl
  intro e _
  apply integral_congr_ae
  filter_upwards [hyLift] with z hz
  change lifted ((), atSpatial c y.1 (Fin.snoc z.1 z.2)) =
    u (atSpatial c y.1 (Fin.snoc z.1 z.2)) at hz
  simp only [hz, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul]

/-- A separable spectator function factors out of the zero-time row. The
assumed product representation is only an almost-everywhere equality. -/
theorem newtonSpinRow_factor_ae {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
    {E : S → ℝ} (hE : Measurable E) (f : S → ℂ) (u : spinBlock ((n+1)+1))
    (v : TrialActiveSpinL2 τ ((n+1)+1))
    (hv : (⇑v) =ᵐ[τ.prod (spinVolume ((n+1)+1))] fun z => f z.1 • u z.2) :
    (⇑(spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 v)) =ᵐ[τ.prod (spinVolume (m+1))]
      fun z => f z.1 • newtonSpinRow c hR hmK hC hK u z.2 := by
  let ρ := (τ.prod (trialSpatialMeasure c)).prod (spinVolume m)
  let e := spectatorOutgoing c (S := S) (m := m)
  have hOut := spectatorOutgoing_preserving c τ (m := m)
  have hFact : ∀ᵐ y ∂ρ,
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 v (e y) =
        f (e y).1 • newtonSpinRow c hR hmK hC hK u (e y).2 := by
    have hIn := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae hv
    have hFiber := (quasiMeasurePreserving_fst (ν := spinVolume m)).ae (ae_ae_of_ae_prod hIn)
    have hRow := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK 0 v)
    have hProject := (quasiMeasurePreserving_snd (μ := τ)
      (ν := (trialSpatialMeasure c).prod (spinVolume m))).comp
      (measurePreserving_prodAssoc τ (trialSpatialMeasure c) (spinVolume m)).quasiMeasurePreserving
    have hBlock := hProject.ae (ae_all_iff.mpr (newtonSpinRow_column_ae c hR hmK hC hK u))
    filter_upwards [hFiber, hRow, hBlock] with y hyFiber hyRow hyBlock
    ext d
    change spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 v (y.1.1, atSpatial c y.1.2 y.2) d =
      f y.1.1 * newtonSpinRow c hR hmK hC hK u (atSpatial c y.1.2 y.2) d
    rw [hyRow d, show newtonSpinRow c hR hmK hC hK u (atSpatial c y.1.2 y.2) d =
      spinColumn c (K := K) u d (y.1.2, y.2) from hyBlock d]
    unfold spinColumn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hyFiber] with z hz
    have hzComponent : v (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) a =
        f y.1.1 * u (atSpatial c y.1.2 (Fin.snoc z.1 z.2)) a :=
      congrArg (fun w : EuclideanSpace ℂ (Spins ((n+1)+1)) => w a) hz
    simp only [hzComponent, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul]
    ring
  filter_upwards [(hOut.symm e).quasiMeasurePreserving.ae hFact] with y hy
  simpa only [e.apply_symm_apply] using hy

end QG.Scalar.Fields
