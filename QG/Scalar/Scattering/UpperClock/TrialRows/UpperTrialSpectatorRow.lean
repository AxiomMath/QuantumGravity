import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

/-! Compact trial rows with an arbitrary measured space of unchanged spectators. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private trialIncomingChart trialIncomingChart_preserving
  spatialTrialRowPrice_nonneg spatialTrialEnergy_measurable from
    QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

variable {S : Type*} [MeasurableSpace S]

private def trialSpectatorChart {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : Space3 × A ≃ᵐ B) : (S × Space3) × A ≃ᵐ S × B :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl S).prodCongr e)

private theorem trialSpectatorChart_preserving {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (c : Constants) (τ : Measure S) [SFinite τ]
    {μ : Measure A} [SFinite μ] {ν : Measure B} {e : Space3 × A ≃ᵐ B}
    (he : MeasurePreserving e ((trialSpatialMeasure c).prod μ) ν) :
    MeasurePreserving (trialSpectatorChart e)
      ((τ.prod (trialSpatialMeasure c)).prod μ) (τ.prod ν) :=
  ((MeasurePreserving.id τ).prod he).comp (measurePreserving_prodAssoc τ _ μ)

section Spectators

variable (c : Constants) (τ : Measure S) [SFinite τ] {m n : ℕ} {R C : ℝ}
variable {E : S → ℝ} {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "μ" => (volume : Measure (Shell n))
local notation "νout" => (volume : Measure (Shell m))

private def spectatorIncoming := trialSpectatorChart (S := S) (trialIncomingChart c n)
private def spectatorOutgoing := trialSpectatorChart (S := S) (trialSpatialChart c m)

private theorem spectatorIncoming_preserving :
    MeasurePreserving (spectatorIncoming c (S := S) (n := n))
      ((σ).prod ((μ).prod (volume : Measure Space3)))
      (τ.prod (volume : Measure (Shell ((n+1)+1)))) :=
  trialSpectatorChart_preserving c τ (trialIncomingChart_preserving c n)

private theorem spectatorOutgoing_preserving :
    MeasurePreserving (spectatorOutgoing c (S := S) (m := m))
      ((σ).prod νout) (τ.prod (volume : Measure (Shell (m+1)))) :=
  trialSpectatorChart_preserving c τ (trialSpatialChart_measurePreserving c m)

private def spectatorIncomingLp :=
  Lp.compMeasurePreservingₗᵢ ℂ (spectatorIncoming c) (spectatorIncoming_preserving c τ (n := n))
    (E := ℂ) (p := 2)

private def spectatorOutgoingLp :=
  Lp.compMeasurePreservingₗᵢ ℂ (spectatorOutgoing c (m := m)).symm
    ((spectatorOutgoing_preserving c τ).symm (spectatorOutgoing c (m := m))) (E := ℂ) (p := 2)

private def spectatorPairTotal (z : (S × Space3) × Shell n) :=
  trialPairTotal c z.1.2 z.2

private def spectatorEnergy (E : S → ℝ) (z : (S × Space3) × Shell n) :=
  E z.1.1 + ∑ i, ‖z.2 i‖

private def spectatorCoefficient (K : Shell (m+1) × Shell ((n+1)+1) → ℂ)
    (z : (S × Space3) × (Shell m × (Shell n × Space3))) :=
  spatialTrialCoefficient c K z.1.2 z.2

private theorem spectatorPairTotal_measurable : Measurable (spectatorPairTotal c (S := S) (n := n)) :=
  (trialPairTotal_measurable c n).comp (measurable_fst.snd.prodMk measurable_snd)

include hE in
private theorem spectatorEnergy_measurable :
    Measurable (spectatorEnergy (n := n) E) := by
  unfold spectatorEnergy
  apply Measurable.add
  · exact hE.comp measurable_fst.fst
  · exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).norm

include hmK in
private theorem spectatorCoefficient_measurable :
    Measurable (spectatorCoefficient c (S := S) K) :=
  (spatialTrialCoefficient_measurable c hmK).comp (measurable_fst.snd.prodMk measurable_snd)

include hR hmK hC hK in
omit [SFinite τ] in
private theorem spectatorCoefficient_bound :
    ∀ᵐ b ∂σ, MemLp (fun z => spectatorCoefficient c K (b,z)) 2
      ((νout).prod ((μ).prod (volume : Measure Space3))) ∧
    (∫ z, ‖spectatorCoefficient c K (b,z)‖^2 ∂(νout).prod ((μ).prod (volume : Measure Space3))) ≤
      spatialTrialRowPrice m n R C :=
  Eventually.of_forall fun b => spatialTrialCoefficient_HilbertSchmidt c hR hmK hC hK b.2

private def spectatorDirect (t : ℝ) :=
  spatialTrialDirectOperator σ μ νout (spectatorPairTotal_measurable c)
    (spectatorEnergy_measurable hE) (spectatorCoefficient_measurable c hmK)
    (spectatorCoefficient_bound c τ hR hmK hC hK) (spatialTrialRowPrice_nonneg m n R C) t

/-- At each spectator configuration the row acts on the active lists at
their common momentum. The spectator phase uses the sum of wave-vector
lengths in physical applications. -/
def spatialTrialSpectatorRow (t : ℝ) :
    Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1)))) →L[ℂ]
      Lp ℂ 2 (τ.prod (volume : Measure (Shell (m+1)))) :=
  (spectatorOutgoingLp c τ).toContinuousLinearMap.comp
    ((spectatorDirect c τ hE hR hmK hC hK t).comp
      (spectatorIncomingLp c τ).toContinuousLinearMap)

theorem spatialTrialSpectatorRow_norm_le (t : ℝ) :
    ‖spatialTrialSpectatorRow c τ hE hR hmK hC hK t‖ ≤
      Real.sqrt (spatialTrialRowPrice m n R C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  change ‖spectatorOutgoingLp c τ (spectatorDirect c τ hE hR hmK hC hK t
    (spectatorIncomingLp c τ u))‖ ≤ _
  rw [LinearIsometry.norm_map]
  have hb := spatialTrialDirectOperator_norm_le σ μ νout (spectatorPairTotal_measurable c)
    (spectatorEnergy_measurable hE) (spectatorCoefficient_measurable c hmK)
    (spectatorCoefficient_bound c τ hR hmK hC hK) (spatialTrialRowPrice_nonneg m n R C) t
  calc
    ‖spectatorDirect c τ hE hR hmK hC hK t (spectatorIncomingLp c τ u)‖
      ≤ ‖spectatorDirect c τ hE hR hmK hC hK t‖ * ‖spectatorIncomingLp c τ u‖ :=
        (spectatorDirect c τ hE hR hmK hC hK t).le_opNorm _
    _ ≤ _ := by
      rw [LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg u)

/-- Dispersion holds for arbitrary joint vectors of active legs and
spectators, with the same bound for every spectator measure. -/
theorem spatialTrialSpectatorRow_tendsto (ϑ : Cutoff)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1))))) :
    Tendsto (fun t => spatialTrialSpectatorRow c τ hE hR hmK hC hK t u)
      (cocompact ℝ) (𝓝 0) := by
  have h := spatialTrialDirectOperator_tendsto σ μ νout (spectatorPairTotal_measurable c)
    (spectatorEnergy_measurable hE) (spectatorCoefficient_measurable c hmK)
    (spectatorCoefficient_bound c τ hR hmK hC hK) ϑ (spatialTrialRowPrice_nonneg m n R C)
    (spectatorIncomingLp c τ u)
  have h' := ((spectatorOutgoingLp c τ (m := m)).continuous.tendsto 0).comp h
  rw [map_zero] at h'
  exact h'.congr' (Eventually.of_forall fun _ => rfl)

theorem spatialTrialSpectatorRow_ae_eq (t : ℝ)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1))))) :
    (fun y : (S × Space3) × Shell m =>
      spatialTrialSpectatorRow c τ hE hR hmK hC hK t u (y.1.1, atSpatial c y.1.2 y.2))
      =ᵐ[(σ).prod νout] fun y => ∫ z : Shell n × Space3,
        cis (-(t * (E y.1.1 + (∑ i, ‖z.1 i‖) +
          (‖z.2‖ + ‖trialPairTotal c y.1.2 z.1 - z.2‖)))) *
          (K (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
            u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2))) ∂(μ).prod volume := by
  let e := spectatorOutgoing c (S := S) (m := m)
  let he := spectatorOutgoing_preserving c τ (m := m)
  let v := spectatorDirect c τ hE hR hmK hC hK t (spectatorIncomingLp c τ u)
  have hv := he.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (he.symm e))
  have hu := Lp.coeFn_compMeasurePreserving u (spectatorIncoming_preserving c τ)
  have ha := spatialTrialDirectOperator_ae_eq σ μ νout (spectatorPairTotal_measurable c)
    (spectatorEnergy_measurable hE) (spectatorCoefficient_measurable c hmK)
    (spectatorCoefficient_bound c τ hR hmK hC hK) (spatialTrialRowPrice_nonneg m n R C)
    t (spectatorIncomingLp c τ u)
  filter_upwards [hv, ha, quasiMeasurePreserving_fst (ν := νout) |>.ae (ae_ae_of_ae_prod hu)]
    with y hyv hya hyu
  change spatialTrialSpectatorRow c τ hE hR hmK hC hK t u (e y) = _
  have hvy : spatialTrialSpectatorRow c τ hE hR hmK hC hK t u (e y) = v y := by
    change Lp.compMeasurePreserving e.symm (he.symm e) v (e y) = v y
    exact hyv.trans (congrArg v (e.symm_apply_apply y))
  change v y = spatialTrialDirectColumn μ (spectatorPairTotal c) (spectatorEnergy E)
    (spectatorCoefficient c K) (spectatorIncomingLp c τ u) t y at hya
  rw [hvy, hya]
  apply integral_congr_ae
  filter_upwards [hyu] with z hz
  change spectatorIncomingLp c τ u (y.1,z) =
    u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
  simp only [spectatorEnergy,
    spectatorPairTotal, spectatorCoefficient, spatialTrialCoefficient, hz]

end Spectators

/-- The action on labelled inactive spectators has the free phase of
the full Cartesian incoming occupation. -/
theorem spatialTrialSpectatorRow_free_ae_eq (c : Constants) {m n d : ℕ} {R C : ℝ}
    (τ : Measure (Shell d)) [SFinite τ]
    {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (t : ℝ) (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell ((n+1)+1))))) :
    (fun y : (Shell d × Space3) × Shell m =>
      spatialTrialSpectatorRow c τ
        (E := fun k : Shell d => ∑ i, ‖k i‖)
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).norm) hR hmK hC hK t u (y.1.1, atSpatial c y.1.2 y.2)) =ᵐ[
      (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))]
      fun y => ∫ z : Shell n × Space3,
        forward c.hbar t (freeTotal c.hbar
          (Fin.append y.1.1 (atSpatial c y.1.2 (Fin.snoc z.1 z.2)))).1 *
          (K (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) *
          u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)))
        ∂(volume : Measure (Shell n)).prod volume := by
  have hE : Measurable (fun k : Shell d => ∑ i, ‖k i‖) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).norm
  apply (spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t u).trans
  refine Eventually.of_forall fun y => integral_congr_ae <| Eventually.of_forall fun z => ?_
  dsimp only
  congr 1
  have ha (p : Shell d) (k : Shell ((n+1)+1)) :
      (freeTotal c.hbar (Fin.append p k)).1 =
        c.hbar * (∑ i, ‖p i‖) + (freeTotal c.hbar k).1 := by
    simp only [Boson.freeTotal_time, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.mul_sum]
  rw [ha, trialCartesianEnergy, ← mul_add]
  have h (w : ℝ) : t * (c.hbar * w) / c.hbar = t*w := by
    field_simp [c.quantum.ne']
  simp only [forward, cis, h, Complex.ofReal_neg, mul_neg, neg_mul, add_assoc]

end QG.Scalar.Scattering
