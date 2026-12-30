import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianKernelAdd

/-! Scalar multiplication of the conserving density commutes with
the spectator integration and the full occupation sum. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private trialReducedDensity from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorAdjoint
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private compressRow from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

section Spectator

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {m n : ℕ} {R C B : ℝ} {E : S → ℝ} (hE : Measurable E) (hR : 0 ≤ R)
    {K J : Shell (m+1) × Shell (n+1+1) → ℂ} (hmK : Measurable K) (hmJ : Measurable J)
    (hbK : ∀ z, ‖K z‖ ≤ C) (hbJ : ∀ z, ‖J z‖ ≤ B)
    (hsK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hsJ : ∀ {z}, J z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (β : ℂ)

private theorem trialSpectatorRow_smul (h : ∀ z, J z = β * K z) :
    spatialTrialSpectatorRow c τ hE hR hmJ hbJ hsJ 0 =
      β • spatialTrialSpectatorRow c τ hE hR hmK hbK hsK 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [smul_apply, inner_smul_right]
  rw [(spatialTrialSpectatorRow_pairing c τ hE hR hmJ hbJ hsJ v u).2,
    (spatialTrialSpectatorRow_pairing c τ hE hR hmK hbK hsK v u).2]
  simp only [trialReducedDensity, h]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

end Spectator

section Spin

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {m n : ℕ} {R C B : ℝ} {E : S → ℝ} (hE : Measurable E) (hR : 0 ≤ R)
    {K J : Spins (m+1) → Spins (n+1+1) → Shell (m+1) × Shell (n+1+1) → ℂ}
    (hmK : ∀ d e, Measurable (K d e)) (hmJ : ∀ d e, Measurable (J d e))
    (hbK : ∀ d e z, ‖K d e z‖ ≤ C) (hbJ : ∀ d e z, ‖J d e z‖ ≤ B)
    (hsK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hsJ : ∀ d e {z}, J d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (β : ℂ) (h : ∀ d e z, J d e z = β * K d e z)

include h in
private theorem spatialTrialSpinRow_smul :
    spatialTrialSpinRow c τ hE hR hmJ hbJ hsJ 0 =
      β • spatialTrialSpinRow c τ hE hR hmK hbK hsK 0 := by
  ext u d : 2
  simp only [smul_apply, PiLp.smul_apply, spatialTrialSpinRow_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact DFunLike.congr_fun (trialSpectatorRow_smul c τ hE hR (hmK d e) (hmJ d e)
    (hbK d e) (hbJ d e) (hsK d e) (hsJ d e) β (h d e)) (u e)

include h in
private theorem spatialTrialActiveSpinRow_smul :
    spatialTrialActiveSpinRow c τ hE hR hmJ hbJ hsJ 0 =
      β • spatialTrialActiveSpinRow c τ hE hR hmK hbK hsK 0 := by
  unfold spatialTrialActiveSpinRow
  rw [spatialTrialSpinRow_smul c τ hE hR hmK hmJ hbK hbJ hsK hsJ β h,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

end Spin

section Annular

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  {V : Set Space3} (hV : MeasurableSet V) {o i : ℕ} {r L A B : ℝ}
  (hr : 1 ≤ r) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
  {T U : TrialAnnularRowFamily V o i}
  (hT : ∀ s d, ‖T s d‖ ≤ A) (hU : ∀ s d, ‖U s d‖ ≤ B)
  (β : ℂ)

set_option maxHeartbeats 800000 in
private theorem trialAnnularSeries_smul (h : ∀ s d, U s d = β • T s d) :
    trialAnnularSeries F hV o i hr hL hB U hU =
      β • trialAnnularSeries F hV o i hr hL hA T hT := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply]
  have hT' := (trialAnnularSeries_hasSum F hV o i hr hL hA T hT v).const_smul β
  have hU' := trialAnnularSeries_hasSum F hV o i hr hL hB U hU v
  apply hU'.unique
  apply hT'.congr_fun
  intro z
  dsimp only [trialAnnularCutSlice]
  split_ifs with hz
  · simp only [h, trialAnnularFockSlice, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_apply]
    exact smul_comm _ _ _
  · simp only [zero_apply, smul_zero]

end Annular

section Fock

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {m n : ℕ} {R C B : ℝ} (hR : 0 ≤ R)
    {K J : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hmK : ∀ d e, Measurable (K d e)) (hmJ : ∀ d e, Measurable (J d e))
    (hbK : ∀ d e z, ‖K d e z‖ ≤ C) (hbJ : ∀ d e z, ‖J d e z‖ ≤ B)
    (hsK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hsJ : ∀ d e {z}, J d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (β : ℂ)

set_option maxHeartbeats 1400000 in
/-- Scaling a conserving active density scales the full physical
operator with the same count cut and all spectator occupations. -/
theorem trialWindowedCartesianFockSeries_smul (h : ∀ d e z, J d e z = β * K d e z) :
    trialWindowedCartesianFockSeries x hV hR hmJ hbJ hsJ hr hL f 0 =
      β • trialWindowedCartesianFockSeries x hV hR hmK hbK hsK hr hL f 0 := by
  let W := trialAnnularCountWindow x.F hV f r
  let TK := trialCartesianFockSeries x.F hV c hR hmK hbK hsK hr hL 0
  let TJ := trialCartesianFockSeries x.F hV c hR hmJ hbJ hsJ hr hL 0
  have hSeries : TJ = β • TK := by
    unfold TJ TK trialCartesianFockSeries
    apply trialAnnularSeries_smul
    intro s d
    unfold trialCartesianAnnularRow
    rw [spatialTrialActiveSpinRow_smul c _ _ hR hmK hmJ hbK hbJ hsK hsJ β h]
    simp only [trialAnnularChangedLegRow, compressRow, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
  change W*TJ*W = β • (W*TK*W)
  rw [hSeries, mul_smul_comm, smul_mul_assoc]

end Fock

end QG.Scalar.Scattering
