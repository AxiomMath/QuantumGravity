import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredSynthesisCore

/-! Exact rest-column synthesis of the outgoing number-changing core action. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel BoundedFibreKernel

open private mixedMeasuredSynthesis_core_exits mixedMeasuredSynthesis_lifted_zero
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredSynthesisCore
set_option maxHeartbeats 1600000

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

namespace BoundedFibreKernel
open private columnPairApply integrable_columnPair
  from QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnPairing

private theorem mixedMeasuredSynthesis_pair_zero (n : ℕ) (v : RestHilbert.E) (hv : v n = 0)
    (f : Lp ℂ 2 angularPhase) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n)) (g : Lp E 2 angularPhase) :
    ⟪v, columnPair angularPhase (((fixedTotalRestColumnInclusion n).comp L).compLp g) f⟫_ℂ = 0 := by
  let C := ((fixedTotalRestColumnInclusion n).comp L).compLp g
  change (innerSL ℂ v) (∫ a, f a • C a ∂angularPhase) = 0
  rw [← (innerSL ℂ v).integral_comp_comm (integrable_columnPair angularPhase C f),
    ← integral_zero (G := ℂ) (μ := angularPhase)]
  apply integral_congr_ae
  filter_upwards [((fixedTotalRestColumnInclusion n).comp L).coeFn_compLp g] with a ha
  change C a = _ at ha
  have hz : v n = (0 : fixedTotalOccupation n (1,0) unitOccupationTotal_future) := hv
  rw [innerSL_apply_apply, inner_smul_right, ha, ContinuousLinearMap.comp_apply,
    inner_fixedTotalRestColumnInclusion, hz, (fixedTotalRestShapeIsometry n).map_zero,
    inner_zero_left, mul_zero]

private theorem mixedMeasuredSynthesis_pair_total (A : CollisionData) (c : Constants)
    (P : futureCone) (hSum : Summable (fun n => ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖))
    (f : Lp ℂ 2 angularPhase) (v : RestHilbert.E) (k : ℕ) (hv : ∀ n ≠ k, v n = 0) :
    ⟪v, columnPair angularPhase (fixedTotalPhysicalMixedColumnLp A c P) f⟫_ℂ =
      ⟪v, columnPair angularPhase (fixedTotalPhysicalOrdinaryColumnTerm A c P k) f⟫_ℂ +
      ⟪v, columnPair angularPhase (fixedTotalPhysicalAddedColumnTerm A c P) f⟫_ℂ := by
  let L := (innerSL ℂ v).comp (columnPairApply angularPhase f)
  let C := fixedTotalPhysicalOrdinaryColumnTerm A c P
  change L ((∑' n, C n) + fixedTotalPhysicalAddedColumnTerm A c P) =
    L (C k) + L (fixedTotalPhysicalAddedColumnTerm A c P)
  rw [map_add, L.map_tsum (Summable.of_norm hSum), tsum_eq_single k]
  intro n hn
  exact mixedMeasuredSynthesis_pair_zero n v (hv n hn) f (mixedRestSpinAction n P)
    (ordinaryMixedRestColumnLp A c n P)

end BoundedFibreKernel

private theorem mixedMeasuredSynthesis_added (A : CollisionData) (c : Constants) (P : futureCone)
    (hRs : A.Rs ≤ 1/2) (u : FixedTotalOccupationSum P P.property) (v : RestHilbert.E) (k : ℕ)
    (hv : ∀ n ≠ k, v n = 0)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0)
    (f : Lp ℂ 2 angularPhase) (hf : ⇑f =ᵐ[angularPhase] fixedTotalMixedAngularWave (u 0)) :
    fixedTotalLifted (addedMarkBlock A c) P 0 k 0 (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property v)) =
      ⟪v, columnPair angularPhase (fixedTotalPhysicalAddedColumnTerm A c P) f⟫_ℂ := by
  by_cases hk : k = 1
  · subst k
    exact fixedTotalLifted_physicalMixedAdded_eq_columnPair A c P u v hMixed f hf hRs
  · rw [mixedMeasuredSynthesis_lifted_zero _ _ _ _ _
      (fixedTotalAddedMark_support A c 0 k (fun h => hk (congrArg Prod.snd h)) (by simp))]
    exact (mixedMeasuredSynthesis_pair_zero 1 v (hv 1 (fun h => hk h.symm)) f (mixedRestSpinAction 1 P)
      (markedPhysicalRestColumnLp A c P)).symm

/-- The positive-occupation output determined by the prescribed core form
is exactly the synthesis of the physical mixed exit column. -/
theorem fixedTotalPhysicalMixedColumn_synthesis (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) (hβB : ∀ t > 0, |β t| ≤ 1)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (P : futureCone)
    (hInt : ∀ N, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P P.property N)
    (hSum : Summable (fun n => ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖))
    (U : fixedTotalFiniteOccupations P P.property) (hU : ∀ n > 0, U.val n = 0)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (U.val 0) p i = 0)
    (f : Lp ℂ 2 angularPhase) (hf : ⇑f =ᵐ[angularPhase] fixedTotalMixedAngularWave (U.val 0))
    (Y : RestHilbert.E) (hY : Y 0 = 0)
    (hForm : ∀ v : fixedTotalFiniteOccupations P P.property, v.val 0 = 0 →
      ⟪v.val, fixedTotalOccupationSumUnitary P P.property Y⟫_ℂ =
        fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) U v) :
    Y = columnPair angularPhase (fixedTotalPhysicalMixedColumnLp A c P) f := by
  let Z := columnPair angularPhase (fixedTotalPhysicalMixedColumnLp A c P) f
  change Y = Z
  apply lp.ext
  funext k
  let w := Y k - Z k
  let v : RestHilbert.E := lp.single 2 k w
  have hv (n : ℕ) (hn : n ≠ k) : v n = 0 := lp.single_apply_ne _ _ _ hn
  suffices he : ⟪v, Y⟫_ℂ = ⟪v, Z⟫_ℂ by
    change ⟪lp.single 2 k w, Y⟫_ℂ = ⟪lp.single 2 k w, Z⟫_ℂ at he
    simp only [lp.inner_single_left] at he
    have hw : ⟪w, w⟫_ℂ = 0 := by
      change ⟪w, Y k - Z k⟫_ℂ = 0
      rw [inner_sub_right, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)
  let T := fixedTotalOccupationSumUnitary P P.property
  have hfin : T v ∈ fixedTotalFiniteOccupations P P.property :=
    (fixedTotalOccupationSumUnitary_finite_iff P P.property v).mpr
      ⟨k, fun n hn => hv n hn.ne'⟩
  let V : fixedTotalFiniteOccupations P P.property := ⟨T v, hfin⟩
  have hV (n : ℕ) (hn : n ≠ k) : V.val n = 0 := by
    change fixedTotalOccupationSumUnitary P P.property v n = 0
    have hz : v n = (0 : fixedTotalOccupation n (1,0) unitOccupationTotal_future) := hv n hn
    rw [fixedTotalOccupationSumUnitary_apply, hz]
    exact (fixedTotalOccupationUnitary n P P.property).map_zero
  change ⟪v,Y⟫_ℂ = ⟪v,columnPair angularPhase (fixedTotalPhysicalMixedColumnLp A c P) f⟫_ℂ
  rw [mixedMeasuredSynthesis_pair_total A c P hSum f v k hv,
    ← fixedTotalLifted_physicalMixedOrdinary_eq_columnPair A c k P U.val v hMixed f hf,
    ← mixedMeasuredSynthesis_added A c P hRs U.val v k hv hMixed f hf]
  by_cases hk : k = 0
  · subst k
    have hOrd : higherOrdinaryBlock A c univ 2 (2+0) = 0 := by
      simp [higherOrdinaryBlock]
    rw [mixedMeasuredSynthesis_lifted_zero _ _ _ _ _ hOrd,
      mixedMeasuredSynthesis_lifted_zero _ _ _ _ _
        (fixedTotalAddedMark_support A c 0 0 (by simp) (by simp))]
    change ⟪lp.single 2 0 w,Y⟫_ℂ = 0 + 0
    rw [lp.inner_single_left, hY, inner_zero_right, add_zero]
  · rw [← T.inner_map_map v Y]
    change ⟪V.val, T Y⟫_ℂ = _
    rw [hForm V (hV 0 (fun h => hk h.symm)),
      mixedMeasuredSynthesis_core_exits A c β hβ hβB hRatio hRs P hInt U V k
        (Nat.pos_of_ne_zero hk) hU hV hMixed]
    exact add_comm _ _

end QG.Scalar.Scattering
