import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass
import QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall

/-! Common physical value margins and a common completed residual ball
over a compact set of actual continuation dates. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private ordered_spatialDerivative_le_chart from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private scalarOnly_position_eq_zero from QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall
open private flatMetricValues freeMetricValues auxValueMap values_affine
  from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

/-- From the zeroth jet in the continuation's compact-date chart, every
ordered positive spatial derivative up to the specified order has one
common Lebesgue L² bound. -/
theorem continuation_centre_auxiliary_spatialDerivative_bound_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ q : AuxiliarySlot, ∀ l : List Axis, 0 < l.length → l.length ≤ N →
      MemLp (spatialDerivative (auxiliarySlot (A.a t) q) l) 2 volume ∧
        lpNorm (spatialDerivative (auxiliarySlot (A.a t) q) l) 2 volume ≤ C := by
  let s := max 4 N
  obtain ⟨d,hd,B,hB⟩ := A.stationary K hK s
  refine ⟨max 0 (B 0),le_max_left _ _,fun t ht q l hl hlen => ?_⟩
  obtain ⟨solve,hsolve,hchart⟩ := (hB t ht).2.2.2 (le_max_left _ _)
  have hy := (A.lift t).2.1
  have hb := (hchart (A.y t) hy (by simpa only [sub_self, xNorm_zero] using hd)).2.2
    (0 : Amp) x_zero (by simp only [xNorm_zero, zero_le_one]) 0
  have hzero : jetAux (fun h : ℝ => solve (A.y t + h • (0 : Amp))) 0 = A.a t := by
    simp only [jetAux, iteratedDeriv_zero, zero_smul, add_zero, hsolve]
  rw [hzero] at hb
  have he := (ordered_spatialDerivative_le_chart (auxiliarySlot_mem (A.a t) q) l hl
    ((hlen.trans (le_max_right 4 N)).trans (Nat.le_succ s))).trans hb.2
  have hmem : MemLp (spatialDerivative (auxiliarySlot (A.a t) q) l) 2 volume :=
    continuation_centre_auxiliary_spatialDerivative_memLp_two A t q l hl
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
    ((ENNReal.toReal_ofReal hb.1).symm ▸ le_max_right _ _)

/-- The actual center representatives have a common order-six auxiliary
norm on the compact date set. -/
theorem continuation_centre_auxiliary_dirichletValue_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ U : AuxiliarySlot → ScalarCompletion 6, ‖U‖ ≤ C ∧
      ∀ (q : AuxiliarySlot) (x : Space3), dirichletValue 4 (U q) x = auxiliarySlot (A.a t) q x := by
  obtain ⟨C,hC,h⟩ := continuation_centre_auxiliary_spatialDerivative_bound_on_compact A hK 7
  let M := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C
  have hM : 0 ≤ M := by positivity
  refine ⟨M,hM,fun t ht => ?_⟩
  obtain ⟨_,_,_,_,_,hs,_⟩ := A.lift t
  choose U hU he using fun q => exists_dirichletValue_of_spatial_jets 4 (auxiliarySlot (A.a t) q)
    (hs.regular _ (auxiliarySlot_mem (A.a t) q)).1 (hs.dirichlet _ (auxiliarySlot_mem (A.a t) q))
    hC (h t ht q)
  exact ⟨U,(pi_norm_le_iff_of_nonneg hM).mpr hU,he⟩

/-- The true conformal centre has determinant at least one, and the
compact-date chart controls the complete ADM value vector uniformly in space. -/
theorem continuation_centre_value_margin_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ R, ∀ t ∈ K, ∀ x, let V := baseDensityValues units (A.y t) (A.a t) x
      ‖V.coords‖ ≤ R ∧ 1 ≤ V.metric.det := by
  obtain ⟨C,hC,h⟩ := continuation_centre_auxiliary_dirichletValue_on_compact A hK
  let B := ‖dirichletValue 4‖ * C
  have hB : 0 ≤ B := by positivity
  let R := ‖flatMetricValues‖ + ‖auxValueMap‖ * B
  refine ⟨R,fun t ht x => ?_⟩
  obtain ⟨U,hU,hu⟩ := h t ht
  obtain ⟨hscalar,hy,_,hφ,_,hs,_⟩ := A.lift t
  have hfree : freeMetricValues (A.y t) x = 0 := by
    simp only [freeMetricValues, scalarOnly_position_eq_zero hscalar, Pi.zero_apply, mul_zero]
    rfl
  have hv := values_affine hy hy (fun _ => A.a t) 0 x
  dsimp only at hv
  rw [zero_smul, add_zero, zero_smul, add_zero, hfree, add_zero] at hv
  have hn : ‖fun q => auxiliarySlot (A.a t) q x‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro q
    rw [← hu q x]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (((dirichletValue 4).le_opNorm (U q)).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm U q).trans hU) (norm_nonneg _)))
  refine ⟨?_,?_⟩
  · rw [hv]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _)
      ((auxValueMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))))
  · obtain ⟨hm,_,_,_⟩ := conformal_stationary_geometry hs hscalar
      (fun x => (hφ x).1) (fun x => Real.sqrt_nonneg _)
    have hfloor := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
    change 1 ≤ ((Energy.data (A.y t)).metric units (Energy.potentials (A.a t)) x).det
    rw [Energy.metric_data, hm, Energy.conformalMetric, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one, ← pow_mul]
    exact one_le_pow₀ hfloor

/-- The canonical strong residuals at all actual entrances on the compact
date set share one completed ball and one positive determinant interval. -/
theorem continuationCentre_phaseSixStrongResidual_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ t ∈ K,
        (∀ z ∈ Metric.ball (0 : StrongPhaseSixParameter) r, ∀ x,
          let D := (DensityValues.ofCoords
            (phaseSixCompletedValue (continuation_centre_value_spatialJetMemLp A t) z x)).metric.det
          m ≤ D ∧ D ≤ M) ∧
        ∃ F : StrongPhaseSixParameter → (AuxiliarySlot → ScalarCompletion 6),
          PhaseSixResidualOn (A.y t) (A.a t) n r F := by
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  obtain ⟨r,hr,m,M,hm,hM,hdet⟩ := phaseSixCompletedValue_det_range_family
    (ι := K) (fun t => continuation_centre_value_spatialJetMemLp A t) zero_lt_one
    (fun t => hR t t.2)
  exact ⟨r,hr,m,M,hm,hM,fun t ht => ⟨hdet ⟨t,ht⟩,
    continuationCentre_phaseSixStrongResidual_of_det_range A t n hr hm hM (hdet ⟨t,ht⟩)⟩⟩

end QG.Scalar.Geometry.Dirichlet
