import QG.Scalar.Geometry.MassVariation.MassRayUniformValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates

/-! Uniform bounds on the affine ADM value jets at all compact continuation dates. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private freeMetricValues flatMetricValues values_affine auxValueMap
  from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private auxValueMap_sum auxValueSlot boundedOfTop word_sum
  from QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private spatialDifferentialWord_zero spatialDifferentialWord_add spatialDirection_const
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private scalarOnly_position_eq_zero from QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall
open private continuationCentreValue_memLp_six from QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual
open private PhaseSixValueSlot phaseSixValueInsertion phaseSixValueInput phaseSixValueIncrement
  phaseSixValueBoundedMap phaseSixValueBoundedMap_apply phaseSixValueInput_word_top phaseSixValueInput_word_six
  phaseSixValueIncrement_mem phaseSixPhysicalValue_eq
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets

private local instance compactAffineValueSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Positive-order value words have compact-date L⁶ bounds after any fixed
linear projection of the ADM value coordinates. -/
theorem continuation_centre_value_lp_six_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (w : List Axis) (hw : 0 < w.length) (L : ValueCoordinates →L[ℝ] ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, lpNorm (L ∘ spatialDifferentialWord
      (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) w) 6 volume ≤ C := by
  obtain ⟨C,hC,h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK w.length
  let B (q : AuxiliarySlot) := L ∘L auxValueSlot q
  refine ⟨∑ q, ‖B q‖ * C, Finset.sum_nonneg (fun q _ => mul_nonneg (norm_nonneg _) hC), fun t ht => ?_⟩
  obtain ⟨hscalar,hy,_,_,_,hstat,_⟩ := A.lift t
  let v (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let f (q : AuxiliarySlot) := auxiliarySlot (A.a t) q
  let G (q : AuxiliarySlot) := auxValueSlot q ∘ f q
  have hs (q : AuxiliarySlot) (n : ℕ) : ContDiff ℝ n (f q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 n
  have hG (n : ℕ) : ContDiff ℝ n (∑ q, G q) := by
    rw [show (∑ q, G q) = (fun x => ∑ q, G q x) by funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum fun q _ => (auxValueSlot q).contDiff.comp (hs q n)
  have he : v = (fun _ => flatMetricValues) + ∑ q, G q := by
    funext x
    have hfree : freeMetricValues (A.y t) x = 0 := by
      simp only [freeMetricValues, scalarOnly_position_eq_zero hscalar, Pi.zero_apply, mul_zero]
      rfl
    have hv := values_affine hy hy (fun _ => A.a t) 0 x
    dsimp only at hv
    rw [zero_smul,add_zero,zero_smul,add_zero,hfree,add_zero,auxValueMap_sum] at hv
    simpa only [v,G,f,Pi.add_apply,Finset.sum_apply,Function.comp_apply] using hv
  have hc : spatialDifferentialWord (fun _ => flatMetricValues) w = 0 := by
    rcases w.eq_nil_or_concat' with rfl | ⟨u,i,rfl⟩
    · simp at hw
    · simp only [spatialDifferentialWord,List.foldr_append,List.foldr_cons,List.foldr_nil]
      change spatialDifferentialWord (spatialDirection i (fun _ => flatMetricValues)) u = 0
      rw [spatialDirection_const,spatialDifferentialWord_zero]
  let u (q : AuxiliarySlot) := spatialDerivative (f q) w
  have hEq : L ∘ spatialDifferentialWord v w = ∑ q, B q ∘ u q := by
    rw [he,spatialDifferentialWord_add (fun _ => contDiff_const) hG,hc,zero_add,
      word_sum Finset.univ (fun q _ n => (auxValueSlot q).contDiff.comp (hs q n))]
    funext x
    simp only [Function.comp_apply,Finset.sum_apply,map_sum,spatialDifferentialWord_clm _ (hs _),
      spatialDifferentialWord_real,B,u,ContinuousLinearMap.comp_apply]
  have hu (q : AuxiliarySlot) : MemLp (u q) 6 volume ∧ lpNorm (u q) 6 volume ≤ C :=
    (h t ht q w le_rfl).2.1
  rw [show (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) = v from rfl, hEq]
  refine (lpNorm_sum_le (s := Finset.univ) (fun q _ => (B q).comp_memLp' (hu q).1)
    (by norm_num)).trans (Finset.sum_le_sum fun q _ => ?_)
  have hle := lpNorm_mono_real (f := B q ∘ u q) ((hu q).1.norm.const_mul ‖B q‖)
    (fun x => (B q).le_opNorm (u q x))
  refine hle.trans ?_
  change lpNorm (‖B q‖ • (norm ∘ u q)) 6 volume ≤ _
  rw [lpNorm_const_smul, coe_nnnorm,Real.norm_of_nonneg (norm_nonneg (B q))]
  change ‖B q‖ * lpNorm (fun x => ‖u q x‖) 6 volume ≤ _
  rw [lpNorm_norm (hu q).1.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left (hu q).2 (norm_nonneg _)

/-- Compact-date bounds for the actual completed value maps and their
ordered spatial jets, with the original physical comparison set. -/
theorem continuation_phaseSixValue_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseSixParameter → Amp} {S : K → Set StrongPhaseSixParameter}
    (hY : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 6 (A.y t) + z.1 = coordinates 6 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseSixSchwartzAuxiliary z) (n : ℕ) (r : ℝ) :
    let V (t : K) (z : StrongPhaseSixParameter) := fun x =>
      (baseDensityValues units (Y t z) (phaseSixAuxiliary (A.a t) z) x).coords
    (∀ t z, z ∈ S t → SpatialJetMemLp ∞ (V t z)) ∧
    (∀ l : List Axis, l.length ≤ 5 →
      HasUniformBoundedRepresentative n (Metric.ball 0 r) S
        (fun t z => spatialDifferentialWord (V t z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 6 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasUniformLpRepresentative n (Metric.ball 0 r) S 6
        (fun t z => L ∘ spatialDifferentialWord (V t z) l)) := by
  intro V
  let hA (t : K) := continuation_centre_value_spatialJetMemLp A t
  let V₀ (t : K) (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let T (i : PhaseSixValueSlot) (t : K) (z : StrongPhaseSixParameter) := phaseSixValueIncrement (A.y t) (Y t z) z i
  let B (i : PhaseSixValueSlot) (t : K) (z : StrongPhaseSixParameter) := phaseSixValueInsertion i ∘ T i t z
  have hy (t : K) : SmoothEnergy (A.y t) := (A.lift t).2.1
  have word_eq (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ S t) (l : List Axis) :
      spatialDifferentialWord (V t z) l = spatialDifferentialWord (V₀ t) l +
        ∑ i, phaseSixValueInsertion i ∘ spatialDerivative (T i t z) l := by
    have hB (i : PhaseSixValueSlot) (m : ℕ) : ContDiff ℝ m (B i t z) :=
      (phaseSixValueInsertion i).contDiff.comp
        ((phaseSixValueIncrement_mem (hy t) (hY t z hz) (hb t z hz) i).smooth m)
    have hsum (m : ℕ) : ContDiff ℝ m (∑ i, B i t z) := by
      rw [show (∑ i, B i t z) = (fun x => ∑ i, B i t z x) by funext x; rw [Finset.sum_apply]]
      exact ContDiff.sum fun i _ => hB i m
    change spatialDifferentialWord (fun x => (baseDensityValues units (Y t z)
      (phaseSixAuxiliary (A.a t) z) x).coords) l = _
    rw [phaseSixPhysicalValue_eq (hy t) (hY t z hz), spatialDifferentialWord_add (hA t).smooth
      hsum, word_sum _ (fun i _ => hB i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact spatialDifferentialWord_clm (phaseSixValueInsertion i)
      (phaseSixValueIncrement_mem (hy t) (hY t z hz) (hb t z hz) i).smooth l
  refine ⟨fun t => (phaseSixValue_jets (hy t) (A.a t) (hA t) (continuationCentreValue_memLp_six A t)
    (U := Metric.ball 0 r) (hY t) (he t) (hb t) n).1, ?_, ?_⟩
  · intro l hl
    let P (t : K) := boundedOfTop (spatialDifferentialWord_smooth (hA t).smooth l 0).continuous ((hA t).memLp l)
    obtain ⟨C,hC,hCval⟩ := continuation_centre_value_spatialWord_bound_on_compact A hK l
    have hP (t : K) : ‖P t‖ ≤ C :=
      (BoundedContinuousFunction.norm_le hC).mpr (hCval t t.2)
    refine ⟨fun t z => P t + phaseSixValueBoundedMap l hl z,
      UniformFrechetBounds.affine hC P hP (phaseSixValueBoundedMap l hl), fun t z hz => ?_⟩
    funext x
    change (P t + phaseSixValueBoundedMap l hl z) x = spatialDifferentialWord (V t z) l x
    rw [BoundedContinuousFunction.add_apply, word_eq t z hz l, phaseSixValueBoundedMap_apply l hl _
      (fun i => phaseSixValueInput_word_top (hy t) (hY t z hz) (he t z hz) (hb t z hz) i l hl)]
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
    rfl
  · intro l hl hlen L
    let H (t : K) := L.comp_memLp' (continuationCentreValue_memLp_six A t l hl)
    let P (t : K) := (H t).toLp (L ∘ spatialDifferentialWord (V₀ t) l)
    let W (i : PhaseSixValueSlot) := (L ∘L phaseSixValueInsertion i).compLpL 6 volume ∘L
      strongScalarDerivativeSix l hlen ∘L phaseSixValueInput i
    obtain ⟨C,hC,hCval⟩ := continuation_centre_value_lp_six_on_compact A hK l hl L
    have hP (t : K) : ‖P t‖ ≤ C := by
      change ‖(H t).toLp _‖ ≤ C
      rw [Lp.norm_toLp, toReal_eLpNorm]
      exact hCval t t.2
    refine ⟨fun t z => P t + (∑ i, W i) z, UniformFrechetBounds.affine hC P hP (∑ i, W i), fun t z hz => ?_⟩
    have hW (i : PhaseSixValueSlot) : ⇑(W i z) =ᵐ[volume]
        (L ∘ phaseSixValueInsertion i) ∘ spatialDerivative (T i t z) l :=
      ((L ∘L phaseSixValueInsertion i).coeFn_compLpL
        (strongScalarDerivativeSix l hlen (phaseSixValueInput i z))).trans
        ((phaseSixValueInput_word_six (hy t) (hY t z hz) (he t z hz) (hb t z hz) i l hlen).fun_comp
          (L ∘ phaseSixValueInsertion i))
    change ⇑(P t + (∑ i, W i) z) =ᵐ[volume] L ∘ spatialDifferentialWord (V t z) l
    rw [sum_apply]
    filter_upwards [Lp.coeFn_add (P t) (∑ i, W i z), (H t).coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (W · z), ae_all_iff.mpr hW] with x hx hP hsum hW
    change P t x = (L ∘ spatialDifferentialWord (V₀ t) l) x at hP
    simp only [hx, Pi.add_apply, hP, hsum, hW, word_eq t z hz l, Function.comp_apply,
      Finset.sum_apply, map_add, map_sum]

end QG.Scalar.Geometry.Dirichlet
