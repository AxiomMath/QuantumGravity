import QG.Scalar.Geometry.ForwardRates.ForwardThreeValueJets
import QG.Scalar.Geometry.MassVariation.MassRayCompactAffineValueJets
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
open private PhaseThreeValueSlot phaseThreeValueInsertion phaseThreeValueInput phaseThreeValueIncrement
  phaseThreeValueBoundedMap phaseThreeValueBoundedMap_apply phaseThreeValueInput_word_top phaseThreeValueInput_word_six
  phaseThreeValueIncrement_smooth phaseThreePhysicalValue_eq
  from QG.Scalar.Geometry.ForwardRates.ForwardThreeValueJets

private local instance compactAffineValueSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Compact-date bounds for the actual completed value maps and their
ordered spatial jets, with the original physical comparison set. -/
theorem continuation_phaseThreeValue_uniform_of_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseThreeParameter → Amp} {S : K → Set StrongPhaseThreeParameter}
    (hY : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 3 (A.y t) + z.1 = coordinates 3 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseThreeSmoothAuxiliary z) (n : ℕ) (r : ℝ) :
    let V (t : K) (z : StrongPhaseThreeParameter) := fun x =>
      (baseDensityValues units (Y t z) (phaseThreeAuxiliary (A.a t) z) x).coords
    (∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (V t z)) ∧
    (∀ l : List Axis, l.length ≤ 2 →
      HasUniformBoundedRepresentative n (Metric.ball 0 r) S
        (fun t z => spatialDifferentialWord (V t z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 3 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasUniformLpRepresentative n (Metric.ball 0 r) S 6
        (fun t z => L ∘ spatialDifferentialWord (V t z) l)) := by
  intro V
  let hA (t : K) := continuation_centre_value_spatialJetMemLp A t
  let V₀ (t : K) (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let T (i : PhaseThreeValueSlot) (t : K) (z : StrongPhaseThreeParameter) := phaseThreeValueIncrement (A.y t) (Y t z) z i
  let B (i : PhaseThreeValueSlot) (t : K) (z : StrongPhaseThreeParameter) := phaseThreeValueInsertion i ∘ T i t z
  have hy (t : K) : SmoothEnergy (A.y t) := (A.lift t).2.1
  have word_eq (t : K) (z : StrongPhaseThreeParameter) (hz : z ∈ S t) (l : List Axis) :
      spatialDifferentialWord (V t z) l = spatialDifferentialWord (V₀ t) l +
        ∑ i, phaseThreeValueInsertion i ∘ spatialDerivative (T i t z) l := by
    have hB (i : PhaseThreeValueSlot) (m : ℕ) : ContDiff ℝ m (B i t z) :=
      (phaseThreeValueInsertion i).contDiff.comp
        (phaseThreeValueIncrement_smooth (hy t) (hY t z hz) (hb t z hz) i m)
    have hsum (m : ℕ) : ContDiff ℝ m (∑ i, B i t z) := by
      rw [show (∑ i, B i t z) = (fun x => ∑ i, B i t z x) by funext x; rw [Finset.sum_apply]]
      exact ContDiff.sum fun i _ => hB i m
    change spatialDifferentialWord (fun x => (baseDensityValues units (Y t z)
      (phaseThreeAuxiliary (A.a t) z) x).coords) l = _
    rw [phaseThreePhysicalValue_eq (hy t) (hY t z hz), spatialDifferentialWord_add (hA t).smooth
      hsum, word_sum _ (fun i _ => hB i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact spatialDifferentialWord_clm (phaseThreeValueInsertion i)
      (phaseThreeValueIncrement_smooth (hy t) (hY t z hz) (hb t z hz) i) l
  refine ⟨fun t z hz m => ?_, ?_, ?_⟩
  · change ContDiff ℝ m (fun x => (baseDensityValues units (Y t z)
      (phaseThreeAuxiliary (A.a t) z) x).coords)
    rw [phaseThreePhysicalValue_eq (hy t) (hY t z hz)]
    refine ((hA t).smooth m).add ?_
    rw [show (∑ i, B i t z) = (fun x => ∑ i, B i t z x) by funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum fun i _ => (phaseThreeValueInsertion i).contDiff.comp
      (phaseThreeValueIncrement_smooth (hy t) (hY t z hz) (hb t z hz) i m)
  · intro l hl
    let P (t : K) := boundedOfTop (spatialDifferentialWord_smooth (hA t).smooth l 0).continuous ((hA t).memLp l)
    obtain ⟨C,hC,hCval⟩ := continuation_centre_value_spatialWord_bound_on_compact A hK l
    have hP (t : K) : ‖P t‖ ≤ C :=
      (BoundedContinuousFunction.norm_le hC).mpr (hCval t t.2)
    refine ⟨fun t z => P t + phaseThreeValueBoundedMap l hl z,
      UniformFrechetBounds.affine hC P hP (phaseThreeValueBoundedMap l hl), fun t z hz => ?_⟩
    funext x
    change (P t + phaseThreeValueBoundedMap l hl z) x = spatialDifferentialWord (V t z) l x
    rw [BoundedContinuousFunction.add_apply, word_eq t z hz l, phaseThreeValueBoundedMap_apply l hl _
      (fun i => phaseThreeValueInput_word_top (hy t) (hY t z hz) (he t z hz) i l hl)]
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
    rfl
  · intro l hl hlen L
    let H (t : K) := L.comp_memLp' (continuationCentreValue_memLp_six A t l hl)
    let P (t : K) := (H t).toLp (L ∘ spatialDifferentialWord (V₀ t) l)
    let W (i : PhaseThreeValueSlot) := (L ∘L phaseThreeValueInsertion i).compLpL 6 volume ∘L
      threeScalarDerivativeSix l hlen ∘L phaseThreeValueInput i
    obtain ⟨C,hC,hCval⟩ := continuation_centre_value_lp_six_on_compact A hK l hl L
    have hP (t : K) : ‖P t‖ ≤ C := by
      change ‖(H t).toLp _‖ ≤ C
      rw [Lp.norm_toLp, toReal_eLpNorm]
      exact hCval t t.2
    refine ⟨fun t z => P t + (∑ i, W i) z, UniformFrechetBounds.affine hC P hP (∑ i, W i), fun t z hz => ?_⟩
    have hW (i : PhaseThreeValueSlot) : ⇑(W i z) =ᵐ[volume]
        (L ∘ phaseThreeValueInsertion i) ∘ spatialDerivative (T i t z) l :=
      ((L ∘L phaseThreeValueInsertion i).coeFn_compLpL
        (threeScalarDerivativeSix l hlen (phaseThreeValueInput i z))).trans
        ((phaseThreeValueInput_word_six (hy t) (hY t z hz) (he t z hz) (hb t z hz) i l hl hlen).fun_comp
          (L ∘ phaseThreeValueInsertion i))
    change ⇑(P t + (∑ i, W i) z) =ᵐ[volume] L ∘ spatialDifferentialWord (V t z) l
    rw [sum_apply]
    filter_upwards [Lp.coeFn_add (P t) (∑ i, W i z), (H t).coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (W · z), ae_all_iff.mpr hW] with x hx hP hsum hW
    change P t x = (L ∘ spatialDifferentialWord (V₀ t) l) x at hP
    simp only [hx, Pi.add_apply, hP, hsum, hW, word_eq t z hz l, Function.comp_apply,
      Finset.sum_apply, map_add, map_sum]

/-- Compact-date bounds for the actual completed value maps and their
ordered spatial jets, with the original physical comparison set. -/
theorem continuation_phaseThreeValue_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseThreeParameter → Amp} {S : K → Set StrongPhaseThreeParameter}
    (hY : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 3 (A.y t) + z.1 = coordinates 3 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseThreeSchwartzAuxiliary z) (n : ℕ) (r : ℝ) :
    let V (t : K) (z : StrongPhaseThreeParameter) := fun x =>
      (baseDensityValues units (Y t z) (phaseThreeAuxiliary (A.a t) z) x).coords
    (∀ t z, z ∈ S t → SpatialJetMemLp ∞ (V t z)) ∧
    (∀ l : List Axis, l.length ≤ 2 →
      HasUniformBoundedRepresentative n (Metric.ball 0 r) S
        (fun t z => spatialDifferentialWord (V t z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 3 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasUniformLpRepresentative n (Metric.ball 0 r) S 6
        (fun t z => L ∘ spatialDifferentialWord (V t z) l)) := by
  intro V
  obtain ⟨_,hT,hS⟩ := continuation_phaseThreeValue_uniform_of_smooth A hK hY he
    (fun t z hz => (hb t z hz).smooth) n r
  refine ⟨fun t => ?_,hT,hS⟩
  exact (phaseThreeValue_jets (A.lift t).2.1 (A.a t) (continuation_centre_value_spatialJetMemLp A t)
    (continuationCentreValue_memLp_six A t) (U := Metric.ball 0 r) (hY t) (he t) (hb t) n).1

end QG.Scalar.Geometry.Dirichlet
