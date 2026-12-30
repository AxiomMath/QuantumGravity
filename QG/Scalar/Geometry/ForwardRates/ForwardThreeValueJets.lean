import QG.Scalar.Geometry.ForwardRates.ForwardThreePosition
import QG.Scalar.Geometry.ForwardRates.ForwardThreeAuxiliary
import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets

/-! The ADM values on the completed order-six product and their physical jets. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private freeMetricValues flatMetricValues values_affine auxValueMap
  from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private auxValueSlot auxValueMap_sum word_sum boundedOfTop
  from QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private spatialDifferentialWord_add spatialDifferentialWord_const_smul
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private phaseThreeAuxiliaryIncrement_mem
  from QG.Scalar.Geometry.ForwardRates.ForwardThreeAuxiliary

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev PhaseThreeValueSlot := (Axis × Axis) ⊕ AuxiliarySlot

private def phaseThreeMetricMap : (Axis × Axis → ℝ) →L[ℝ] ValueCoordinates :=
  (ContinuousLinearMap.pi fun i : Axis => ContinuousLinearMap.pi fun j : Axis =>
    units.kappa • (ContinuousLinearMap.proj (R := ℝ) (i,j) :
      (Axis × Axis → ℝ) →L[ℝ] ℝ)).prod 0

private def phaseThreeValueInsertion : PhaseThreeValueSlot → ℝ →L[ℝ] ValueCoordinates
  | .inl ij => phaseThreeMetricMap ∘L ContinuousLinearMap.single ℝ (fun _ : Axis × Axis => ℝ) ij
  | .inr q => auxValueSlot q

private theorem phaseThreeMetricMap_sum (v : Axis × Axis → ℝ) :
    phaseThreeMetricMap v = ∑ ij : Axis × Axis, phaseThreeValueInsertion (.inl ij) (v ij) := by
  simp only [phaseThreeValueInsertion, ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  congr 1
  funext r
  change v r = (∑ q, ContinuousLinearMap.single ℝ (fun _ : Axis × Axis => ℝ) q (v q)) r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

private def phaseThreeValueInput : PhaseThreeValueSlot → StrongPhaseThreeParameter →L[ℝ] ScalarCompletion 3
  | .inl (i,j) => phaseThreePositionInput (tt i j) ∘L
      ContinuousLinearMap.fst ℝ Phase (AuxiliarySlot → ScalarCompletion 3)
  | .inr q => ContinuousLinearMap.proj q ∘L
      ContinuousLinearMap.snd ℝ Phase (AuxiliarySlot → ScalarCompletion 3)

private def phaseThreeValueIncrement (y Y : Amp) (z : StrongPhaseThreeParameter) :
    PhaseThreeValueSlot → Function3
  | .inl (i,j) => position Y (tt i j) - position y (tt i j)
  | .inr q => auxiliarySlot (threeAuxiliaryIncrement z.2) q

private theorem phaseThreePhysicalValue_eq {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    (a : Aux) (z : StrongPhaseThreeParameter) :
    (fun x => (baseDensityValues units Y (phaseThreeAuxiliary a z) x).coords) =
      (fun x => (baseDensityValues units y a x).coords) +
        ∑ i : PhaseThreeValueSlot, phaseThreeValueInsertion i ∘ phaseThreeValueIncrement y Y z i := by
  funext x
  have h₁ := values_affine hY hY (fun _ => phaseThreeAuxiliary a z) 0 x
  have h₀ := values_affine hy hy (fun _ => a) 0 x
  dsimp only at h₁ h₀
  rw [zero_smul, add_zero, zero_smul, add_zero] at h₁ h₀
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply, Fintype.sum_sum_type]
  rw [h₁, h₀, ← phaseThreeMetricMap_sum]
  simp only [phaseThreeValueInsertion, phaseThreeValueIncrement]
  rw [← auxValueMap_sum]
  have hfree : phaseThreeMetricMap (fun ij : Axis × Axis => phaseThreeValueIncrement y Y z (.inl ij) x) =
      freeMetricValues Y x - freeMetricValues y x := by
    change phaseThreeMetricMap
        ((fun ij : Axis × Axis => position Y (tt ij.1 ij.2) x) -
          (fun ij : Axis × Axis => position y (tt ij.1 ij.2) x)) = _
    rw [map_sub]
    rfl
  rw [show phaseThreeMetricMap (fun ij : Axis × Axis =>
    (position Y (tt ij.1 ij.2) - position y (tt ij.1 ij.2)) x) =
    freeMetricValues Y x - freeMetricValues y x from hfree]
  simp_rw [phaseThreeAuxiliary_slot, Pi.add_apply]
  rw [← Pi.add_def, map_add]
  abel

private theorem phaseThreePosition_memLp_top {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    SpatialJetMemLp ∞ (position y i) :=
  ⟨position_smooth_order hy i, fun l => (free_spatial_jets hy i l).1.1⟩

private theorem phaseThreeValueIncrement_mem {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseThreeParameter} (hz : PhaseThreeSchwartzAuxiliary z) (i : PhaseThreeValueSlot) :
    SpatialJetMemLp ∞ (phaseThreeValueIncrement y Y z i) := by
  rcases i with ⟨i,j⟩ | q
  · exact (phaseThreePosition_memLp_top hY (tt i j)).sub (phaseThreePosition_memLp_top hy (tt i j))
  · exact phaseThreeAuxiliaryIncrement_mem hz ∞ q

private theorem phaseThreeValueIncrement_smooth {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseThreeParameter} (hz : PhaseThreeSmoothAuxiliary z) (i : PhaseThreeValueSlot)
    (m : ℕ) : ContDiff ℝ m (phaseThreeValueIncrement y Y z i) := by
  rcases i with ⟨i,j⟩ | q
  · exact (position_smooth_order hY (tt i j) m).sub (position_smooth_order hy (tt i j) m)
  · exact hz q m

private theorem spatialWord_sub_real {f g : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hg : ∀ m : ℕ, ContDiff ℝ m g) (l : List Axis) :
    spatialDerivative (f - g) l = spatialDerivative f l - spatialDerivative g l := by
  have h := spatialDifferentialWord_add (g := (-1 : ℝ) • g) hf
    (fun m => (hg m).const_smul (-1 : ℝ)) l
  rw [spatialDifferentialWord_const_smul] at h
  simpa only [spatialDifferentialWord_real, neg_one_smul, sub_eq_add_neg] using h

private theorem phaseThreeValueInput_word_top {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseThreeParameter} (he : coordinates 3 y + z.1 = coordinates 3 Y)
    (i : PhaseThreeValueSlot) (l : List Axis) (hl : l.length ≤ 2) :
    ⇑(threeScalarDerivativeBounded l hl (phaseThreeValueInput i z)) =
      spatialDerivative (phaseThreeValueIncrement y Y z i) l := by
  rcases i with ⟨i,j⟩ | q
  · let T := phaseThreePositionDerivativeBounded l hl (tt i j)
    change ⇑(T z.1) = spatialDerivative (position Y (tt i j) - position y (tt i j)) l
    have hT : T z.1 = T (coordinates 3 Y) - T (coordinates 3 y) := by
      rw [← he, map_add]
      abel
    rw [hT, spatialWord_sub_real (position_smooth_order hY _) (position_smooth_order hy _) l]
    funext x
    exact congrArg₂ (· - ·)
      (congrFun (phaseThreePositionDerivativeBounded_value l hl (tt i j) hY) x)
      (congrFun (phaseThreePositionDerivativeBounded_value l hl (tt i j) hy) x)
  · change ⇑(threeScalarDerivativeBounded l hl (z.2 q)) =
      spatialDerivative (auxiliarySlot (threeAuxiliaryIncrement z.2) q) l
    rw [threeAuxiliaryIncrement_slot]
    exact threeScalarDerivativeBounded_value l hl (z.2 q)

private theorem phaseThreeValueInput_word_six {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseThreeParameter} (he : coordinates 3 y + z.1 = coordinates 3 Y)
    (hz : PhaseThreeSmoothAuxiliary z) (i : PhaseThreeValueSlot) (l : List Axis)
    (h₀ : 0 < l.length) (hl : l.length ≤ 3) :
    ⇑(threeScalarDerivativeSix l hl (phaseThreeValueInput i z)) =ᵐ[volume]
      spatialDerivative (phaseThreeValueIncrement y Y z i) l := by
  rcases i with ⟨i,j⟩ | q
  · let T := phaseThreePositionDerivativeSix l hl (tt i j)
    change ⇑(T z.1) =ᵐ[volume] spatialDerivative (position Y (tt i j) - position y (tt i j)) l
    have hT : T z.1 = T (coordinates 3 Y) - T (coordinates 3 y) := by
      rw [← he, map_add]
      abel
    rw [hT, spatialWord_sub_real (position_smooth_order hY _) (position_smooth_order hy _) l]
    exact (Lp.coeFn_sub _ _).trans
      ((phaseThreePositionDerivativeSix_ae l hl (tt i j) hY).sub
        (phaseThreePositionDerivativeSix_ae l hl (tt i j) hy))
  · change ⇑(threeScalarDerivativeSix l hl (z.2 q)) =ᵐ[volume]
      spatialDerivative (auxiliarySlot (threeAuxiliaryIncrement z.2) q) l
    have hq := hz q
    rw [threeAuxiliaryIncrement_slot] at hq ⊢
    exact threeScalarDerivativeSix_smooth l h₀ hl (z.2 q) hq

private def phaseThreeValueBoundedMap (l : List Axis) (hl : l.length ≤ 2) :
    StrongPhaseThreeParameter →L[ℝ] (Space3 →ᵇ ValueCoordinates) :=
  ∑ i, (phaseThreeValueInsertion i).compLeftContinuousBounded Space3 ∘L
    threeScalarDerivativeBounded l hl ∘L phaseThreeValueInput i

/-- Bounded ADM values at the center plus the independent completed increments. -/
def phaseThreeCompletedValue {y : Amp} {a : Aux}
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (z : StrongPhaseThreeParameter) : Space3 →ᵇ ValueCoordinates :=
  boundedOfTop (hA.smooth 0).continuous (hA.memLp []) + phaseThreeValueBoundedMap [] (by simp) z

private theorem phaseThreeValueBoundedMap_apply {z : StrongPhaseThreeParameter} (l : List Axis) (hl : l.length ≤ 2)
    (f : PhaseThreeValueSlot → Function3)
    (hf : ∀ i, ⇑(threeScalarDerivativeBounded l hl (phaseThreeValueInput i z)) = f i) (x : Space3) :
    phaseThreeValueBoundedMap l hl z x =
      ∑ i, phaseThreeValueInsertion i (f i x) := by
  rw [phaseThreeValueBoundedMap, sum_apply]
  let W (i : PhaseThreeValueSlot) := (phaseThreeValueInsertion i).compLeftContinuousBounded Space3 ∘L
    threeScalarDerivativeBounded l hl ∘L phaseThreeValueInput i
  change (BoundedContinuousFunction.evalCLM ℝ x) (∑ i, W i z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (phaseThreeValueInsertion i) (congrFun (hf i) x)

/-- At smooth physical comparison points the completed value is the ADM value. -/
theorem phaseThreeCompletedValue_eq {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    {z : StrongPhaseThreeParameter} (he : coordinates 3 y + z.1 = coordinates 3 Y) (x : Space3) :
    phaseThreeCompletedValue hA z x = (baseDensityValues units Y (phaseThreeAuxiliary a z) x).coords := by
  have h (i : PhaseThreeValueSlot) :
      ⇑(threeScalarDerivativeBounded [] (by simp) (phaseThreeValueInput i z)) =
        phaseThreeValueIncrement y Y z i := by
    rcases i with ⟨i,j⟩ | q
    · let T := phaseThreePositionDerivativeBounded [] (by simp) (tt i j)
      change ⇑(T z.1) = position Y (tt i j) - position y (tt i j)
      have hT : T z.1 = T (coordinates 3 Y) - T (coordinates 3 y) := by
        rw [← he, map_add]
        abel
      rw [hT]
      funext x
      exact congrArg₂ (· - ·)
        (congrFun (phaseThreePositionDerivativeBounded_value [] (by simp) (tt i j) hY) x)
        (congrFun (phaseThreePositionDerivativeBounded_value [] (by simp) (tt i j) hy) x)
    · rw [phaseThreeValueIncrement, threeAuxiliaryIncrement_slot]
      rfl
  rw [congrFun (phaseThreePhysicalValue_eq hy hY a z) x, phaseThreeCompletedValue,
    BoundedContinuousFunction.add_apply, phaseThreeValueBoundedMap_apply [] (by simp) _ h]
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  rfl

/-- Ordered spatial jets of the actual ADM values have smooth completed
representatives in the bounded and Lebesgue L⁶ norms. -/
theorem phaseThreeValue_jets {y : Amp} (hy : SmoothEnergy y) (a : Aux)
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (hA₆ : ∀ l : List Axis, 0 < l.length →
      MemLp (spatialDifferentialWord (fun x => (baseDensityValues units y a x).coords) l) 6 volume)
    {Y : StrongPhaseThreeParameter → Amp} {U S : Set StrongPhaseThreeParameter}
    (hY : ∀ z ∈ S, SmoothEnergy (Y z))
    (he : ∀ z ∈ S, coordinates 3 y + z.1 = coordinates 3 (Y z))
    (hb : ∀ z ∈ S, PhaseThreeSchwartzAuxiliary z) (n : ℕ) :
    let V (z : StrongPhaseThreeParameter) := fun x =>
      (baseDensityValues units (Y z) (phaseThreeAuxiliary a z) x).coords
    (∀ z ∈ S, SpatialJetMemLp ∞ (V z)) ∧
    (∀ l : List Axis, l.length ≤ 2 →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (V z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 3 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6
        (fun z => L ∘ spatialDifferentialWord (V z) l)) := by
  intro V
  let A (x : Space3) := (baseDensityValues units y a x).coords
  let T (i : PhaseThreeValueSlot) (z : StrongPhaseThreeParameter) := phaseThreeValueIncrement y (Y z) z i
  let B (i : PhaseThreeValueSlot) (z : StrongPhaseThreeParameter) := phaseThreeValueInsertion i ∘ T i z
  have hB (z : StrongPhaseThreeParameter) (hz : z ∈ S) (i : PhaseThreeValueSlot) :
      SpatialJetMemLp ∞ (B i z) := by
    have hT := phaseThreeValueIncrement_mem hy (hY z hz) (hb z hz) i
    refine ⟨fun m => (phaseThreeValueInsertion i).contDiff.comp (hT.smooth m), fun l => ?_⟩
    change MemLp (spatialDifferentialWord (phaseThreeValueInsertion i ∘ T i z) l) ∞ volume
    rw [spatialDifferentialWord_clm _ hT.smooth]
    exact (phaseThreeValueInsertion i).comp_memLp' (hT.memLp l)
  have word_eq (z : StrongPhaseThreeParameter) (hz : z ∈ S) (l : List Axis) :
      spatialDifferentialWord (V z) l = spatialDifferentialWord A l +
        ∑ i, phaseThreeValueInsertion i ∘ spatialDerivative (T i z) l := by
    change spatialDifferentialWord (fun x => (baseDensityValues units (Y z)
      (phaseThreeAuxiliary a z) x).coords) l = _
    rw [phaseThreePhysicalValue_eq hy (hY z hz), spatialDifferentialWord_add hA.smooth
      (SpatialJetMemLp.sum Finset.univ fun i _ => hB z hz i).smooth,
      word_sum _ (fun i _ => (hB z hz i).smooth)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change spatialDifferentialWord (phaseThreeValueInsertion i ∘ T i z) l =
      phaseThreeValueInsertion i ∘ spatialDifferentialWord (T i z) l
    exact spatialDifferentialWord_clm (phaseThreeValueInsertion i)
      (phaseThreeValueIncrement_mem hy (hY z hz) (hb z hz) i).smooth l
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · change SpatialJetMemLp ∞ (fun x => (baseDensityValues units (Y z) (phaseThreeAuxiliary a z) x).coords)
    rw [phaseThreePhysicalValue_eq hy (hY z hz)]
    exact hA.add (SpatialJetMemLp.sum Finset.univ fun i _ => hB z hz i)
  · intro l hl
    let P := boundedOfTop (spatialDifferentialWord_smooth hA.smooth l 0).continuous (hA.memLp l)
    refine ⟨fun z => P + phaseThreeValueBoundedMap l hl z,
      (contDiff_const.add (phaseThreeValueBoundedMap l hl).contDiff).contDiffOn, fun z hz => ?_⟩
    funext x
    change (P + phaseThreeValueBoundedMap l hl z) x = spatialDifferentialWord (V z) l x
    rw [BoundedContinuousFunction.add_apply, word_eq z hz l, phaseThreeValueBoundedMap_apply l hl _
      (fun i => phaseThreeValueInput_word_top hy (hY z hz) (he z hz) i l hl)]
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
    rfl
  · intro l hl hlen L
    let H := L.comp_memLp' (hA₆ l hl)
    let P := H.toLp (L ∘ spatialDifferentialWord A l)
    let W (i : PhaseThreeValueSlot) := (L ∘L phaseThreeValueInsertion i).compLpL 6 volume ∘L
      threeScalarDerivativeSix l hlen ∘L phaseThreeValueInput i
    refine ⟨fun z => P + ∑ i, W i z, contDiffOn_const.add
      (ContDiffOn.sum fun i _ => (W i).contDiff.contDiffOn), fun z hz => ?_⟩
    have hW (i : PhaseThreeValueSlot) : ⇑(W i z) =ᵐ[volume]
        (L ∘ phaseThreeValueInsertion i) ∘ spatialDerivative (T i z) l :=
      ((L ∘L phaseThreeValueInsertion i).coeFn_compLpL
        (threeScalarDerivativeSix l hlen (phaseThreeValueInput i z))).trans
        ((phaseThreeValueInput_word_six hy (hY z hz) (he z hz) (hb z hz).smooth i l hl hlen).fun_comp
          (L ∘ phaseThreeValueInsertion i))
    filter_upwards [Lp.coeFn_add P (∑ i, W i z), H.coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (W · z), ae_all_iff.mpr hW] with x hx hP hsum hW
    change P x = (L ∘ spatialDifferentialWord A l) x at hP
    simp only [hx, Pi.add_apply, hP, hsum, hW, word_eq z hz l, Function.comp_apply,
      Finset.sum_apply, map_add, map_sum]

end QG.Scalar.Geometry.Dirichlet
