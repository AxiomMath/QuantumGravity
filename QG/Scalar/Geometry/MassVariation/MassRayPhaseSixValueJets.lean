import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates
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
open private phaseSixAuxiliaryIncrement_test phaseSixAuxiliaryIncrement_mem
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev PhaseSixValueSlot := (Axis × Axis) ⊕ AuxiliarySlot

private def phaseSixMetricMap : (Axis × Axis → ℝ) →L[ℝ] ValueCoordinates :=
  (ContinuousLinearMap.pi fun i : Axis => ContinuousLinearMap.pi fun j : Axis =>
    units.kappa • (ContinuousLinearMap.proj (R := ℝ) (i,j) :
      (Axis × Axis → ℝ) →L[ℝ] ℝ)).prod 0

private def phaseSixValueInsertion : PhaseSixValueSlot → ℝ →L[ℝ] ValueCoordinates
  | .inl ij => phaseSixMetricMap ∘L ContinuousLinearMap.single ℝ (fun _ : Axis × Axis => ℝ) ij
  | .inr q => auxValueSlot q

private theorem phaseSixMetricMap_sum (v : Axis × Axis → ℝ) :
    phaseSixMetricMap v = ∑ ij : Axis × Axis, phaseSixValueInsertion (.inl ij) (v ij) := by
  simp only [phaseSixValueInsertion, ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  congr 1
  funext r
  change v r = (∑ q, ContinuousLinearMap.single ℝ (fun _ : Axis × Axis => ℝ) q (v q)) r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

private def phaseSixValueInput : PhaseSixValueSlot → StrongPhaseSixParameter →L[ℝ] ScalarCompletion 6
  | .inl (i,j) => phaseSixPositionInput (tt i j) ∘L
      ContinuousLinearMap.fst ℝ Phase (AuxiliarySlot → ScalarCompletion 6)
  | .inr q => ContinuousLinearMap.proj q ∘L
      ContinuousLinearMap.snd ℝ Phase (AuxiliarySlot → ScalarCompletion 6)

private def phaseSixValueIncrement (y Y : Amp) (z : StrongPhaseSixParameter) :
    PhaseSixValueSlot → Function3
  | .inl (i,j) => position Y (tt i j) - position y (tt i j)
  | .inr q => auxiliarySlot (nativeAuxiliaryIncrement z.2) q

private theorem phaseSixPhysicalValue_eq {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    (a : Aux) (z : StrongPhaseSixParameter) :
    (fun x => (baseDensityValues units Y (phaseSixAuxiliary a z) x).coords) =
      (fun x => (baseDensityValues units y a x).coords) +
        ∑ i : PhaseSixValueSlot, phaseSixValueInsertion i ∘ phaseSixValueIncrement y Y z i := by
  funext x
  have h₁ := values_affine hY hY (fun _ => phaseSixAuxiliary a z) 0 x
  have h₀ := values_affine hy hy (fun _ => a) 0 x
  dsimp only at h₁ h₀
  rw [zero_smul, add_zero, zero_smul, add_zero] at h₁ h₀
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply, Fintype.sum_sum_type]
  rw [h₁, h₀, ← phaseSixMetricMap_sum]
  simp only [phaseSixValueInsertion, phaseSixValueIncrement]
  rw [← auxValueMap_sum]
  have hfree : phaseSixMetricMap (fun ij : Axis × Axis => phaseSixValueIncrement y Y z (.inl ij) x) =
      freeMetricValues Y x - freeMetricValues y x := by
    change phaseSixMetricMap
        ((fun ij : Axis × Axis => position Y (tt ij.1 ij.2) x) -
          (fun ij : Axis × Axis => position y (tt ij.1 ij.2) x)) = _
    rw [map_sub]
    rfl
  rw [show phaseSixMetricMap (fun ij : Axis × Axis =>
    (position Y (tt ij.1 ij.2) - position y (tt ij.1 ij.2)) x) =
    freeMetricValues Y x - freeMetricValues y x from hfree]
  simp_rw [phaseSixAuxiliary_slot, Pi.add_apply]
  rw [← Pi.add_def, map_add]
  abel

private theorem phaseSixPosition_memLp_top {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    SpatialJetMemLp ∞ (position y i) :=
  ⟨position_smooth_order hy i, fun l => (free_spatial_jets hy i l).1.1⟩

private theorem phaseSixValueIncrement_mem {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseSixParameter} (hz : PhaseSixSchwartzAuxiliary z) (i : PhaseSixValueSlot) :
    SpatialJetMemLp ∞ (phaseSixValueIncrement y Y z i) := by
  rcases i with ⟨i,j⟩ | q
  · exact (phaseSixPosition_memLp_top hY (tt i j)).sub (phaseSixPosition_memLp_top hy (tt i j))
  · exact phaseSixAuxiliaryIncrement_mem hz ∞ q

private theorem spatialWord_sub_real {f g : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hg : ∀ m : ℕ, ContDiff ℝ m g) (l : List Axis) :
    spatialDerivative (f - g) l = spatialDerivative f l - spatialDerivative g l := by
  have h := spatialDifferentialWord_add (g := (-1 : ℝ) • g) hf
    (fun m => (hg m).const_smul (-1 : ℝ)) l
  rw [spatialDifferentialWord_const_smul] at h
  simpa only [spatialDifferentialWord_real, neg_one_smul, sub_eq_add_neg] using h

private theorem phaseSixValueInput_word_top {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseSixParameter} (he : coordinates 6 y + z.1 = coordinates 6 Y)
    (hz : PhaseSixSchwartzAuxiliary z) (i : PhaseSixValueSlot) (l : List Axis) (hl : l.length ≤ 5) :
    ⇑(strongScalarDerivativeBounded l hl (phaseSixValueInput i z)) =
      spatialDerivative (phaseSixValueIncrement y Y z i) l := by
  rcases i with ⟨i,j⟩ | q
  · let T := phaseSixPositionDerivativeBounded l hl (tt i j)
    change ⇑(T z.1) = spatialDerivative (position Y (tt i j) - position y (tt i j)) l
    have hT : T z.1 = T (coordinates 6 Y) - T (coordinates 6 y) := by
      rw [← he, map_add]
      abel
    rw [hT, spatialWord_sub_real (position_smooth_order hY _) (position_smooth_order hy _) l]
    funext x
    exact congrArg₂ (· - ·)
      (congrFun (phaseSixPositionDerivativeBounded_value l hl (tt i j) hY) x)
      (congrFun (phaseSixPositionDerivativeBounded_value l hl (tt i j) hy) x)
  · obtain ⟨b,hb⟩ := hz
    change ⇑(strongScalarDerivativeBounded l hl (z.2 q)) =
      spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) l
    rw [phaseSixAuxiliaryIncrement_test hb, hb]
    exact strongScalarDerivativeBounded_test l hl (b q)

private theorem phaseSixValueInput_word_six {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {z : StrongPhaseSixParameter} (he : coordinates 6 y + z.1 = coordinates 6 Y)
    (hz : PhaseSixSchwartzAuxiliary z) (i : PhaseSixValueSlot) (l : List Axis) (hl : l.length ≤ 6) :
    ⇑(strongScalarDerivativeSix l hl (phaseSixValueInput i z)) =ᵐ[volume]
      spatialDerivative (phaseSixValueIncrement y Y z i) l := by
  rcases i with ⟨i,j⟩ | q
  · let T := phaseSixPositionDerivativeSix l hl (tt i j)
    change ⇑(T z.1) =ᵐ[volume] spatialDerivative (position Y (tt i j) - position y (tt i j)) l
    have hT : T z.1 = T (coordinates 6 Y) - T (coordinates 6 y) := by
      rw [← he, map_add]
      abel
    rw [hT, spatialWord_sub_real (position_smooth_order hY _) (position_smooth_order hy _) l]
    exact (Lp.coeFn_sub _ _).trans
      ((phaseSixPositionDerivativeSix_ae l hl (tt i j) hY).sub
        (phaseSixPositionDerivativeSix_ae l hl (tt i j) hy))
  · obtain ⟨b,hb⟩ := hz
    change ⇑(strongScalarDerivativeSix l hl (z.2 q)) =ᵐ[volume]
      spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) l
    rw [phaseSixAuxiliaryIncrement_test hb, hb]
    exact strongScalarDerivativeSix_test l hl (b q)

private def phaseSixValueBoundedMap (l : List Axis) (hl : l.length ≤ 5) :
    StrongPhaseSixParameter →L[ℝ] (Space3 →ᵇ ValueCoordinates) :=
  ∑ i, (phaseSixValueInsertion i).compLeftContinuousBounded Space3 ∘L
    strongScalarDerivativeBounded l hl ∘L phaseSixValueInput i

/-- Bounded ADM values at the center plus the independent completed increments. -/
def phaseSixCompletedValue {y : Amp} {a : Aux}
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (z : StrongPhaseSixParameter) : Space3 →ᵇ ValueCoordinates :=
  boundedOfTop (hA.smooth 0).continuous (hA.memLp []) + phaseSixValueBoundedMap [] (by simp) z

private theorem phaseSixValueBoundedMap_apply {z : StrongPhaseSixParameter} (l : List Axis) (hl : l.length ≤ 5)
    (f : PhaseSixValueSlot → Function3)
    (hf : ∀ i, ⇑(strongScalarDerivativeBounded l hl (phaseSixValueInput i z)) = f i) (x : Space3) :
    phaseSixValueBoundedMap l hl z x =
      ∑ i, phaseSixValueInsertion i (f i x) := by
  rw [phaseSixValueBoundedMap, sum_apply]
  let W (i : PhaseSixValueSlot) := (phaseSixValueInsertion i).compLeftContinuousBounded Space3 ∘L
    strongScalarDerivativeBounded l hl ∘L phaseSixValueInput i
  change (BoundedContinuousFunction.evalCLM ℝ x) (∑ i, W i z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (phaseSixValueInsertion i) (congrFun (hf i) x)

/-- At smooth physical comparison points the completed value is the ADM value. -/
theorem phaseSixCompletedValue_eq {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    {z : StrongPhaseSixParameter} (he : coordinates 6 y + z.1 = coordinates 6 Y) (x : Space3) :
    phaseSixCompletedValue hA z x = (baseDensityValues units Y (phaseSixAuxiliary a z) x).coords := by
  have h (i : PhaseSixValueSlot) :
      ⇑(strongScalarDerivativeBounded [] (by simp) (phaseSixValueInput i z)) =
        phaseSixValueIncrement y Y z i := by
    rcases i with ⟨i,j⟩ | q
    · let T := phaseSixPositionDerivativeBounded [] (by simp) (tt i j)
      change ⇑(T z.1) = position Y (tt i j) - position y (tt i j)
      have hT : T z.1 = T (coordinates 6 Y) - T (coordinates 6 y) := by
        rw [← he, map_add]
        abel
      rw [hT]
      funext x
      exact congrArg₂ (· - ·)
        (congrFun (phaseSixPositionDerivativeBounded_value [] (by simp) (tt i j) hY) x)
        (congrFun (phaseSixPositionDerivativeBounded_value [] (by simp) (tt i j) hy) x)
    · rw [phaseSixValueIncrement, nativeAuxiliaryIncrement_slot]
      rfl
  rw [congrFun (phaseSixPhysicalValue_eq hy hY a z) x, phaseSixCompletedValue,
    BoundedContinuousFunction.add_apply, phaseSixValueBoundedMap_apply [] (by simp) _ h]
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  rfl

/-- Ordered spatial jets of the actual ADM values have smooth completed
representatives in the bounded and Lebesgue L⁶ norms. -/
theorem phaseSixValue_jets {y : Amp} (hy : SmoothEnergy y) (a : Aux)
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (hA₆ : ∀ l : List Axis, 0 < l.length →
      MemLp (spatialDifferentialWord (fun x => (baseDensityValues units y a x).coords) l) 6 volume)
    {Y : StrongPhaseSixParameter → Amp} {U S : Set StrongPhaseSixParameter}
    (hY : ∀ z ∈ S, SmoothEnergy (Y z))
    (he : ∀ z ∈ S, coordinates 6 y + z.1 = coordinates 6 (Y z))
    (hb : ∀ z ∈ S, PhaseSixSchwartzAuxiliary z) (n : ℕ) :
    let V (z : StrongPhaseSixParameter) := fun x =>
      (baseDensityValues units (Y z) (phaseSixAuxiliary a z) x).coords
    (∀ z ∈ S, SpatialJetMemLp ∞ (V z)) ∧
    (∀ l : List Axis, l.length ≤ 5 →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (V z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 6 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6
        (fun z => L ∘ spatialDifferentialWord (V z) l)) := by
  intro V
  let A (x : Space3) := (baseDensityValues units y a x).coords
  let T (i : PhaseSixValueSlot) (z : StrongPhaseSixParameter) := phaseSixValueIncrement y (Y z) z i
  let B (i : PhaseSixValueSlot) (z : StrongPhaseSixParameter) := phaseSixValueInsertion i ∘ T i z
  have hB (z : StrongPhaseSixParameter) (hz : z ∈ S) (i : PhaseSixValueSlot) :
      SpatialJetMemLp ∞ (B i z) := by
    have hT := phaseSixValueIncrement_mem hy (hY z hz) (hb z hz) i
    refine ⟨fun m => (phaseSixValueInsertion i).contDiff.comp (hT.smooth m), fun l => ?_⟩
    change MemLp (spatialDifferentialWord (phaseSixValueInsertion i ∘ T i z) l) ∞ volume
    rw [spatialDifferentialWord_clm _ hT.smooth]
    exact (phaseSixValueInsertion i).comp_memLp' (hT.memLp l)
  have word_eq (z : StrongPhaseSixParameter) (hz : z ∈ S) (l : List Axis) :
      spatialDifferentialWord (V z) l = spatialDifferentialWord A l +
        ∑ i, phaseSixValueInsertion i ∘ spatialDerivative (T i z) l := by
    change spatialDifferentialWord (fun x => (baseDensityValues units (Y z)
      (phaseSixAuxiliary a z) x).coords) l = _
    rw [phaseSixPhysicalValue_eq hy (hY z hz), spatialDifferentialWord_add hA.smooth
      (SpatialJetMemLp.sum Finset.univ fun i _ => hB z hz i).smooth,
      word_sum _ (fun i _ => (hB z hz i).smooth)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change spatialDifferentialWord (phaseSixValueInsertion i ∘ T i z) l =
      phaseSixValueInsertion i ∘ spatialDifferentialWord (T i z) l
    exact spatialDifferentialWord_clm (phaseSixValueInsertion i)
      (phaseSixValueIncrement_mem hy (hY z hz) (hb z hz) i).smooth l
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · change SpatialJetMemLp ∞ (fun x => (baseDensityValues units (Y z) (phaseSixAuxiliary a z) x).coords)
    rw [phaseSixPhysicalValue_eq hy (hY z hz)]
    exact hA.add (SpatialJetMemLp.sum Finset.univ fun i _ => hB z hz i)
  · intro l hl
    let P := boundedOfTop (spatialDifferentialWord_smooth hA.smooth l 0).continuous (hA.memLp l)
    refine ⟨fun z => P + phaseSixValueBoundedMap l hl z,
      (contDiff_const.add (phaseSixValueBoundedMap l hl).contDiff).contDiffOn, fun z hz => ?_⟩
    funext x
    change (P + phaseSixValueBoundedMap l hl z) x = spatialDifferentialWord (V z) l x
    rw [BoundedContinuousFunction.add_apply, word_eq z hz l, phaseSixValueBoundedMap_apply l hl _
      (fun i => phaseSixValueInput_word_top hy (hY z hz) (he z hz) (hb z hz) i l hl)]
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
    rfl
  · intro l hl hlen L
    let H := L.comp_memLp' (hA₆ l hl)
    let P := H.toLp (L ∘ spatialDifferentialWord A l)
    let W (i : PhaseSixValueSlot) := (L ∘L phaseSixValueInsertion i).compLpL 6 volume ∘L
      strongScalarDerivativeSix l hlen ∘L phaseSixValueInput i
    refine ⟨fun z => P + ∑ i, W i z, contDiffOn_const.add
      (ContDiffOn.sum fun i _ => (W i).contDiff.contDiffOn), fun z hz => ?_⟩
    have hW (i : PhaseSixValueSlot) : ⇑(W i z) =ᵐ[volume]
        (L ∘ phaseSixValueInsertion i) ∘ spatialDerivative (T i z) l :=
      ((L ∘L phaseSixValueInsertion i).coeFn_compLpL
        (strongScalarDerivativeSix l hlen (phaseSixValueInput i z))).trans
        ((phaseSixValueInput_word_six hy (hY z hz) (he z hz) (hb z hz) i l hlen).fun_comp
          (L ∘ phaseSixValueInsertion i))
    filter_upwards [Lp.coeFn_add P (∑ i, W i z), H.coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (W · z), ae_all_iff.mpr hW] with x hx hP hsum hW
    change P x = (L ∘ spatialDifferentialWord A l) x at hP
    simp only [hx, Pi.add_apply, hP, hsum, hW, word_eq z hz l, Function.comp_apply,
      Finset.sum_apply, map_add, map_sum]

end QG.Scalar.Geometry.Dirichlet
