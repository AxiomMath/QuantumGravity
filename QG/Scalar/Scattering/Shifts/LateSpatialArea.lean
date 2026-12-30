import QG.Scalar.Scattering.Shifts.LateSpatialCone
import QG.Scalar.Scattering.Shifts.HardShiftReverseBoxes
import QG.Scalar.Scattering.Shifts.HardShiftReverseMeasurable

/-! The discarded energy strip and angular caps in a fixed reverse fibre. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift
open private measurable_shiftDirection measurable_shiftTotal measurable_shiftBoost
  measurable_shiftUnit from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private unitEnergyLegs occupationLegMeasure_unitEnergyLegs_lt_top
  from QG.Scalar.Scattering.Radial.OccupationRestMeasure
open private reverseAnnulus_finite from QG.Scalar.Scattering.Shifts.HardShiftReverseBoxes

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

/-- Discard the outgoing energy transition strip and the two angular caps
inside the reverse rectangle at spatial total `v`. -/
def lateSpatialBad (D ε η : ℝ) (v : Space3) : Set (HardShiftOutgoingFibre × Sample) :=
  {y | y.1.1 ∈ Icc ε D ∧ ‖y.1.2.1‖ ≤ D ∧ y.2.1 ∈ Icc 0 (2*D) ∧
    (y.1.1 < ε + η ∨ (hardShiftToOutput v y.1 ∈ hardShiftOutputDomain ∧
      lateSpatialCone (hardShiftOutputMap (hardShiftToOutput v y.1)) < 2*η))}

private theorem lateSpatialArea_measurable_cone : Measurable lateSpatialCone := by
  have hq : Measurable (fun k : Shell 3 => nullVec (k 2)) := by
    unfold nullVec
    fun_prop
  have ht : Measurable (total (n := 3)) := measurable_shiftTotal
  have hrest : Measurable (fun k : Shell 3 => rest (total k) (nullVec (k 2))) :=
    measurable_shiftBoost.comp ((ht.fst.prodMk ht.snd.neg).prodMk hq)
  unfold lateSpatialCone
  exact measurable_const.sub ((measurable_shiftDirection.inner
    (measurable_shiftUnit.comp hrest.snd)).pow_const 2)

private theorem lateSpatialArea_measurable_output (v : Space3) :
    Measurable (hardShiftToOutput v) :=
  measurable_hardShiftToOutput_joint.comp (measurable_const.prodMk measurable_id)

attribute [local irreducible] lateSpatialCone hardShiftOutputMap hardShiftToOutput in
theorem measurableSet_lateSpatialBad (D ε η : ℝ) (v : Space3) :
    MeasurableSet (lateSpatialBad D ε η v) := by
  let X := HardShiftOutgoingFibre × Sample
  have he : Measurable (fun y : X => y.1.1) := measurable_fst.fst
  have hq : Measurable (fun y : X => ‖y.1.2.1‖) := measurable_fst.snd.fst.norm
  have hz : Measurable (fun y : X => y.2.1) := measurable_snd.fst
  have hout : Measurable (fun y : X => hardShiftToOutput v y.1) :=
    (lateSpatialArea_measurable_output v).comp measurable_fst
  have hcone : Measurable (fun y : X =>
      lateSpatialCone (hardShiftOutputMap (hardShiftToOutput v y.1))) :=
    lateSpatialArea_measurable_cone.comp (measurable_hardShiftOutputMap.comp hout)
  exact (he measurableSet_Icc).inter
    ((measurableSet_le hq measurable_const).inter
      ((hz measurableSet_Icc).inter
        ((measurableSet_lt he measurable_const).union
          ((measurableSet_hardShiftOutputDomain.preimage hout).inter
            (measurableSet_lt hcone measurable_const)))))

private theorem lateSpatialArea_momentum_finite (D : ℝ) :
    occupationLegMeasure {q : Space3 | ‖q‖ ≤ D} < ⊤ := by
  have hsub : {q : Space3 | ‖q‖ ≤ D} ⊆ unitEnergyLegs ∪ {q | ‖q‖ ∈ Icc 1 D} := by
    intro q hq
    by_cases h : ‖q‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_ge h, hq⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨occupationLegMeasure_unitEnergyLegs_lt_top,
      reverseAnnulus_finite zero_lt_one⟩)

/-- Integrate the angular cap bound over the outgoing energy interval and
the marked momentum ball. -/
private theorem lateSpatialArea_angular (D ε η : ℝ) (v : Space3)
    (hε : 0 < ε) (hη : 0 < η) :
    let K := {q : Space3 | ‖q‖ ≤ D}
    let A : Set HardShiftOutgoingFibre := {o | o.1 ∈ Icc ε D ∧ o.2.1 ∈ K ∧
      hardShiftToOutput v o ∈ hardShiftOutputDomain ∧
      lateSpatialCone (hardShiftOutputMap (hardShiftToOutput v o)) < 2*η}
    hardShiftOutgoingFibreMeasure A ≤
      ENNReal.ofReal D * ENNReal.ofReal (144*η) * (occupationLegMeasure K * phaseTwo univ) := by
  intro K A
  let μ := occupationLegMeasure
  let T := phaseTwo univ
  let c := ENNReal.ofReal (144*η) * T
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  have hout := lateSpatialArea_measurable_output v
  have hcone := lateSpatialArea_measurable_cone.comp (measurable_hardShiftOutputMap.comp hout)
  have hA : MeasurableSet A :=
    (measurable_fst measurableSet_Icc).inter
      ((hK.preimage measurable_snd.fst).inter
        ((measurableSet_hardShiftOutputDomain.preimage hout).inter
          (measurableSet_lt hcone measurable_const)))
  change ((volume : Measure ℝ).prod (μ.prod phaseTwo)) A ≤ _
  rw [Measure.prod_apply hA]
  calc
    _ ≤ ∫⁻ e, (Icc ε D).indicator (fun _ => c * μ K) e := by
      apply lintegral_mono
      intro e
      change (μ.prod phaseTwo) (Prod.mk e ⁻¹' A) ≤ _
      by_cases he : e ∈ Icc ε D
      · have hAe : MeasurableSet (Prod.mk e ⁻¹' A) :=
          hA.preimage (measurable_const.prodMk measurable_id)
        rw [indicator_of_mem he, Measure.prod_apply hAe]
        calc
          _ ≤ ∫⁻ q, K.indicator (fun _ => c) q ∂μ := by
            apply lintegral_mono
            intro q
            let S := (Prod.mk q) ⁻¹' ((Prod.mk e) ⁻¹' A)
            change phaseTwo S ≤ _
            by_cases hq : q ∈ K
            · rw [indicator_of_mem hq]
              by_cases hP : (e,v) ∈ futureCone ∧ (e,v) - nullVec q ∈ futureCone
              · refine (measure_mono ?_).trans (late_spatial_cone_area hP.1 hP.2 hη)
                intro u hu
                change (e ∈ Icc ε D ∧ q ∈ K ∧ _ ∧ _) at hu
                exact hu.2.2.2
              · have hEmpty : S = ∅ := by
                  apply Set.eq_empty_iff_forall_notMem.mpr
                  intro u hu
                  exact hP hu.2.2.1
                simp [hEmpty]
            · have hEmpty : S = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro u hu
                exact hq hu.2.1
              simp [hEmpty, indicator_of_notMem hq]
          _ = c * μ K := lintegral_indicator_const hK c
      · have hEmpty : (Prod.mk e) ⁻¹' A = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro o ho
          exact he ho.1
        simp [hEmpty, indicator_of_notMem he]
    _ = c * μ K * volume (Icc ε D) := lintegral_indicator_const measurableSet_Icc _
    _ ≤ c * μ K * ENNReal.ofReal D := by
      rw [Real.volume_Icc]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sub_le_self _ hε.le)) zero_le
    _ = _ := by dsimp only [c, μ, T]; ac_rfl

/-- Uniform linear measure bound for the discarded part of the reverse rectangle.
The constant depends only on its upper energy bound. -/
theorem late_spatial_area {D : ℝ} (hD : 0 < D) :
    ∃ C ≥ (0 : ℝ), ∀ ε > 0, ∀ η > 0, ∀ v : Space3,
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure) (lateSpatialBad D ε η v) ≤
        ENNReal.ofReal (C * η) := by
  let K := {q : Space3 | ‖q‖ ≤ D}
  let M := occupationLegMeasure K
  let T := phaseTwo univ
  let C := (1 + 144*D) * M.toReal * T.toReal * (2*D) * T.toReal
  have hM : ENNReal.ofReal M.toReal = M :=
    ENNReal.ofReal_toReal (lateSpatialArea_momentum_finite D).ne
  have hT : ENNReal.ofReal T.toReal = T := ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ε hε η hη v
  let U := (Icc 0 (2*D)) ×ˢ (univ : Set Angle)
  let L := (Icc ε (ε+η)) ×ˢ (K ×ˢ (univ : Set Angle))
  let A : Set HardShiftOutgoingFibre := {o | o.1 ∈ Icc ε D ∧ o.2.1 ∈ K ∧
    hardShiftToOutput v o ∈ hardShiftOutputDomain ∧
    lateSpatialCone (hardShiftOutputMap (hardShiftToOutput v o)) < 2*η}
  let ν := hardShiftOutgoingFibreMeasure
  have hsub : lateSpatialBad D ε η v ⊆ (L ∪ A) ×ˢ U := by
    rintro ⟨o,z⟩ ⟨he,hq,hz,hstrip | ⟨hout,hcap⟩⟩
    · exact ⟨Or.inl ⟨⟨he.1,hstrip.le⟩,hq,mem_univ _⟩,hz,mem_univ _⟩
    · exact ⟨Or.inr ⟨he,hq,hout,hcap⟩,hz,mem_univ _⟩
  have hL : ν L = ENNReal.ofReal η * (M * T) := by
    rw [show ν L = volume (Icc ε (ε+η)) * (M*T) by
      simp only [ν, L, M, T, hardShiftOutgoingFibreMeasure, Measure.prod_prod]]
    rw [Real.volume_Icc, add_sub_cancel_left]
  have hU : sampleMeasure U = ENNReal.ofReal (2*D) * T := by
    change ((volume : Measure ℝ).prod phaseTwo) (Icc 0 (2*D) ×ˢ univ) = _
    rw [Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hwidth :
      ENNReal.ofReal η + ENNReal.ofReal D * ENNReal.ofReal (144*η) =
        ENNReal.ofReal ((1+144*D)*η) := by
    rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_add hη.le (by positivity)]
    congr 1
    ring
  calc
    _ ≤ (ν.prod sampleMeasure) ((L ∪ A) ×ˢ U) := measure_mono hsub
    _ = ν (L ∪ A) * sampleMeasure U := Measure.prod_prod _ _
    _ ≤ (ν L + ν A) * sampleMeasure U := mul_le_mul_of_nonneg_right (measure_union_le _ _) zero_le
    _ ≤ (ENNReal.ofReal η * (M*T) +
        ENNReal.ofReal D * ENNReal.ofReal (144*η) * (M*T)) * sampleMeasure U := by
      rw [hL]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (lateSpatialArea_angular D ε η v hε hη)) zero_le
    _ = ENNReal.ofReal ((1+144*D)*η) * (M*T) * (ENNReal.ofReal (2*D) * T) := by
      rw [← add_mul, hwidth, hU]
    _ = _ := by
      rw [← hM, ← hT, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*D),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1+144*D)*η),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1+144*D)*η*(M.toReal*T.toReal))]
      congr 1
      dsimp only [C]
      ring

end QG.Scalar.Scattering
