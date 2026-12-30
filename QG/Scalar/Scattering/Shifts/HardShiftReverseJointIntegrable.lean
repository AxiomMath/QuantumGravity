import QG.Scalar.Scattering.Shifts.HardShiftReverseSlabLimit
import QG.Scalar.Scattering.Shifts.HardShiftReverseInputNorm

/-! Absolute Fubini for the exact matrix entry of a bounded outgoing slab
section against any Cartesian square-integrable incoming section. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow
open private hardShift_cis_norm from QG.Scalar.Scattering.Shifts.HardShiftFreeSample

local instance reverseJointPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseJointFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

local instance reverseJointSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

attribute [local irreducible] hardShiftReverseCoeff hardShiftOutputMap hardShiftToOutput hardShiftIncomingPair in
set_option maxHeartbeats 1300000 in
theorem hardShiftReverseRow_jointIntegrable_on_slab (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D) (t : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} {u : Sector 2}
    (hw : Measurable (fun k => w k a)) (hu : Measurable (fun k => u k s))
    (hu₂ : MemLp (fun k => cartesian c u k s) 2 (volume : Measure (Shell 2)))
    (hwlo : ∀ k, energy k < ε → w k a = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ k, ‖w k a‖ ≤ M) :
    ∀ᵐ v : Space3 ∂volume, Integrable (fun y : HardShiftOutgoingFibre × Sample =>
      conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
        (cis (t*(y.1.1-y.2.1)/c.hbar) *
          ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) * u (hardShiftIncomingPair v y.2) s)))
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure) := by
  obtain ⟨C,hC,hCbd⟩ := hardShiftReverseSlab_coeff_bounded c hB hsmall hε hD
  let Z := hardShiftReverseIncomingBox D
  let O := hardShiftReverseOutgoingBox ε (ε*(ε/c.mass)^6) D
  have hZ : MeasurableSet Z := measurableSet_hardShiftReverseIncomingBox D
  have hO : MeasurableSet O := measurableSet_hardShiftReverseOutgoingBox _ _ _
  have hZfin := hardShiftReverseIncomingBox_finite D
  have hO₀ : 0 < ε*(ε/c.mass)^6 := mul_pos hε (pow_pos (div_pos hε (hardShift_mass_pos c)) _)
  have hOfin := hardShiftReverseOutgoingBox_finite (ε := ε) (D := D) hO₀
  let U := hardShiftReverseInputTest u s
  have hU := hardShiftReverseInputTest_memLp c s hu hu₂
  let := isFiniteMeasure_restrict.mpr hZfin.ne
  have hU₁ : IntegrableOn (fun y => ‖U y‖) Z ((volume : Measure Space3).prod sampleMeasure) :=
    (hU.restrict Z).norm.integrable (by norm_num)
  have hUcuts : ∀ᵐ v : Space3 ∂volume, Integrable
      (fun z : Sample => Z.indicator (fun y => ‖U y‖) (v,z)) sampleMeasure :=
    (hU₁.integrable_indicator hZ).prod_right_ae
  filter_upwards [hUcuts] with v hv
  let A (o : HardShiftOutgoingFibre) (z : Sample) := hardShiftReverseAmplitude c B D v i a s w o z
  let G (y : HardShiftOutgoingFibre × Sample) :=
    conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
      (cis (t*(y.1.1-y.2.1)/c.hbar) *
        ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) * u (hardShiftIncomingPair v y.2) s))
  have hm : Measurable G := by
    have hi : Measurable (fun y : HardShiftOutgoingFibre × Sample => hardShiftIncomingPair v y.2) :=
      measurable_hardShiftIncomingPair_joint.comp (measurable_const.prodMk measurable_snd)
    have ho : Measurable (fun y : HardShiftOutgoingFibre × Sample =>
        hardShiftOutputMap (hardShiftToOutput v y.1)) :=
      measurable_hardShiftOutputMap.comp
        (measurable_hardShiftToOutput_joint.comp (measurable_const.prodMk measurable_fst))
    have hk : Measurable (fun y : HardShiftOutgoingFibre × Sample =>
        (hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_hardShiftReverseCoeff c B D i a s).comp (measurable_const.prodMk measurable_id))
    have hp : Measurable (fun y : HardShiftOutgoingFibre × Sample => cis (t*(y.1.1-y.2.1)/c.hbar)) := by
      unfold cis
      fun_prop
    exact (Complex.continuous_conj.measurable.comp (hw.comp ho)).mul (hp.mul (hk.mul (hu.comp hi)))
  have hConst : Integrable (O.indicator (fun _ => C*M)) hardShiftOutgoingFibreMeasure :=
    (integrableOn_const hOfin.ne).integrable_indicator hO
  have hPrice (y : HardShiftOutgoingFibre × Sample) :
      ‖G y‖ = ‖A y.1 y.2‖ * ‖u (hardShiftIncomingPair v y.2) s‖ := by
    simp only [G,A,hardShiftReverseAmplitude,norm_mul,Complex.norm_conj,hardShift_cis_norm,one_mul]
    ring
  refine (hConst.mul_prod hv).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖G y‖ ≤ O.indicator (fun _ => C*M) y.1 * Z.indicator (fun p => ‖U p‖) (v,y.2)
  rw [hPrice]
  by_cases ha : A y.1 y.2 = 0
  · rw [ha,norm_zero,zero_mul]
    exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg hC hM) _)
      (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · have hs := hardShiftReverseAmplitude_support c hB hsmall hε hwlo ha
    have hk : hardShiftReverseCoeff c B D v i a s y.1 y.2 ≠ 0 := by
      intro h
      simp [A,hardShiftReverseAmplitude,h] at ha
    have hy := hardShiftReverseCoeff_incomingFuture c B D hk
    rw [indicator_of_mem hs.2.1,indicator_of_mem hs.2.2]
    have hUeq : U (v,y.2) = u (hardShiftIncomingPair v y.2) s := indicator_of_mem hy _
    rw [hUeq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [A]
    rw [hardShiftReverseAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hCbd _ _ _ _ _ _ hs.1) (hwbd _) (norm_nonneg _) hC

end QG.Scalar.Scattering
