import QG.Scalar.Scattering.Shifts.FieldChart
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator
import QG.Scalar.Scattering.Shifts.HardShiftReverseInputNorm
import QG.Scalar.Scattering.Shifts.HardShiftReversePairing
import QG.Scalar.Scattering.Shifts.HardShiftReverseBoxes
import QG.Scalar.Scattering.Shifts.HardShiftReverseCoeffBound
import QG.Scalar.Scattering.Shifts.HardShiftReverseMeasurable

/-! The bounded hard-shift slab on the physical input and output charts. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShiftOutputEquiv hardShiftOutputEquiv_preserves
  from QG.Scalar.Scattering.Shifts.HardShiftReversePairing
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

/-- The incoming two-leg chart with fixed spatial total. -/
def fieldShiftIn : FieldChart sampleMeasure 0 where
  domain := hardShiftReverseInputDomain
  point y := hardShiftIncomingPair y.1 y.2
  meas := measurableSet_hardShiftReverseInputDomain
  measurable := measurable_hardShiftIncomingPair_joint
  law := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf measurable_hardShiftIncomingPair_joint,
      ← lintegral_indicator measurableSet_hardShiftReverseInputDomain]
    exact hardShiftReverseInput_lintegral hf
  total_eq y hy := congrArg Prod.snd (total_boostedRestPair (y.2.1, y.1) hy y.2.2)

/-- The outgoing three-leg chart with fixed spatial total. -/
def fieldShiftOut : FieldChart hardShiftOutgoingFibreMeasure 1 where
  domain := hardShiftOutputEquiv ⁻¹' hardShiftOutputDomain
  point y := hardShiftOutputMap (hardShiftToOutput y.1 y.2)
  meas := measurableSet_hardShiftOutputDomain.preimage hardShiftOutputEquiv.measurable
  measurable := measurable_hardShiftOutputMap.comp hardShiftOutputEquiv.measurable
  law := by
    change (((volume : Measure Space3).prod hardShiftOutgoingFibreMeasure).restrict
      (hardShiftOutputEquiv ⁻¹' hardShiftOutputDomain)).map
        (hardShiftOutputMap ∘ hardShiftOutputEquiv) = _
    rw [← Measure.map_map measurable_hardShiftOutputMap hardShiftOutputEquiv.measurable,
      ← hardShiftOutputEquiv.restrict_map, hardShiftOutputEquiv_preserves.map_eq]
    exact hardShiftOutputMeasure_map
  total_eq y hy := by
    change hardShiftToOutput y.1 y.2 ∈ hardShiftOutputDomain at hy
    exact congrArg Prod.snd (hardShiftTriple_total hy.1 hy.2 y.2.2.2)

/-- The physical reverse coefficient on the outgoing energy slab above `ε`. -/
def fieldShiftKernel (c : Constants) (B ε : ℝ) (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (z : (Shell n × Space3) × HardShiftOutgoingFibre × Sample) : ℂ :=
  if ε < z.2.1.1 then (hardShiftReverseCoeff c B c.mass z.1.2 i a s z.2.1 z.2.2 : ℂ) else 0

private theorem fieldShiftKernel_measurable (c : Constants) (B ε : ℝ) (n : ℕ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) : Measurable (fieldShiftKernel c B ε n i a s) := by
  unfold fieldShiftKernel
  exact (Complex.continuous_ofReal.measurable.comp
    ((measurable_hardShiftReverseCoeff c B c.mass i a s).comp
      (measurable_fst.snd.prodMk measurable_snd))).ite
      (measurableSet_lt measurable_const measurable_snd.fst.fst) measurable_const

private theorem fieldShiftKernel_coeff_ne_zero {c : Constants} {B ε : ℝ} {n : ℕ}
    {i : Fin 2} {a : Spins 3} {s : Spins 2} {b : Shell n × Space3}
    {y : HardShiftOutgoingFibre} {z : Sample}
    (h : fieldShiftKernel c B ε n i a s (b,y,z) ≠ 0) :
    ε < y.1 ∧ hardShiftReverseCoeff c B c.mass b.2 i a s y z ≠ 0 := by
  by_cases hy : ε < y.1
  · exact ⟨hy, fun hzero => h (by simp [fieldShiftKernel, hy, hzero])⟩
  · exact (h (by simp [fieldShiftKernel, hy])).elim

theorem fieldShiftKernel_bound {c : Constants} {B ε : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2) :
    FieldFibreBound (fieldChartBase n) sampleMeasure hardShiftOutgoingFibreMeasure
      (fieldShiftKernel c B ε n i a s) := by
  obtain ⟨C,hC,hbound⟩ := hardShiftReverseSlab_coeff_bounded c hB hb hε hεm
  let O := hardShiftReverseOutgoingBox ε (ε * (ε / c.mass)^6) c.mass
  let I : Set Sample := Icc 0 (2 * c.mass) ×ˢ univ
  let R := O ×ˢ I
  let η := hardShiftOutgoingFibreMeasure.prod sampleMeasure
  have hR : MeasurableSet R := (measurableSet_hardShiftReverseOutgoingBox _ _ _).prod
    (measurableSet_Icc.prod MeasurableSet.univ)
  have hρ : 0 < ε * (ε / c.mass)^6 := mul_pos hε (pow_pos (div_pos hε (hardShift_mass_pos c)) _)
  have hRfin : η R < ⊤ := by
    rw [show η R = hardShiftOutgoingFibreMeasure O * sampleMeasure I from Measure.prod_prod _ _]
    apply ENNReal.mul_lt_top (hardShiftReverseOutgoingBox_finite hρ)
    rw [sampleMeasure, show I = Icc 0 (2 * c.mass) ×ˢ univ from rfl, Measure.prod_prod]
    exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (measure_lt_top _ _)
  let G := R.indicator (fun _ => C^2)
  have hG : Integrable G η := (integrableOn_const hRfin.ne).integrable_indicator hR
  have hG₀ : ∀ z, 0 ≤ G z := fun z => indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hK := fieldShiftKernel_measurable c B ε n i a s
  refine ⟨hK, ∫ z, G z ∂η, integral_nonneg hG₀, ae_of_all _ fun b => ?_⟩
  have hKm : AEStronglyMeasurable (fun z => fieldShiftKernel c B ε n i a s (b,z)) η :=
    (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hle : ∀ᵐ z ∂η, ‖fieldShiftKernel c B ε n i a s (b,z)‖ ^ 2 ≤ G z := by
    refine ae_of_all _ fun z => ?_
    by_cases hz : fieldShiftKernel c B ε n i a s (b,z) = 0
    · simpa only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hG₀ z
    · obtain ⟨he,hne⟩ := fieldShiftKernel_coeff_ne_zero hz
      have hm := hardShiftReverseCoeff_mem_boxes c hB hb hε he.le hne
      have hmem : z ∈ R := ⟨hm.1, hm.2.2⟩
      rw [show G z = C^2 from indicator_of_mem hmem _, fieldShiftKernel, ite_eq_left he,
        Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound b.2 i a s z.1 z.2 he.le) 2
  have hI : Integrable (fun z => ‖fieldShiftKernel c B ε n i a s (b,z)‖ ^ 2) η :=
    hG.mono' (hKm.norm.pow 2) (hle.mono fun _ hz => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨(memLp_two_iff_integrable_sq_norm hKm).mpr hI, integral_mono_ae hI hG hle⟩

theorem fieldShiftKernel_support {c : Constants} {B ε : ℝ} {n : ℕ}
    {i : Fin 2} {a : Spins 3} {s : Spins 2} (b : Shell n × Space3)
    (y : HardShiftOutgoingFibre) (z : Sample)
    (h : fieldShiftKernel c B ε n i a s (b,y,z) ≠ 0) :
    (b.2,z) ∈ fieldShiftIn.domain ∧ (b.2,y) ∈ fieldShiftOut.domain := by
  have hc := (fieldShiftKernel_coeff_ne_zero h).2
  refine ⟨hardShiftReverseCoeff_incomingFuture c B c.mass hc, ?_⟩
  change hardShiftToOutput b.2 y ∈ hardShiftOutputDomain
  by_contra hy
  apply hc
  unfold hardShiftReverseCoeff
  exact ite_eq_right (fun hguard => hy hguard.1)

private theorem fieldShiftKernel_lower_coefficient {c : Constants} {B ε : ℝ}
    (hεm : ε ≤ c.mass) (v : Space3) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (y : HardShiftOutgoingFibre) (z : Sample) :
    hardShiftReverseCoeff c B ε v i a s y z =
      if ε < y.1 then 0 else hardShiftReverseCoeff c B c.mass v i a s y z := by
  by_cases hy : hardShiftToOutput v y ∈ hardShiftOutputDomain
  · have hE : energy (hardShiftOutputMap (hardShiftToOutput v y)) = y.1 :=
      congrArg Prod.fst (hardShiftTriple_total hy.1 hy.2 y.2.2)
    by_cases he : ε < y.1
    · have hcut : ¬ energy (hardShiftOutputMap (hardShiftToOutput v y)) ≤ ε := by
        rwa [hE, not_le]
      simp only [ite_eq_left he, hardShiftReverseCoeff, hcut, false_and, and_false, ite_false]
    · have hcut : energy (hardShiftOutputMap (hardShiftToOutput v y)) ≤ ε :=
        hE ▸ le_of_not_gt he
      simp only [ite_eq_right he, hardShiftReverseCoeff, hcut, hcut.trans hεm, true_and]
  · simp only [hardShiftReverseCoeff, hy, false_and, ite_false, ite_self]

open private FieldFibreBound.rows_integrable
  from QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator

set_option maxHeartbeats 950000 in
theorem fieldShiftKernel_apply {c : Constants} {B ε : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (n : ℕ) (a : Spins 3) (U : Shell n → Sector 2)
    (hU : ∀ s, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 s))
    (f : Spins 2 → Lp ℂ 2 ((fieldChartBase n).prod sampleMeasure))
    (hf : ∀ s, ⇑(f s) =ᵐ[(fieldChartBase n).prod sampleMeasure] fun z =>
      fieldShiftIn.domain.indicator (fun y => U z.1.1 (fieldShiftIn.point y) s) (z.1.2,z.2)) :
    ⇑(∑ i, ∑ s, (fieldShiftKernel_bound hB hb hε hεm n i a s).operator (f s))
      =ᵐ[(fieldChartBase n).prod hardShiftOutgoingFibreMeasure] fun z =>
      fieldShiftOut.domain.indicator (fun y =>
        hardShiftFreeMarked c B c.mass 0 (U z.1.1) (fieldShiftOut.point y) a -
          hardShiftFreeMarked c B ε 0 (U z.1.1) (fieldShiftOut.point y) a) (z.1.2,z.2) := by
  let σ := fieldChartBase n
  let ν := hardShiftOutgoingFibreMeasure
  let H (i : Fin 2) (s : Spins 2) := fieldShiftKernel_bound hB hb hε hεm n i a s
  let F (i : Fin 2) (s : Spins 2) := (H i s).operator (f s)
  let G (p : (Shell n × Space3) × HardShiftOutgoingFibre) (i : Fin 2) (s : Spins 2) (z : Sample) :=
    fieldShiftKernel c B ε n i a s (p.1,p.2,z) * U p.1.1 (hardShiftIncomingPair p.1.2 z) s
  have hrows (i : Fin 2) (s : Spins 2) :
      ∀ᵐ p ∂σ.prod ν, F i s p = (∫ z, G p i s z ∂sampleMeasure) ∧
        Integrable (G p i s) sampleMeasure := by
    have hfs := (quasiMeasurePreserving_fst (μ := σ) (ν := ν)).ae (ae_ae_of_ae_prod (hf s))
    filter_upwards [(H i s).operator_ae (f s), FieldFibreBound.rows_integrable (H i s) (Lp.memLp (f s)), hfs]
      with p hp hi hs
    have hg : (fun z => fieldShiftKernel c B ε n i a s (p.1,p.2,z) * f s (p.1,z))
        =ᵐ[sampleMeasure] G p i s := by
      filter_upwards [hs] with z hz
      by_cases hk : fieldShiftKernel c B ε n i a s (p.1,p.2,z) = 0
      · simp only [G, hk, zero_mul]
      · have hz' := (fieldShiftKernel_support p.1 p.2 z hk).1
        rw [hz, indicator_of_mem hz']
        rfl
    exact ⟨hp.trans (integral_congr_ae hg), hi.congr hg⟩
  have hrows_all := ae_all_iff.mpr fun i : Fin 2 => ae_all_iff.mpr fun s : Spins 2 => hrows i s
  have hsums := ae_all_iff.mpr fun i : Fin 2 => Lp.coeFn_finsetSum Finset.univ (F i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ s, F i s), hsums, hrows_all]
    with p hp hps hrow
  change (∑ i, ∑ s, F i s) p = _
  rw [hp, Finset.sum_apply]
  simp_rw [hps, Finset.sum_apply, fun i s => (hrow i s).1]
  let v := p.1.2
  let y := p.2
  let u := U p.1.1
  have hu (s : Spins 2) : Measurable (fun k => u k s) :=
    (hU s).comp (measurable_const.prodMk measurable_id)
  have hind : fieldShiftOut.domain.indicator (fun z =>
      hardShiftFreeMarked c B c.mass 0 u (fieldShiftOut.point z) a -
        hardShiftFreeMarked c B ε 0 u (fieldShiftOut.point z) a) (v,y) =
      hardShiftOutputDomain.indicator (fun z => hardShiftFreeMarked c B c.mass 0 u
        (hardShiftOutputMap z) a) (hardShiftToOutput v y) -
      hardShiftOutputDomain.indicator (fun z => hardShiftFreeMarked c B ε 0 u
        (hardShiftOutputMap z) a) (hardShiftToOutput v y) := by
    by_cases hdom : hardShiftToOutput v y ∈ hardShiftOutputDomain
    · have hdom' : (v,y) ∈ fieldShiftOut.domain := hdom
      rw [indicator_of_mem hdom', indicator_of_mem hdom, indicator_of_mem hdom]
      rfl
    · have hdom' : (v,y) ∉ fieldShiftOut.domain := hdom
      simp only [indicator_of_notMem hdom', indicator_of_notMem hdom, sub_zero]
  change (∑ i, ∑ s, ∫ z, G p i s z ∂sampleMeasure) = _
  rw [hind, hardShiftFreeMarked_eq_fixedTotalRows c B c.mass 0 v y a hu,
    hardShiftFreeMarked_eq_fixedTotalRows c B ε 0 v y a hu]
  simp only [zero_mul, zero_div, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  simp_rw [fieldShiftKernel_lower_coefficient hεm]
  by_cases he : ε < y.1
  · simp only [ite_eq_left he, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, integral_zero,
      sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hg (s : Spins 2) (z : Sample) : G p i s z =
        (hardShiftReverseCoeff c B c.mass v i a s y z : ℂ) * u (hardShiftIncomingPair v z) s := by
      simp only [G, fieldShiftKernel, show ε < p.2.1 from he, ite_true, v, y, u]
    simp_rw [← hg]
    exact (integral_finsetSum _ (fun s _ => (hrow i s).2)).symm
  · simp only [ite_eq_right he, sub_self]
    have hg (i : Fin 2) (s : Spins 2) (z : Sample) : G p i s z = 0 := by
      simp only [G, fieldShiftKernel, show ¬ε < p.2.1 from he, ite_false, zero_mul]
    simp only [hg, integral_zero, Finset.sum_const_zero]

end QG.Scalar.Scattering
