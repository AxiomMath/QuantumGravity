import QG.Scalar.Measurements.Survey.Apparatus.NativeWriterTerminal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Physical work of the original written pulse at every stop. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology Interval

namespace QG.Scalar.Laboratory.NativeWriterAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
  QG.Witness QG.Recognition
open QG.ScalarModel.Stations (envelope)
open private reached_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

variable (W : Writer w S P A E β L C)

private def generator : Op W.lab.H := ∑ j, (1 + W.V j)

/-- The exact physical scalar in front of the complete writer generator. -/
def pulseCoefficient (t : ℝ) : ℝ := c.hbar / L * W.h (t / L - 2 * W.σ)

private theorem drive_eq : W.F = fun t => pulseCoefficient W t • generator W := by
  rw [W.program]
  funext t
  by_cases ht : |t / L - 2 * W.σ| ≤ W.σ
  · simp [envelope, ht, pulseCoefficient, generator]
  · have hz : W.h (t / L - 2 * W.σ) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => ht (abs_le.mpr (W.length.2.2.1.2.2.1 hm)))
    simp [envelope, ht, hz, pulseCoefficient, generator]

private theorem coefficient_smooth : ContDiff ℝ 2 (pulseCoefficient W) := by
  unfold pulseCoefficient
  exact contDiff_const.mul ((W.length.2.2.1.2.1 2).comp (by fun_prop))

private theorem drive_smooth : ContDiff ℝ 2 W.F := by
  rw [drive_eq]
  exact (coefficient_smooth W).smul contDiff_const

private theorem derivative_eq (t : ℝ) : deriv W.F t = deriv (pulseCoefficient W) t • generator W := by
  rw [drive_eq, deriv_smul_const ((coefficient_smooth W).differentiable (by norm_num) t)]

private theorem derivative_selfAdjoint (t : ℝ) : IsSelfAdjoint (deriv W.F t) := by
  have hG : IsSelfAdjoint (generator W) := by
    apply isSelfAdjoint_sum
    intro j _
    exact (show IsSelfAdjoint (1 : Op W.lab.H) by simp [IsSelfAdjoint]).add (W.cuts j).1
  rw [derivative_eq]
  simp [IsSelfAdjoint, star_smul, hG.star_eq]

private theorem generator_norm : ‖generator W‖ ≤ 2 * (k.s : ℝ) := by
  unfold generator
  calc
    _ ≤ ∑ j : Fin k.s, ‖1 + W.V j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k.s, (2 : ℝ) := Finset.sum_le_sum fun j _ =>
      (norm_add_le _ _).trans (by
        have hOne : ‖(1 : Op W.lab.H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith only [hOne, (W.cuts j).2.1])
    _ = _ := by simp [mul_comm]

theorem drive_norm_bound (t : ℝ) : ‖W.F t‖ ≤ 2 * (k.s : ℝ) * |pulseCoefficient W t| := by
  rw [drive_eq, norm_smul, Real.norm_eq_abs, mul_comm (2 * (k.s : ℝ))]
  exact mul_le_mul_of_nonneg_left (generator_norm W) (abs_nonneg _)

private theorem switchTrace (hL : 0 < L) : SwitchTrace W.F 0 (3*L*W.σ) := by
  have hpulse := W.length.2.2.1
  have hs : Function.support W.h ⊆ Ioo (-W.σ) W.σ := by
    rw [← interior_Icc]
    exact interior_maximal (subset_closure.trans hpulse.2.2.1) (hpulse.2.1 0).continuous.isOpen_support
  have hstart : W.h (-(2*W.σ)) = 0 := by
    by_contra h
    have hp := hs h
    linarith only [hp.1, hpulse.1]
  have hstop : W.h W.σ = 0 := by
    by_contra h
    exact (lt_irrefl _ (hs h).2)
  have hd := (drive_smooth W).differentiable (by norm_num)
  have hc : Continuous (deriv W.F) := ((drive_smooth W).deriv' (n := 1)).continuous
  refine ⟨W.actual.1, ⟨?_, ?_⟩, Eventually.of_forall hd,
    Eventually.of_forall (derivative_selfAdjoint W), hc.intervalIntegrable _ _, fun t _ => ?_⟩
  · simp [drive_eq, pulseCoefficient, hstart]
  · have ha : 3*L*W.σ / L - 2*W.σ = W.σ := by
      field_simp [hL.ne']
      ring
    simp [drive_eq, pulseCoefficient, ha, hstop]
  · exact (intervalIntegral.integral_deriv_eq_sub (fun t _ => hd t) (hc.intervalIntegrable _ _)).symm

private theorem prefix_read_abs_le_norm (ρ : State k.Message) (t : ℝ) (B : Op W.lab.H) :
    |(ρ.read (W.powerPrefix t B)).re| ≤ ‖B‖ := by
  obtain ⟨σ, hσ⟩ := channelState (WriterAdmission.jointChannel W t) ρ
  rw [← WriterAdmission.jointPull, hσ]
  exact (Complex.abs_re_le_norm _).trans (readBound _ _)

private theorem restricted_read_measurable (ρ : State k.Message) (G : ℝ → Op W.lab.H)
    (hG : ContinuousOn G (Icc 0 (3*L*W.σ))) :
    AEMeasurable (fun t => ρ.read (W.powerPrefix t (G t))) (volume.restrict (Icc 0 (3*L*W.σ))) := by
  let I := Icc 0 (3*L*W.σ)
  let π : ℝ → I := projIcc 0 (3*L*W.σ) W.actual.1
  obtain ⟨z, hz⟩ := channelState (WriterAdmission.startChannel W) ρ
  have hU (v : W.lab.H.E) : Continuous fun s : I => W.U s.val v :=
    continuousOn_iff_continuous_domRestrict.mp (reached_continuous W.actual v)
  have hG' : Continuous fun s : I => G s.val :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hread : Measurable fun t : ℝ => ∑' j : ℕ,
      ⟪W.U (π t).val (z.vec j), G (π t).val (W.U (π t).val (z.vec j))⟫_ℂ := by
    apply Measurable.tsum
    intro j
    exact (((hU (z.vec j)).inner (hG'.clm_apply (hU (z.vec j)))).comp continuous_projIcc).measurable
  refine hread.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have hπ : (π t).val = t := congrArg Subtype.val (projIcc_of_mem _ ht)
  simp only [hπ, Writer.powerPrefix, Function.comp_apply]
  rw [← WriterAdmission.startPull W, hz, ← rotationPull]
  simp only [Density.read, rotationInner]

/-- Both stipulated positive-work integrals are well defined on every
message through the actual laboratory trajectory. -/
theorem writer_powerTrace (hL : 0 < L) : PowerTrace W.F W.powerPrefix 0 (3*L*W.σ) := by
  have hder : Continuous (deriv W.F) := ((drive_smooth W).deriv' (n := 1)).continuous
  have hnorm : IntegrableOn (fun t => ‖deriv W.F t‖) (Icc 0 (3*L*W.σ)) :=
    hder.norm.continuousOn.integrableOn_Icc
  have hpos : ContinuousOn (fun t => (deriv W.F t)⁺) (Icc 0 (3*L*W.σ)) := by
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hder.continuousOn
    simp only [CFC.posPart_def]
    apply (continuousOn_cfcₙ (Op W.lab.H) (isCompact_closedBall (0 : ℝ) R)
      (fun y : ℝ => y⁺) continuous_posPart.continuousOn (by simp)).comp hder.continuousOn
    intro t ht
    have hsym := derivative_selfAdjoint W t
    refine ⟨hsym, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le _ hy hsym).trans
      (hR t ht)
  refine ⟨switchTrace W hL, fun ρ => ?_, fun ρ => ?_⟩
  · have hm := (restricted_read_measurable W ρ (deriv W.F) hder.continuousOn).re
    apply Integrable.mono hnorm (aemeasurable_const.max hm).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_of_nonneg (norm_nonneg _)]
      exact max_le (norm_nonneg _) ((le_abs_self _).trans (prefix_read_abs_le_norm W ρ t _))
  · apply Integrable.mono hnorm (restricted_read_measurable W ρ
      (fun t => (deriv W.F t)⁺) hpos).re.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      exact (prefix_read_abs_le_norm W ρ t _).trans (operatorPower_norm W.F t)

/-- Bound every written prefix by the actual pulse variation, with the
offsets and every compressed exchange retained. -/
theorem writer_work_le_pulseVariation (ρ : State k.Message) (t : ℝ) :
    W.powerBill ρ t ≤ ∫⁻ s in Icc 0 (min (3*L*W.σ) t),
      ENNReal.ofReal (2 * (k.s : ℝ) * |deriv (pulseCoefficient W) s|) := by
  refine (billedWork_le_variation W.F W.powerPrefix ρ (prefix_read_abs_le_norm W ρ) _ _ t).trans ?_
  apply lintegral_mono
  intro s
  apply ENNReal.ofReal_le_ofReal
  rw [derivative_eq, norm_smul, Real.norm_eq_abs, mul_comm (2 * (k.s : ℝ))]
  exact mul_le_mul_of_nonneg_left (generator_norm W) (abs_nonneg _)

/-- Every stop has a finite bill as a consequence of the bounded smooth drive. -/
theorem writer_work_finite (ρ : State k.Message) (t : ℝ) : W.powerBill ρ t ≠ ⊤ := by
  have hd := ((coefficient_smooth W).deriv' (n := 1)).continuous
  have hInt : IntegrableOn (fun s => 2 * (k.s : ℝ) * |deriv (pulseCoefficient W) s|)
      (Icc 0 (3*L*W.σ)) := (continuous_const.mul hd.abs).continuousOn.integrableOn_Icc
  apply ne_of_lt
  refine (writer_work_le_pulseVariation W ρ t).trans_lt ?_
  apply lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ t)))
  exact lt_of_le_of_lt (lintegral_mono fun s => Real.ofReal_le_enorm _) hInt.hasFiniteIntegral

local notation "budget" => WriterAdmission.workBudget (c := c) (N := N) (L := L) (C := C) (b := b)

/-- The pulse estimates supply the two bounded-drive clauses of `Writer.price`.
The physical first-moment estimates remain inputs for this construction. -/
theorem writer_price_of_pulse_bounds (hL : 0 < L)
    (base : L/C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C*L)
    (incoming : ∀ ρ : State k.Message, MeanBound (equipmentFor W ρ) W.lab.A budget)
    (variation : (∫⁻ s in Icc 0 (3*L*W.σ),
      ENNReal.ofReal (2 * (k.s : ℝ) * |deriv (pulseCoefficient W) s|)) ≤ ENNReal.ofReal budget)
    (amplitude : ∀ t ∈ Icc 0 (3*L*W.σ), 2 * (k.s : ℝ) * |pulseCoefficient W t| ≤ budget)
    (energy : ∀ t ∈ Icc 0 (3*L*W.σ), ∀ ρ : State k.Message,
      ∃ σ, Reduced (W.powerPrefix t) ρ σ ∧ TotalPrice W.lab σ (stateMean W.field x.D.energy + budget)) :
    W.price := by
  refine ⟨base.1, base.2, fun ρ => ⟨equipmentFor W ρ, equipmentFor_reduced W ρ, incoming ρ⟩,
    writer_powerTrace W hL, fun t ht ρ => ⟨?_, ?_⟩⟩
  · exact (writer_work_le_pulseVariation W ρ t).trans
      ((lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ t))).trans variation)
  · obtain ⟨σ, hσ, hprice⟩ := energy t ht ρ
    exact ⟨σ, hσ, hprice, (Complex.abs_re_le_norm _).trans
      ((readBound _ _).trans ((drive_norm_bound W t).trans (amplitude t ht)))⟩

end QG.Scalar.Laboratory.NativeWriterAdmission
