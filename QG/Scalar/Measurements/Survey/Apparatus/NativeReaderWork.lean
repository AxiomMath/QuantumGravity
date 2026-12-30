import QG.Scalar.Measurements.Survey.Apparatus.NativeReaderPrice
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Positive explicit work on the original masked reader trajectory. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology Interval

namespace QG.Scalar.Laboratory.NativeReaderAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
  QG.Witness QG.Recognition
open QG.ScalarModel.Stations (Record envelope)
open private reached_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact
open private initialChannel initialPull from QG.Scalar.Measurements.Survey.Apparatus.NativeReaderTerminal

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

variable (D : Reader w S A T)

private theorem drive_smooth (M : Mask) (r : Record) :
    ContDiff ℝ 2 (receiveDrive D M r) := by
  unfold receiveDrive authorizedSwitch
  apply ContDiff.sum
  intro j _
  split
  · let U : Op D.lab.H := 1 + D.programV M r j
    let s := D.date r j
    have henv : envelope c L s D.σ D.h U =
        fun t => (c.hbar / L * D.h (t / L - s)) • U := by
      funext t
      by_cases ht : |t / L - s| ≤ D.σ
      · simp [envelope, ht]
      · have hz : D.h (t / L - s) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => ht (abs_le.mpr (D.pulseLaw.2.2.1 hm)))
        simp [envelope, ht, hz]
    change ContDiff ℝ 2 (envelope c L s D.σ D.h U)
    rw [henv]
    exact (contDiff_const.mul ((D.pulseLaw.2.1 2).comp (by fun_prop))).smul contDiff_const
  · exact contDiff_const

private theorem drive_zero_off (hL : 0 < L) (M : Mask) (r : ↥T.records) {t : ℝ}
    (ht : t ≤ L*T.finish ∨ L*P.time ≤ t) : receiveDrive D M r.val t = 0 := by
  unfold receiveDrive authorizedSwitch
  apply Finset.sum_eq_zero
  intro j _
  split
  · have hdate := ((D.place.2.2.2.2 r.val r.property).1 j)
    unfold envelope
    refine ite_eq_right fun hs => ?_
    obtain ⟨hl, hu⟩ := abs_le.mp hs
    have hLo : D.date r.val j - D.σ ≤ t / L := by linarith
    have hHi : t / L ≤ D.date r.val j + D.σ := by linarith
    rcases ht with ht | ht
    · exact (not_le_of_gt hdate.1) (hLo.trans ((div_le_iff₀ hL).mpr (by simpa only [mul_comm] using ht)))
    · exact (not_le_of_gt hdate.2.1) (((le_div_iff₀ hL).mpr (by simpa only [mul_comm] using ht)).trans hHi)
  · rfl

private theorem drive_deriv_selfAdjoint (hL : 0 < L) (M : Mask) (r : ↥T.records) (t : ℝ) :
    IsSelfAdjoint (deriv (receiveDrive D M r.val) t) := by
  let V := receiveDrive D M r.val
  let a := L*T.finish
  let b := L*P.time
  have hv : ContDiff ℝ 2 V := drive_smooth D M r.val
  have hdiff : Differentiable ℝ V := hv.differentiable (by norm_num)
  have hsym (t : ℝ) : IsSelfAdjoint (V t) := by
    by_cases ht : t ∈ Icc a b
    · exact (D.evolve M r.val r.property).2.1 t ht
    · have hzero := drive_zero_off D hL M r
        (show t ≤ a ∨ b ≤ t from by
          rw [mem_Icc, not_and_or] at ht
          exact ht.imp (fun h => (lt_of_not_ge h).le) (fun h => (lt_of_not_ge h).le))
      change V t = 0 at hzero
      rw [hzero]
      simp
  let F : Op D.lab.H →L[ℝ] Op D.lab.H := (starL ℝ).toContinuousLinearMap
  have he : F ∘ V = V := funext fun s => (hsym s).star_eq
  have hd := F.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  rw [he] at hd
  exact (hdiff t).hasDerivAt.unique hd |>.symm

private theorem switchTrace (hL : 0 < L) (M : Mask) (r : ↥T.records) :
    SwitchTrace (receiveDrive D M r.val) (L*T.finish) (L*P.time) := by
  let V := receiveDrive D M r.val
  let a := L*T.finish
  let b := L*P.time
  have hv : ContDiff ℝ 2 V := drive_smooth D M r.val
  have hdiff : Differentiable ℝ V := hv.differentiable (by norm_num)
  have hder : Continuous (deriv V) := (hv.deriv' (n := 1)).continuous
  have hab : a ≤ b := (D.evolve M r.val r.property).1
  refine ⟨hab, ⟨drive_zero_off D hL M r (Or.inl le_rfl),
    drive_zero_off D hL M r (Or.inr le_rfl)⟩,
    Eventually.of_forall hdiff, Eventually.of_forall (drive_deriv_selfAdjoint D hL M r),
    hder.intervalIntegrable a b, fun t _ => ?_⟩
  exact (intervalIntegral.integral_deriv_eq_sub (fun s _ => hdiff s) (hder.intervalIntegrable a t)).symm

private theorem restricted_read_measurable (M : Mask) (r : ↥T.records)
    (stock : State x.H) (G : ℝ → Op D.lab.H)
    (hG : ContinuousOn G (Icc (L*T.finish) (L*P.time))) :
    AEMeasurable (fun t => stock.read (ReaderAdmission.readerPrefix D M r.val t (G t)))
      (volume.restrict (Icc (L*T.finish) (L*P.time))) := by
  let a := L*T.finish
  let b := L*P.time
  let I := Icc a b
  let π : ℝ → I := projIcc a b (D.evolve M r.val r.property).1
  obtain ⟨z, hz⟩ := channelState (initialChannel D) stock
  have hU (v : D.lab.H.E) : Continuous fun s : I => D.U M r.val s.val v :=
    continuousOn_iff_continuous_domRestrict.mp
      (reached_continuous (D.evolve M r.val r.property) v)
  have hG' : Continuous fun s : I => G s.val :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hread : Measurable fun t : ℝ => ∑' j : ℕ,
      ⟪D.U M r.val (π t).val (z.vec j), G (π t).val (D.U M r.val (π t).val (z.vec j))⟫_ℂ := by
    apply Measurable.tsum
    intro j
    exact (((hU (z.vec j)).inner (hG'.clm_apply (hU (z.vec j)))).comp continuous_projIcc).measurable
  refine hread.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have hπ : (π t).val = t := congrArg Subtype.val (projIcc_of_mem _ ht)
  simp only [hπ, ReaderAdmission.readerPrefix, Function.comp_apply]
  rw [← initialPull D, hz, ← rotationPull]
  simp only [Density.read, rotationInner]

private theorem prefix_read_abs_le_norm (M : Mask) (r : Record)
    (stock : State x.H) (t : ℝ) (B : Op D.lab.H) :
    |(stock.read (ReaderAdmission.readerPrefix D M r t B)).re| ≤ ‖B‖ := by
  rw [← prefixStock_reduced D M r stock t B]
  exact (Complex.abs_re_le_norm _).trans (readBound _ _)

/-- The full laboratory derivative bounds both positive-work bills
through each reached prefix. -/
theorem reader_work_le_variation (M : Mask) (r : Record) (stock : State x.H) (t : ℝ) :
    ReaderAdmission.work D M r stock t ≤
      switchVariation (receiveDrive D M r) (L*T.finish) (L*P.time) t :=
  billedWork_le_variation _ _ stock (prefix_read_abs_le_norm D M r stock) _ _ _

/-- Smooth reader pulses give both stipulated positive work integrals
on the actual masked trajectory, including after a veto. -/
theorem reader_powerTrace (hL : 0 < L) (M : Mask) (r : ↥T.records) :
    PowerTrace (receiveDrive D M r.val) (ReaderAdmission.readerPrefix D M r.val)
      (L*T.finish) (L*P.time) := by
  let a := L*T.finish
  let b := L*P.time
  let V := receiveDrive D M r.val
  let Φ := ReaderAdmission.readerPrefix D M r.val
  have htrace := switchTrace D hL M r
  have hder : Continuous (deriv V) := ((drive_smooth D M r.val).deriv' (n := 1)).continuous
  have hnorm : IntegrableOn (fun t => ‖deriv V t‖) (Icc a b) := hder.norm.continuousOn.integrableOn_Icc
  have hpos : ContinuousOn (fun t => (deriv V t)⁺) (Icc a b) := by
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hder.continuousOn
    simp only [CFC.posPart_def]
    apply (continuousOn_cfcₙ (Op D.lab.H) (isCompact_closedBall (0 : ℝ) R)
      (fun y : ℝ => y⁺) continuous_posPart.continuousOn (by simp)).comp hder.continuousOn
    intro t ht
    have hsym : IsSelfAdjoint (deriv V t) := drive_deriv_selfAdjoint D hL M r t
    refine ⟨hsym, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le _ hy hsym).trans
      (hR t ht)
  refine ⟨htrace, fun stock => ?_, fun stock => ?_⟩
  · have hm := (restricted_read_measurable D M r stock (deriv V) hder.continuousOn).re
    apply Integrable.mono hnorm (aemeasurable_const.max hm).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_of_nonneg (norm_nonneg _)]
      exact max_le (norm_nonneg _) ((le_abs_self _).trans (prefix_read_abs_le_norm D M r.val stock t _))
  · apply Integrable.mono hnorm (restricted_read_measurable D M r stock
      (fun t => (deriv V t)⁺) hpos).re.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      exact (prefix_read_abs_le_norm D M r.val stock t _).trans (operatorPower_norm V t)

end QG.Scalar.Laboratory.NativeReaderAdmission
