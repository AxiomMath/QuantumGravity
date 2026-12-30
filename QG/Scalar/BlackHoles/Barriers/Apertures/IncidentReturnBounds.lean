import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentOccupiedTransfer

/-! The installed transfer budget bounds the distance to the same
stopped output used by the return chart. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.IncidentCalibration QG.Canonical.ReleasedColumn
open scoped ENNReal

namespace QG.Scalar.Barriers

private theorem incidentGoodSet_measurable : MeasurableSet incidentGoodSet := by
  have hSelected : MeasurableSet {a : JointIndex | selected a.1.1} :=
    (measurableSet_singleton (true, true)).preimage (by fun_prop)
  have hSuccess : MeasurableSet {a : JointIndex | a.1.2.1 = true} :=
    (measurableSet_singleton true).preimage (by fun_prop)
  have hJ : Measurable (fun a : JointIndex => a.1.1.1) := by fun_prop
  have hD : Measurable (fun a : JointIndex => a.2.1) := by fun_prop
  have hEta : Measurable (fun a : JointIndex => a.2.2.1) := by fun_prop
  have hj (f : ℕ → ℝ) : Measurable (fun a : JointIndex => f a.1.1.1) :=
    (measurable_of_countable f).comp hJ
  exact hSelected.inter (hSuccess.inter
    (((measurableSet_lt (hj fun j => r j / 4) hD).inter
      (measurableSet_lt hD (hj fun j => 3 * r j))).inter
      (((measurableSet_lt (hj fun j => r j / 5) hEta).inter
        (measurableSet_lt hEta (hj fun j => 21 * r j / 10))).inter
        (measurableSet_le ((hD.sub hEta).abs) (hj fun j => (r j) ^ (-1/4 : ℝ))))))

private theorem ofReal_norm_sq_incidentLp {H : Hilbert} {α : Type} [MeasurableSpace α]
    {μ : Measure α} (v : Lp H.E 2 μ) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ a, ENNReal.ofReal (‖v a‖ ^ 2) ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The good-region comparison and both bad tails bound the full
L² distance to the stopped working output in the placement product measure. -/
theorem incidentTransfer_output_error_sq {R t : ℝ} (hR : 0 < R) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput a R t v) 2 (TerminalDecoder.sectionMeasure a R))
    (hTransfer : a.released.transfers R hR t v m) :
    let P := a.released.placement R
    let stopped := f.stopped.symm v
    let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
    let target := a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v))
    ‖out - target‖ ^ 2 ≤ 2 * (R^m)⁻¹ := by
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let p := P.output.read (P.working stopped)
  let hp := P.output.square (P.working stopped)
  let out := hp.toLp p
  let q := a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v))
  let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
  let good := incidentGoodSet
  let gErr := ∫⁻ z in good, ENNReal.ofReal (‖p z - q z‖ ^ 2) ∂μ
  let pTail := ∫⁻ z in goodᶜ, ENNReal.ofReal (‖p z‖ ^ 2) ∂μ
  let qTail := ∫⁻ z in goodᶜ, ENNReal.ofReal (‖q z‖ ^ 2) ∂μ
  let cut := ENNReal.ofReal (‖stopped - P.working stopped‖ ^ 2)
  have budget : gErr + pTail + qTail + cut ≤ ENNReal.ofReal ((R^m)⁻¹) :=
    transfer_budget_of_incidentInput R hR t v m hInput hTransfer
  have hFull : ENNReal.ofReal (‖out - q‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖p z - q z‖ ^ 2) ∂μ := by
    rw [ofReal_norm_sq_incidentLp]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub out q, hp.coeFn_toLp] with z hz hw
    rw [hz, Pi.sub_apply, hw]
  have hMeas : AEMeasurable (fun z => 2 * ENNReal.ofReal (‖p z‖ ^ 2)) (μ.restrict goodᶜ) :=
    aemeasurable_const.mul
      ((hp.restrict goodᶜ).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hTail : (∫⁻ z in goodᶜ, ENNReal.ofReal (‖p z - q z‖ ^ 2) ∂μ) ≤
      2 * pTail + 2 * qTail := calc
    _ ≤ ∫⁻ z in goodᶜ, 2 * ENNReal.ofReal (‖p z‖ ^ 2) + 2 * ENNReal.ofReal (‖q z‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro z
      have hTri := norm_sub_le (p z) (q z)
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      have h := show ‖p z - q z‖ ^ 2 ≤ 2 * ‖p z‖ ^ 2 + 2 * ‖q z‖ ^ 2 by
        nlinarith only [hSq, sq_nonneg (‖p z‖ - ‖q z‖)]
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ = _ := by
      rw [lintegral_add_left' hMeas, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]
  change ‖out - q‖ ^ 2 ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    hFull, ← lintegral_add_compl _ incidentGoodSet_measurable]
  refine (add_le_add le_rfl hTail).trans ?_
  change gErr + (2 * pTail + 2 * qTail) ≤ _
  refine (show gErr + (2 * pTail + 2 * qTail) ≤ 2 * (gErr + pTail + qTail + cut) by
    simp only [mul_add, ← add_assoc]
    have hgErr : gErr ≤ 2 * gErr := le_mul_of_one_le_left zero_le (by norm_num)
    exact (add_le_add (add_le_add hgErr le_rfl) le_rfl).trans
      (le_add_of_nonneg_right zero_le)).trans (mul_le_mul_right budget 2)

/-- Reapplication on the common return chart is bounded by its discrepancy
from the admitted release input and the actual stopped-output transfer error. -/
theorem incidentReapplicationError_le_of_transfer {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput a R t v) 2 (TerminalDecoder.sectionMeasure a R))
    (hTransfer : a.released.transfers R hR t v m) :
    incidentReapplicationError C hR v ≤
      ‖C.pre (T.decode R t v) - hInput.toLp (incidentTransferInput a R t v)‖ +
        Real.sqrt (2 * (R^m)⁻¹) := by
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let U := a.released.whole R hR t true
  let y := C.pre (T.decode R t v)
  let q := hInput.toLp (incidentTransferInput a R t v)
  have hOut : ‖U q - out‖ ≤ Real.sqrt (2 * (R^m)⁻¹) := by
    rw [norm_sub_rev]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2
      (incidentTransfer_output_error_sq hR v m hInput hTransfer)
  change ‖U y - out‖ ≤ _
  calc
    _ ≤ ‖U y - U q‖ + ‖U q - out‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖y - q‖ + ‖U q - out‖ := by rw [← map_sub, U.norm_map]
    _ ≤ _ := add_le_add le_rfl hOut

end QG.Scalar.Barriers
