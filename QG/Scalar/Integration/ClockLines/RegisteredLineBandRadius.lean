import QG.Scalar.Integration.ClockLines.RegisteredLineGuardRadius
import QG.Scalar.Integration.ClockLines.RegisteredLineBand
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSelectorRadius
import QG.Scalar.Integration.ClockLines.RegisteredLinePriceEvent

/-! At late bands the rounded guard price rules out the high-momentum part
of the original compression. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.BH (bandProject)
open Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

private theorem lineBand_bounds (d : Canonical.BH.Compression x J s) (j : ℕ)
    {v : x.H.E} (hv : bandProject d j v = v) :
    v ∈ d.C.root.domain ∧ rawMean d.C v ≤ (2 * r j) * ‖v‖ ^ 2 := by
  let E := Icc (r j / 2) (2 * r j)
  have hE : MeasurableSet E := measurableSet_Icc
  have hFix : d.C.P E v = v := by
    have h := DFunLike.congr_fun (lineBand_supported d j) v
    change d.C.P E (bandProject d j v) = bandProject d j v at h
    simpa only [hv] using h
  have hLaw : ∀ᵐ a ∂d.C.law v, a ∈ E := by
    rw [← hFix, projLaw d.C hE]
    exact ae_restrict_mem hE
  let : IsFiniteMeasure (d.C.law v) := d.C.finite v
  have hr : 0 < r j := by unfold r; positivity
  have hInt : Integrable (fun a : ℝ => a) (d.C.law v) := by
    apply (integrable_const (2 * r j)).mono' continuous_id.aestronglyMeasurable
    filter_upwards [hLaw] with a ha
    exact (Real.norm_of_nonneg ((div_nonneg hr.le (by norm_num)).trans ha.1)).trans_le ha.2
  refine ⟨(rootDom d.form.1 v).mpr hInt, ?_⟩
  unfold rawMean firstMoment
  change (∫ a : ℝ, a ∂d.C.law v) ≤ _
  have h := integral_mono_ae hInt (integrable_const (2 * r j)) (hLaw.mono fun _ ha => ha.2)
  simpa only [integral_const, lawMass, smul_eq_mul, mul_comm (‖v‖ ^ 2)] using h

private theorem lineBand_first (d : Canonical.BH.Compression x J s) (j : ℕ) :
    d.P * bandProject d j = bandProject d j := by
  let E := Icc (r j / 2) (2 * r j)
  change d.P * (d.C.P E * d.P) = d.C.P E * d.P
  rw [← mul_assoc, (d.form.2.2.1 E measurableSet_Icc).eq, mul_assoc, d.projected.2.1]

/-- One floor suffices for all compressions with a common price
constant on their respective free cores. The momentum cut needs
only to reduce the corresponding energy band. -/
theorem eventually_bandProject_cut_fixed {K : ℝ} (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (d : Canonical.BH.Compression x J s), d.guard.w = selectorWeight →
      (∀ v, core x v →
        roundedPriceMoment d.guard.a (d.P v) ≤ ENNReal.ofReal (K * rawMean d.C v)) →
      let P := bandProject d j
      let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))
      Commute Q P → ∀ u, Q (P u) = P u := by
  filter_upwards [eventually_guardRoundedLaw_lower (inv_pos.mpr hK) selectorWeight_isLittleO_log]
    with j hGuard c x J s d hw bound
  let P := bandProject d j
  let Q := QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100))
  change Commute Q P → ∀ u, Q (P u) = P u
  intro hComm u
  let v := P u - Q (P u)
  have hP : IsStarProjection P := lineBand_project d j
  have hQ : IsStarProjection Q := QG.Scalar.Binding.RowMomentum.cut_projection x measurableSet_closedBall
  have hPu : P (P u) = P u := DFunLike.congr_fun hP.isIdempotentElem.eq u
  have hReduce : P (Q (P u)) = Q (P u) := by
    have h := DFunLike.congr_fun hComm.symm.eq (P u)
    change P (Q (P u)) = Q (P (P u)) at h
    rwa [hPu] at h
  have hvP : P v = v := by
    change P (P u - Q (P u)) = v
    rw [map_sub, hPu, hReduce]
  have hvQ : Q v = 0 := by
    change Q (P u - Q (P u)) = 0
    rw [map_sub, show Q (Q (P u)) = Q (P u) from
      DFunLike.congr_fun hQ.isIdempotentElem.eq (P u), sub_self]
  have hvFirst : d.P v = v := by
    calc
      _ = d.P (P v) := congrArg d.P hvP.symm
      _ = P v := DFunLike.congr_fun (lineBand_first d j) v
      _ = _ := hvP
  have hr : 0 < r j := by unfold r; positivity
  have high : ∀ᵐ a ∂d.guard.a.law (d.P v), K * (3 * r j) ≤ a / selectorWeight a := by
    rw [hvFirst]
    have h := hGuard d hw v hvFirst hvQ
    rw [hw] at h
    exact h.mono fun _ ha => (le_inv_mul_iff₀ hK).mp ha
  obtain ⟨hv, upper⟩ := lineBand_bounds d j hvP
  have hPrice := linePriceEvent d hK bound (K * (3 * r j)) (by positivity) v hv high
  rw [hvFirst, mul_assoc] at hPrice
  have hCompare : (3 * r j) * ‖v‖ ^ 2 ≤ (2 * r j) * ‖v‖ ^ 2 :=
    (le_of_mul_le_mul_left hPrice hK).trans upper
  have hz : v = 0 := by
    by_contra hn
    have hPos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
    have hStrict := mul_lt_mul_of_pos_right (show 2 * r j < 3 * r j by linarith) hPos
    exact (not_lt_of_ge hCompare) hStrict
  exact (sub_eq_zero.mp hz).symm

end QG.Scalar.Integration.RegisteredClockBlocks
