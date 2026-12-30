import QG.Oscillator.Moments
import QG.Spectral.Powers

/-! Recover the energy events from the inverse of the shifted nonnegative generator. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition QG.Spectral
open private measure_eq_of_moments from QG.Oscillator.Moments

set_option autoImplicit false

variable {H : Hilbert} (C : Spectrum H) (hC : C.nonnegative)
    (T : H.E → H.E) (hT : Isometry T) (hZero : T 0 = 0)

include hT hZero

private theorem inverseEvent_norm (v : H.E) : ‖T v‖ = ‖v‖ := by
  simpa only [hZero, dist_zero_right] using hT.dist_eq v 0

private theorem inverseEvent_inner (v w : H.E) : (⟪T v, T w⟫_ℂ).re = (⟪v, w⟫_ℂ).re := by
  have h := congrArg (· ^ 2) (hT.dist_eq v w)
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    inverseEvent_norm T hT hZero v, inverseEvent_norm T hT hZero w] at h
  change ‖v‖ ^ 2 - 2 * (⟪T v, T w⟫_ℂ).re + ‖w‖ ^ 2 =
    ‖v‖ ^ 2 - 2 * (⟪v, w⟫_ℂ).re + ‖w‖ ^ 2 at h
  linarith only [h]

include hC

/-- The compactified power moments determine the scalar law of the original
nonnegative energy for an isometry fixing the origin. -/
theorem lineInverse_law (h : Function.Commute T (inversePower C 1)) (v : H.E) :
    C.law (T v) = C.law v := by
  let q (e : ℝ) := (1 + |e|)⁻¹
  let p (e : ℝ) := e⁻¹ - 1
  have hq : Measurable q := by unfold q; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hq0 (e : ℝ) : 0 ≤ q e := by unfold q; positivity
  have hq1 (e : ℝ) : q e ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  let F (n : ℕ) (e : ℝ) : ℂ := ((q e) ^ n : ℝ)
  have hF (n : ℕ) : IsBoundedBorel (F n) :=
    ⟨(hq.pow_const n).complex_ofReal, 1, fun e => by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hq0 e) n)]
      exact pow_le_one₀ (hq0 e) (hq1 e)⟩
  have hB : C.bounded (F 1) = inversePower C 1 := by
    unfold inversePower
    congr 1
    funext e
    simp [F, q, Real.rpow_neg_one]
  have hPow (n : ℕ) : C.bounded (F n) = (inversePower C 1) ^ n := by
    induction n with
    | zero =>
      have hOne : F 0 = 1 := by funext e; simp [F]
      rw [hOne, pow_zero]
      exact ContinuousLinearMap.ext (boundedOne C)
    | succ n ih =>
      rw [pow_succ, ← ih, ← hB]
      apply ContinuousLinearMap.ext
      intro w
      rw [mul_apply_eq_comp, boundedMul C (hF n) (hF 1)]
      congr 2
      funext e
      simp [F, pow_succ]
  have hComm (n : ℕ) (w : H.E) : T (((inversePower C 1) ^ n) w) =
      ((inversePower C 1) ^ n) (T w) := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih => simp only [pow_succ, mul_apply_eq_comp, ih, h w]
  have hMoment (w : H.E) (n : ℕ) :
      (∫ e, e ^ n ∂(C.law w).map q) = (⟪w, ((inversePower C 1) ^ n) w⟫_ℂ).re := by
    have hm : Measurable (fun e : ℝ => e ^ n) := by fun_prop
    rw [integral_map hq.aemeasurable hm.aestronglyMeasurable,
      ← hPow, boundedDiag C (hF n)]
    change _ = (∫ e, ((q e ^ n : ℝ) : ℂ) ∂C.law w).re
    rw [integral_complex_ofReal]
    rfl
  have hExp (w : H.E) : Integrable (fun e : ℝ => Real.exp (1 * |e|)) ((C.law w).map q) := by
    let := C.finite w
    have : IsFiniteMeasure ((C.law w).map q) := Measure.isFiniteMeasure_map _ _
    refine (integrable_const (Real.exp 1)).mono' (by fun_prop) ?_
    have hSupport : ∀ᵐ e ∂(C.law w).map q, |e| ≤ 1 :=
      (ae_map_iff hq.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
        (ae_of_all _ fun e => by simpa only [id_eq, abs_of_nonneg (hq0 e)] using hq1 e)
    filter_upwards [hSupport] with e he
    simpa only [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)] using Real.exp_le_exp.mpr he
  have hImage : (C.law (T v)).map q = (C.law v).map q := by
    apply measure_eq_of_moments (by norm_num : (0 : ℝ) < 1) (hExp (T v)) (hExp v)
    intro n
    rw [hMoment, hMoment, ← hComm, inverseEvent_inner T hT hZero]
  have hBack (w : H.E) : ((C.law w).map q).map p = C.law w := by
    rw [Measure.map_map hp hq]
    calc
      _ = (C.law w).map id := Measure.map_congr ((positiveAE hC w).mono fun e he => by
        simp [q, p, abs_of_nonneg he])
      _ = _ := Measure.map_id
  rw [← hBack (T v), ← hBack v, hImage]

/-- Commutation with the inverse shifted generator suffices for every
measurable energy event. The isometry need only fix zero. -/
theorem lineInverse_events (h : Function.Commute T (inversePower C 1))
    (U : Set ℝ) (hU : MeasurableSet U) : Function.Commute T (C.P U) := by
  intro v
  let P := C.P U
  change T (P v) = P (T v)
  have hLaw := lineInverse_law C hC T hT hZero h
  have hP : ∀ a b : H.E, ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := (C.symm U hU).isSymmetric
  have hPP : P (P v) = P v := by
    change (C.P U * C.P U) v = C.P U v
    rw [← C.inter _ _ hU hU, inter_self]
  have hFixed : P (T (P v)) = T (P v) := by
    apply projectionFixed C hU
    rw [hLaw, ae_iff]
    apply (lawZero C hU.compl (P v)).mpr
    change (C.P Uᶜ * C.P U) v = 0
    rw [← C.inter _ _ hU.compl hU, compl_inter_self]
    exact (lawZero C MeasurableSet.empty v).mp (measure_empty (μ := C.law v))
  have hCross : (⟪P (T v), T (P v)⟫_ℂ).re = ‖P v‖ ^ 2 := by
    have h := hP v (P v)
    rw [hPP] at h
    rw [hP, hFixed, inverseEvent_inner T hT hZero, ← h]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (P v)).symm
  have hSq : ‖P (T v)‖ ^ 2 = ‖P v‖ ^ 2 := by
    change ‖C.P U (T v)‖ ^ 2 = ‖C.P U v‖ ^ 2
    rw [← C.mass (T v) U hU, ← C.mass v U hU, hLaw]
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ)]
  change _ - 2 * (⟪P (T v), T (P v)⟫_ℂ).re + _ = 0
  rw [hCross, hSq, inverseEvent_norm T hT hZero]
  ring

end QG.Scalar.Integration.RegisteredClockBlocks
