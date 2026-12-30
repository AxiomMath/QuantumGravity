import QG.Spectral.Continuous
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The positive enlarged-interval logarithm from spectral tail leakage. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {H : Hilbert}

/-- The extended positive first spectral moment, on the given Hilbert carrier. -/
def areaEnclosurePositiveMoment (A : Spectrum H) (v : H.E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal x ∂A.law v

/-- The finite positive moment is the squared norm of the positive-part
square root, on its maximal spectral domain. -/
theorem areaEnclosurePositiveMoment_form (A : Spectrum H) (v : H.E) :
    let root := fun x : ℝ => (Real.sqrt (max 0 x) : ℂ)
    (v ∈ (A.mult root).domain ↔ areaEnclosurePositiveMoment A v < ⊤) ∧
      ∀ w, Graph (A.mult root) v w →
        areaEnclosurePositiveMoment A v = ENNReal.ofReal (‖w‖^2) := by
  intro root
  have hroot : Measurable root := by unfold root; fun_prop
  have hsq (x : ℝ) : ‖root x‖^2 = max 0 x := by
    rw [show root x = (Real.sqrt (max 0 x) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_left _ _)]
  have hnonneg : 0 ≤ᵐ[A.law v] (fun x : ℝ => max 0 x) :=
    ae_of_all _ fun _ => le_max_left _ _
  have hmoment : (∫⁻ x, ENNReal.ofReal (max 0 x) ∂A.law v) =
      areaEnclosurePositiveMoment A v := by
    simp [areaEnclosurePositiveMoment, ENNReal.ofReal_max]
  refine ⟨?_, fun w hw => ?_⟩
  · rw [A.domain _ hroot]
    simp_rw [hsq, Integrable, hasFiniteIntegral_iff_ofReal hnonneg, hmoment]
    exact and_iff_right ((measurable_const.max measurable_id).aestronglyMeasurable)
  · have hi := (A.domain _ hroot _).mp hw.choose
    simp_rw [hsq] at hi
    rw [graphNorm A hroot hw]
    simp_rw [hsq]
    rw [ofReal_integral_eq_lintegral_ofReal hi hnonneg, hmoment]

private theorem areaEnclosureLaw_event (A : Spectrum H) (v : H.E) {s : Set ℝ}
    (hs : MeasurableSet s) : A.law v s = ENNReal.ofReal (‖A.P s v‖ ^ 2) := by
  let := A.finite v
  rw [← A.mass _ _ hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem areaEnclosureProjection_contract (A : Spectrum H) (v : H.E)
    {s : Set ℝ} (hs : MeasurableSet s) : ‖A.P s v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  have h := areaEnclosureLaw_event A v MeasurableSet.univ
  rw [A.unit, one_apply_eq_self] at h
  rw [← areaEnclosureLaw_event A v hs, ← h]
  exact measure_mono (subset_univ _)

private theorem areaEnclosure_tailIntegral_scaled (A : Spectrum H) (v : H.E)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi (0 : ℝ), A.law v (Ioi (a * t))) =
      ENNReal.ofReal (a⁻¹) * areaEnclosurePositiveMoment A v := by
  let F (x : ℝ) := max 0 x / a
  have hF : Measurable F := by unfold F; fun_prop
  have hF₀ : ∀ᵐ x ∂A.law v, 0 ≤ F x :=
    Filter.Eventually.of_forall fun x => div_nonneg (le_max_left _ _) ha.le
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), A.law v {x | t < F x} := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      congr 1
      ext x
      change a * t < x ↔ t < max 0 x / a
      rw [lt_div_iff₀ ha, mul_comm t a, lt_max_iff]
      simp [(mul_pos ha ht').not_gt]
    _ = ∫⁻ x, ENNReal.ofReal (F x) ∂A.law v :=
      (lintegral_eq_lintegral_meas_lt (A.law v) hF₀ hF.aemeasurable).symm
    _ = _ := by
      unfold F areaEnclosurePositiveMoment
      simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ENNReal.ofReal_max,
        ENNReal.ofReal_zero, zero_max]
      exact lintegral_const_mul _ ENNReal.measurable_ofReal

private theorem areaEnclosure_integral_shiftedExp {u r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi u, ENNReal.ofReal (Real.exp (-r * (t - u)))) =
      ENNReal.ofReal r⁻¹ := by
  have hPoint (t : ℝ) : Real.exp (-r * (t - u)) = Real.exp (r*u) * Real.exp (-r*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hPoint, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) u)
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _), integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [neg_div_neg_eq, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
  simp

/-- Integrate a norm comparison of the original spectral tails. The part
below `U` uses only the projection contraction. Above `U` the
exponential margin costs `2 D² / r`. -/
theorem areaEnclosure_positiveMoment_of_tail (A B : Spectrum H)
    {U a D r : ℝ} (hU : 0 ≤ U) (ha : 0 < a) (hr : 0 < r)
    (v : H.E)
    (hTail : ∀ t > U, ‖A.P (Ioi t) v‖ ≤
      ‖B.P (Ioi (a*t)) v‖ + D * Real.exp (-r * (t-U) / 2) * ‖v‖) :
    areaEnclosurePositiveMoment A v ≤
      ENNReal.ofReal (U + 2 * D^2 / r) * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal (2 / a) * areaEnclosurePositiveMoment B v := by
  let μ := A.law v
  let ν := B.law v
  let N : ℝ≥0∞ := ENNReal.ofReal (‖v‖^2)
  let E (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * D^2) * N *
    ENNReal.ofReal (Real.exp (-r * (t-U)))
  have hE : Measurable E := by unfold E; fun_prop
  have hLaw : areaEnclosurePositiveMoment A v = ∫⁻ t in Ioi (0 : ℝ), μ (Ioi t) := by
    simpa only [one_mul, inv_one, ENNReal.ofReal_one] using
      (areaEnclosure_tailIntegral_scaled A v (a := 1) zero_lt_one).symm
  have hUnion : Ioc (0 : ℝ) U ∪ Ioi U = Ioi 0 := Ioc_union_Ioi_eq_Ioi hU
  have hDisjoint : Disjoint (Ioc (0 : ℝ) U) (Ioi U) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [hLaw, ← hUnion, lintegral_union measurableSet_Ioi hDisjoint]
  have hSmall : (∫⁻ t in Ioc (0 : ℝ) U, μ (Ioi t)) ≤ ENNReal.ofReal U * N := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) U, N := lintegral_mono fun t => by
        dsimp only [μ, N]
        have h := areaEnclosureLaw_event A v MeasurableSet.univ
        rw [A.unit, one_apply_eq_self] at h
        rw [← h]
        exact measure_mono (subset_univ _)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hLarge : (∫⁻ t in Ioi U, μ (Ioi t)) ≤
      (∫⁻ t in Ioi U, E t + 2 * ν (Ioi (a*t))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : Real.exp (-r * (t-U) / 2) ^ 2 = Real.exp (-r * (t-U)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hSq : ‖A.P (Ioi t) v‖ ^ 2 ≤
        2 * ‖B.P (Ioi (a*t)) v‖^2 + (2 * D^2) * ‖v‖^2 * Real.exp (-r * (t-U)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hTail t ht) 2).trans ?_
      calc
        _ ≤ 2 * ‖B.P (Ioi (a*t)) v‖^2 +
            2 * (D * Real.exp (-r * (t-U) / 2) * ‖v‖)^2 := by
          nlinarith only [sq_nonneg (‖B.P (Ioi (a*t)) v‖ - (D * Real.exp (-r * (t-U) / 2) * ‖v‖))]
        _ = _ := by rw [mul_pow, mul_pow, he]; ring
    have hE₁ : 0 ≤ (2 * D^2) * ‖v‖^2 := by positivity
    dsimp only [μ, ν, E, N]
    rw [areaEnclosureLaw_event A v measurableSet_Ioi, areaEnclosureLaw_event B v measurableSet_Ioi,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D^2), ← ENNReal.ofReal_mul hE₁,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
    exact ENNReal.ofReal_le_ofReal hSq
  have hB : Measurable fun t : ℝ => ν (Ioi (a*t)) := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (Ioi_subset_Ioi (mul_le_mul_of_nonneg_left hst ha.le))
  have hEeq : (∫⁻ t in Ioi U, E t) =
      ENNReal.ofReal (2 * D^2 / r) * N := by
    unfold E
    rw [lintegral_const_mul _ (by fun_prop), areaEnclosure_integral_shiftedExp hr,
      mul_right_comm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D^2), ← div_eq_mul_inv]
  have hLeB : (∫⁻ t in Ioi U, 2 * ν (Ioi (a*t))) ≤
      ENNReal.ofReal (2 / a) * areaEnclosurePositiveMoment B v := by
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), 2 * ν (Ioi (a*t)) :=
        lintegral_mono_set (Ioi_subset_Ioi hU)
      _ = _ := by
        rw [lintegral_const_mul _ hB, areaEnclosure_tailIntegral_scaled B v ha,
          ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← div_eq_mul_inv]
  rw [lintegral_add_left hE, hEeq] at hLarge
  refine (add_le_add hSmall (hLarge.trans (add_le_add_right hLeB _))).trans_eq ?_
  rw [← add_assoc, ← add_mul, ← ENNReal.ofReal_add hU (by positivity)]

end QG.Scalar.Laboratory
