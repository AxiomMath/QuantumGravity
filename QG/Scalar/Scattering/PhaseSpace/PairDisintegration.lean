import QG.Scalar.Scattering.PhaseSpace.PairPhaseSpace
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-! Disintegration of the massless two-body spectral measure on the future
timelike cone, including its normalization in the rest frame. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

def pairTimelike : Set (Shell 2) := {p | ‖(total p).2‖ < (total p).1}

def pairAngularDensity (P : Four) (n : Angle) : ℝ :=
  (P.1 ^ 2 - ‖P.2‖ ^ 2) / (P.1 - ⟪P.2, n.val⟫_ℝ)^2

private theorem continuous_pairTotal : Continuous (total (n := 2)) := by
  unfold total nullVec
  fun_prop

theorem measurableSet_pairTimelike : MeasurableSet pairTimelike :=
  (isOpen_lt continuous_pairTotal.snd.norm continuous_pairTotal.fst).measurableSet

theorem measurable_pairRadius : Measurable (fun z : Four × Angle => pairRadius z.1 z.2) := by
  unfold pairRadius
  fun_prop

theorem measurable_pairAtTotal : Measurable (fun z : Four × Angle => pairAtTotal z.1 z.2) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · exact measurable_pairRadius.smul (measurable_snd.subtype_val)
  · exact measurable_fst.snd.sub (measurable_pairRadius.smul (measurable_snd.subtype_val))

theorem measurable_pairAngularDensity :
    Measurable (fun z : Four × Angle => pairAngularDensity z.1 z.2) := by
  unfold pairAngularDensity
  fun_prop

private theorem pairPolar_total (v : Space3) (n : Angle) (r : ℝ) (hr : 0 < r) :
    total (![r • n.val, v - r • n.val] : Shell 2) =
      (r + ‖v - r • n.val‖, v) := by
  have hn : ‖n.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  apply Prod.ext
  · simp [total, nullVec, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg hr.le, hn]
  · simp [total, nullVec, Fin.sum_univ_two]

private theorem measurable_onShell_pair : Measurable (onShell (n := 2)) := by
  unfold onShell legMeasure
  fun_prop

private theorem lintegral_pairPolar_cut (F : Shell 2 → ℝ≥0∞) (v : Space3) (n : Angle) :
    let G := fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
        pairTimelike.indicator G (![r • n.val, v - r • n.val] : Shell 2)) =
      ∫⁻ r in {r : ℝ | 0 < r ∧ ‖v‖ < r + ‖v - r • n.val‖},
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell (![r • n.val, v - r • n.val] : Shell 2) * r^2) *
          F (![r • n.val, v - r • n.val] : Shell 2) := by
  intro G
  let p := fun r : ℝ => (![r • n.val, v - r • n.val] : Shell 2)
  let S := {r : ℝ | 0 < r ∧ ‖v‖ < r + ‖v - r • n.val‖}
  let J (r : ℝ) := ENNReal.ofReal ((2 * Real.pi)^4 * onShell (p r) * r^2) * F (p r)
  have hmeas : MeasurableSet S := by
    change MeasurableSet (Ioi 0 ∩ (fun r : ℝ => r + ‖v - r • n.val‖) ⁻¹' Ioi ‖v‖)
    refine measurableSet_Ioi.inter (measurableSet_Ioi.preimage ?_)
    fun_prop
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), S.indicator J r := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      have hr' : 0 < r := hr
      have hiff : p r ∈ pairTimelike ↔ r ∈ S := by
        change (‖(total (p r)).2‖ < (total (p r)).1) ↔ _
        rw [pairPolar_total v n r hr']
        exact ⟨fun h => ⟨hr', h⟩, And.right⟩
      change ENNReal.ofReal (r^2) * pairTimelike.indicator G (p r) = S.indicator J r
      by_cases h : r ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
        dsimp only [G, J]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm (r^2)]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun hp => h (hiff.mp hp)), mul_zero]
    _ = ∫⁻ r in S, J r := by
      rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas,
        inter_eq_left.mpr (fun r hr => hr.1)]

set_option maxHeartbeats 800000 in
/-- The canonical pair spectral measure on the timelike cone disintegrates
over spatial total and total energy. The fibre uses the lab direction and the
canonical rest-sphere normalization. -/
theorem lintegral_pair_timelike {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in pairTimelike, ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p) =
      ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, ∫⁻ n : Angle,
        ENNReal.ofReal (pairAngularDensity (E, v) n) * F (pairAtTotal (E, v) n)
          ∂phaseTwo ∂volume ∂volume := by
  let G (p : Shell 2) := ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p
  have hG : Measurable G :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_onShell_pair)).mul hF
  change (∫⁻ p in pairTimelike, G p) = _
  rw [← lintegral_indicator measurableSet_pairTimelike,
    lintegral_pair_polar (hG.indicator measurableSet_pairTimelike)]
  refine lintegral_congr (μ := (volume : Measure Space3)) fun v => ?_
  let k (n : Angle) (E : ℝ) :=
    ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ * pairAngularDensity (E, v) n) *
      F (pairAtTotal (E, v) n)
  have hk : Measurable (Function.uncurry k) := by
    have hargs : Measurable (fun z : Angle × ℝ => ((z.2, v), z.1)) :=
      (measurable_snd.prodMk measurable_const).prodMk measurable_fst
    have hD : Measurable (fun z : Angle × ℝ => pairAngularDensity (z.2, v) z.1) :=
      measurable_pairAngularDensity.comp hargs
    have hP : Measurable (fun z : Angle × ℝ => pairAtTotal (z.2, v) z.1) :=
      @Measurable.comp (Angle × ℝ) (Four × Angle) (Shell 2) _ _ _
        (fun z : Four × Angle => pairAtTotal z.1 z.2) (fun z : Angle × ℝ => ((z.2, v), z.1))
        measurable_pairAtTotal hargs
    have hW : Measurable (fun z : Angle × ℝ =>
        ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ * pairAngularDensity (z.2, v) z.1)) :=
      ENNReal.measurable_ofReal.comp (hD.const_mul (32 * Real.pi ^ 2)⁻¹)
    exact hW.mul (hF.comp hP)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  calc
    _ = ∫⁻ n : Angle, ∫⁻ E in Ioi ‖v‖, k n E ∂volume ∂solid :=
      lintegral_congr (μ := solid) fun (n : Angle) => by
        exact (lintegral_pairPolar_cut F v n).trans (lintegral_pair_radial v n F)
    _ = ∫⁻ E in Ioi ‖v‖, ∫⁻ n : Angle, k n E ∂solid := by
      exact lintegral_lintegral_swap (μ := solid) (ν := volume.restrict (Ioi ‖v‖))
        hk.aemeasurable
    _ = _ := by
      refine lintegral_congr (μ := volume.restrict (Ioi ‖v‖)) fun (E : ℝ) => ?_
      rw [phaseTwo, lintegral_smul_measure]
      change _ = ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ * _
      rw [← lintegral_const_mul']
      · refine lintegral_congr fun n => ?_
        unfold k
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), mul_assoc]
      · exact ENNReal.ofReal_ne_top

theorem pairAngularDensity_at_rest (m : ℝ) (hm : 0 < m) (n : Angle) :
    pairAngularDensity (m, 0) n = 1 := by
  simp only [pairAngularDensity, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, inner_zero_left]
  exact div_self (pow_ne_zero _ hm.ne')

end QG.Scalar.Scattering
