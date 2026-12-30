import QG.Scalar.Scattering.Shifts.HardShiftSlabSchur

/-! A uniform chart column bound integrated over the marked annulus. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

/-- The uniform chart column bound lifts to the energy-first Schur integral
with the exact inverse-square price of the marked annulus. -/
theorem hardShift_soft_annulus (c : Constants) (v : Space3) (i : Fin 2)
    {h a b : ℝ} (_hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    {s : Set ℝ} (_hs : MeasurableSet s) {C : ℝ≥0∞}
    {F : Sample → ℝ≥0∞} (hF : Measurable F)
    (hbound : ∀ q : Space3, ‖q‖ ∈ Icc a b → ∀ t n₀,
      (∫⁻ e in s, ∫⁻ n, hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤ C) :
    (∫⁻ e in s, ∫⁻ q : Space3 in {q | ‖q‖ ∈ Icc a b},
      ENNReal.ofReal ((h / ‖q‖)^2) *
        (∫⁻ n : Angle, ∫⁻ z,
          hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo)
        ∂occupationLegMeasure) ≤
      (solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a))) *
        (C * ∫⁻ z, F z ∂sampleMeasure) := by
  let E : Set Space3 := {q | ‖q‖ ∈ Icc a b}
  have hE : MeasurableSet E := measurable_norm measurableSet_Icc
  let μ := ((volume : Measure ℝ).restrict s).prod phaseTwo
  let D := C * ∫⁻ z, F z ∂sampleMeasure
  have hcolumn (q : Space3) (hq : q ∈ E) :
      (∫⁻ e in s, ∫⁻ n : Angle, ∫⁻ z,
        hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo) ≤ D := by
    let K : Sample × Sample → ℝ≥0∞ := fun z =>
      hardShiftChartDensity c v q i z.1.1 z.1.2 z.2.1 z.2.2
    have hK : Measurable K := measurable_hardShiftChartDensity c v q i
    let G : Sample × Sample → ℝ≥0∞ := fun z => K z * F z.2
    have hG : Measurable G := hK.mul (hF.comp measurable_snd)
    calc
      _ = ∫⁻ y, ∫⁻ z, G (y,z) ∂sampleMeasure ∂μ :=
        (lintegral_prod _ hG.lintegral_prod_right'.aemeasurable).symm
      _ = ∫⁻ z, ∫⁻ y, G (y,z) ∂μ ∂sampleMeasure := lintegral_lintegral_swap hG.aemeasurable
      _ ≤ D := by
        dsimp only [D]
        rw [← lintegral_const_mul _ hF]
        refine lintegral_mono fun z => ?_
        have hz : Measurable (fun y : Sample => K (y,z)) :=
          hK.comp (measurable_id.prodMk measurable_const)
        change (∫⁻ y, K (y,z) * F z ∂μ) ≤ _
        rw [lintegral_mul_const _ hz, lintegral_prod _ hz.aemeasurable]
        exact mul_le_mul_of_nonneg_right (hbound q hq z.1 z.2) bot_le
  let w : Space3 → ℝ≥0∞ := fun q => ENNReal.ofReal ((h / ‖q‖)^2)
  have hw : Measurable w := by unfold w; fun_prop
  let K : (ℝ × Space3) × Angle × Sample → ℝ≥0∞ := fun z =>
    hardShiftChartDensity c v z.1.2 i z.1.1 z.2.1 z.2.2.1 z.2.2.2 * F z.2.2
  have hK : Measurable K := (measurable_hardShiftChartDensity_joint c v i).mul
    (hF.comp measurable_snd.snd)
  let Φ (x : ℝ × Space3) := ∫⁻ u : Angle × Sample, K (x,u) ∂phaseTwo.prod sampleMeasure
  have hΦ : Measurable Φ := hK.lintegral_prod_right'
  have hL (x : ℝ × Space3) :
      Φ x = ∫⁻ n : Angle, ∫⁻ z, K (x,n,z) ∂sampleMeasure ∂phaseTwo :=
    lintegral_prod _ (hK.comp (measurable_const.prodMk measurable_id)).aemeasurable
  change (∫⁻ e in s, ∫⁻ q in E,
    w q * (∫⁻ n : Angle, ∫⁻ z, K ((e,q),n,z) ∂sampleMeasure ∂phaseTwo) ∂occupationLegMeasure) ≤ _
  simp_rw [← hL]
  rw [lintegral_lintegral_swap (((hw.comp measurable_snd).mul hΦ).aemeasurable)]
  calc
    _ ≤ ∫⁻ q in E, w q * D ∂occupationLegMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with q hq
      have hqMeas : Measurable (fun e => Φ (e,q)) :=
        hΦ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hqMeas]
      simp_rw [hL]
      exact mul_le_mul_of_nonneg_left (hcolumn q hq) bot_le
    _ = _ := by
      rw [lintegral_mul_const _ hw]
      exact congrArg (· * D) (hardShift_leg_inverseSquare h ha hab)

end QG.Scalar.Scattering
