import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSampling
import QG.Scalar.Scattering.Shifts.HardShiftRadiusPrice
import QG.Scalar.Scattering.Shifts.HardShiftMeasurable

/-! The column estimate integrated against a general incoming square
density. The outgoing energy slab and the marked annulus are the physical
ones used by the lower shift. -/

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

open private measurable_shiftAngular measurable_shiftNominal measurable_shiftUnit
  measurable_shiftBoost measurable_shiftRestLeg
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private theorem measurable_hardShiftTriple_energyAngle (v q : Space3) :
    Measurable (fun z : Sample => hardShiftTriple (z.1,v) q z.2) := by
  have hP : Measurable (fun z : Sample => (z.1,v)) := measurable_fst.prodMk measurable_const
  have hQ : Measurable (fun z : Sample => hardShiftComplement (z.1,v) q) := by
    unfold hardShiftComplement rest boostTo invariantMass minkowski nullVec
    fun_prop
  have hn : Measurable (fun z : Sample => z.2.val) := measurable_subtype_coe.comp measurable_snd
  have hleg (j : Fin 2) :
      Measurable (fun z : Sample =>
        (boostTo (z.1,v) (nullVec (boostedRestPair (hardShiftComplement (z.1,v) q) z.2 j))).2) := by
    have hnull : Measurable nullVec := by unfold nullVec; fun_prop
    have hL := ((measurable_shiftRestLeg j).comp (hQ.prodMk hn)).snd
    have hb := (measurable_shiftBoost.comp (hQ.prodMk (hnull.comp hL))).snd
    exact (measurable_shiftBoost.comp (hP.prodMk (hnull.comp hb))).snd
  have hf : Measurable (fun z : Sample => (fun j : Fin 2 =>
      (boostTo (z.1,v) (nullVec (boostedRestPair (hardShiftComplement (z.1,v) q) z.2 j))).2)) :=
    measurable_pi_iff.mpr hleg
  exact (measurable_shell_snoc 2).comp (hf.prodMk measurable_const)

set_option maxHeartbeats 1800000 in
theorem measurable_hardShiftChartDensity (c : Constants) (v q : Space3) (i : Fin 2) :
    Measurable (fun z : Sample × Sample =>
      hardShiftChartDensity c v q i z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hk := measurable_hardShiftTriple_energyAngle v q
  have hnom : Measurable (fun k : Shell 3 => unitDirection (nominal k i).2) :=
    measurable_shiftUnit.comp (measurable_shiftNominal i).snd
  have hmark : Measurable (fun k : Shell 3 => unitDirection (k 2)) :=
    measurable_shiftUnit.comp (measurable_pi_apply (2 : Fin 3))
  have hAngle : Measurable (fun k : Shell 3 => emissionAngle k i) :=
    measurable_const.sub (hnom.inner hmark)
  have ha := hAngle.comp hk
  let β : Sample × Sample → ℝ := fun z =>
    z.1.1 - ‖q‖ * emissionAngle (hardShiftTriple (z.1.1,v) q z.1.2) i
  let s : Sample × Sample → ℝ := fun z => ‖q‖ / (1 + |Real.log (z.1.1/c.mass)|)
  have hβ : Measurable β := measurable_fst.fst.sub (measurable_const.mul (ha.comp measurable_fst))
  have hs : Measurable s := by unfold s; fun_prop
  let mapA : Sample × Sample → ℝ × Space3 × Angle := fun z =>
    (‖q‖ / z.1.1, z.1.2.val, z.2.2)
  have hmA : Measurable mapA := by unfold mapA; fun_prop
  let mapD : Sample × Sample → ℝ × ℝ × ℝ := fun z => (β z, s z, z.2.1)
  have hmD : Measurable mapD := hβ.prodMk (hs.prodMk measurable_snd.fst)
  change Measurable (fun z : Sample × Sample =>
    hardShiftEnergyDensity (mapD z).1 (mapD z).2.1 (mapD z).2.2 *
      ENNReal.ofReal (angular (mapA z).1 (mapA z).2.1 (mapA z).2.2))
  exact (measurable_hardShiftEnergyDensity.comp hmD).mul (measurable_shiftAngular.comp hmA).ennreal_ofReal

/-- The exact Schur column estimate on the outgoing energy slab, with an
arbitrary nonnegative incoming density at a fixed spatial total. -/
theorem hardShiftChartDensity_weighted_column (c : Constants) (v q : Space3) (hq : q ≠ 0)
    (i : Fin 2) {h : ℝ} (hh : 0 < h) (hc : 2*h ≤ c.mass)
    {F : Sample → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ e in Icc h (2*h), ∫⁻ n : Angle, ∫⁻ z,
      hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo) ≤
      ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6) *
        ∫⁻ z, F z ∂sampleMeasure := by
  let μ := ((volume : Measure ℝ).restrict (Icc h (2*h))).prod phaseTwo
  let K : Sample × Sample → ℝ≥0∞ := fun z =>
    hardShiftChartDensity c v q i z.1.1 z.1.2 z.2.1 z.2.2
  have hK : Measurable K := measurable_hardShiftChartDensity c v q i
  let G : Sample × Sample → ℝ≥0∞ := fun z => K z * F z.2
  have hG : Measurable G := hK.mul (hF.comp measurable_snd)
  calc
    _ = ∫⁻ y, ∫⁻ z, G (y,z) ∂sampleMeasure ∂μ := by
      exact (lintegral_prod _ hG.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ y, G (y,z) ∂μ ∂sampleMeasure := lintegral_lintegral_swap hG.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul _ hF]
      refine lintegral_mono fun z => ?_
      have hz : Measurable (fun y : Sample => K (y,z)) :=
        hK.comp (measurable_id.prodMk measurable_const)
      change (∫⁻ y, K (y,z) * F z ∂μ) ≤ _
      rw [lintegral_mul_const _ hz, lintegral_prod _ hz.aemeasurable]
      exact mul_le_mul_of_nonneg_right (hardShiftChartDensity_column c v q hq i hh hc z.1 z.2) (show 0 ≤ F z from bot_le)

/-- Squared inverse-radius cost for any active dyad. Both angular variables
and the jitter are integrated with the prescribed physical densities. -/
theorem hardShiftChartDensity_annulus (c : Constants) (v : Space3)
    (i : Fin 2) {h a b : ℝ} (hh : 0 < h) (hc : 2*h ≤ c.mass) (ha : 0 < a) (hab : a ≤ b)
    {F : Sample → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q : Space3 in {q | ‖q‖ ∈ Icc a b},
      ENNReal.ofReal ((h / ‖q‖)^2) *
        (∫⁻ e in Icc h (2*h), ∫⁻ n : Angle, ∫⁻ z,
          hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo)
        ∂occupationLegMeasure) ≤
      (solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a))) *
        (ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6) *
          ∫⁻ z, F z ∂sampleMeasure) := by
  let E : Set Space3 := {q | ‖q‖ ∈ Icc a b}
  have hE : MeasurableSet E := measurable_norm measurableSet_Icc
  let w : Space3 → ℝ≥0∞ := fun q => ENNReal.ofReal ((h / ‖q‖)^2)
  have hw : Measurable w := by unfold w; fun_prop
  let D := ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6) *
    ∫⁻ z, F z ∂sampleMeasure
  calc
    _ ≤ ∫⁻ q in E, w q * D ∂occupationLegMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with q hq
      have hq₀ : q ≠ 0 := norm_pos_iff.mp (ha.trans_le hq.1)
      exact mul_le_mul_of_nonneg_left (hardShiftChartDensity_weighted_column c v q hq₀ i hh hc hF) bot_le
    _ = _ := by
      rw [lintegral_mul_const _ hw]
      exact congrArg (· * D) (hardShift_leg_inverseSquare h ha hab)

end QG.Scalar.Scattering
