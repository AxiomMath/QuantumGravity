import QG.Scalar.Scattering.Shifts.HardShiftIncomingRow
import QG.Scalar.Scattering.Shifts.HardShiftSlabSchur
import QG.Scalar.Scattering.Shifts.HardShiftRadiusPrice
import QG.Scalar.Scattering.Shifts.HardShiftMeasurable

/-! The lab-energy dyadic square estimate on the exact three-body measure,
with the incoming test on the exact two-body measure. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftPhysicalSchurInstance1 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance hardShiftPhysicalSchurInstance2 : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

open private measurable_shiftDirection measurable_shiftRatio measurable_shiftAngular
  measurable_shiftIncoming measurable_shiftTotal measurable_shiftMass measurable_shiftRadius
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

theorem measurableSet_hardShiftActive (c : Constants) (B : ℝ) :
    MeasurableSet {k : Shell 3 | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0} := by
  have hnon : MeasurableSet {k : Shell 3 | ∀ j, k j ≠ 0} := by
    rw [show {k : Shell 3 | ∀ j, k j ≠ 0} = ⋂ j : Fin 3, {k : Shell 3 | k j ≠ 0} by
      ext k
      simp]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hM : Measurable Canonical.HardShift.mass := measurable_shiftMass.comp hT
  have hE : Measurable energy := hT.fst
  have harg : Measurable arguments := hE.prodMk (hM.prodMk measurable_shiftRadius)
  have hs := (Real.smoothTransition.contDiff (n := 0)).continuous.measurable
  have hm : Measurable (hardShiftMask c B) := by
    unfold hardShiftMask boostPrice radiusLowerPrice radiusUpperPrice
    exact (((hs.comp (by fun_prop : Measurable (fun v : Window => 3 - 8*v.1/B))).mul
      (hs.comp (by fun_prop))).mul (hs.comp (by fun_prop))).mul (hs.comp (by fun_prop))
  exact (hnon.inter (measurableSet_lt measurable_const hM)).inter
    (measurableSet_eq_fun (hm.comp harg) measurable_const).compl

private theorem measurableSet_hardShiftSlab (c : Constants) (B h : ℝ) :
    MeasurableSet {k : Shell 3 | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧
      energy k ∈ Icc h (2*h)} := by
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hE : Measurable energy := hT.fst
  have heq : {k : Shell 3 | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧
      energy k ∈ Icc h (2*h)} =
      {k | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0} ∩ energy ⁻¹' Icc h (2*h) := by
    ext k
    exact and_assoc.symm
  rw [heq]
  exact (measurableSet_hardShiftActive c B).inter (hE measurableSet_Icc)

private theorem measurable_hardShiftRowWeight_joint :
    Measurable (fun z : Shell 3 × Sample => hardShiftRowWeight z.1 z.2) := by
  let m : Shell 3 × Sample → ℝ × Space3 × Angle :=
    fun z => (ratio z.1,direction z.1,z.2.2)
  have hm : Measurable m := (measurable_shiftRatio.comp measurable_fst).prodMk
    ((measurable_shiftDirection.comp measurable_fst).prodMk measurable_snd.snd)
  have hA := measurable_shiftAngular.comp hm
  have hJ : Measurable (fun z : Shell 3 × Sample => jitter z.2.1) :=
    measurable_hardShiftJitter.comp measurable_snd.fst
  change Measurable ((fun z : Shell 3 × Sample => jitter z.2.1) *
    (fun z : Shell 3 × Sample => angular (ratio z.1) (direction z.1) z.2.2))
  exact hJ.mul hA

set_option maxHeartbeats 1000000 in
theorem measurable_hardShiftRowTest (c : Constants) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun k : Shell 3 =>
      ∫⁻ z, F (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k) := by
  let G : Shell 3 × Sample → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (hardShiftRowWeight z.1 z.2) * F (incoming c z.1 i z.2.1 z.2.2)
  have hg : Measurable G := measurable_hardShiftRowWeight_joint.ennreal_ofReal.mul
    (hF.comp (measurable_shiftIncoming c i))
  have hrow (k : Shell 3) : (∫⁻ z, F (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k) =
      ∫⁻ z, G (k,z) ∂sampleMeasure := by
    have hk : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
    have hFk₀ := (measurable_shiftIncoming c i).comp hk
    have hFk : Measurable (fun z : Sample => F (incoming c k i z.1 z.2)) := hF.comp hFk₀
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_hardShiftRowWeight k).ennreal_ofReal hFk
  simp_rw [hrow]
  exact hg.lintegral_prod_right'

/-- The nonnegative outgoing square majorant on one dyadic slab. -/
def hardShiftSlabSquare (c : Constants) (B h : ℝ) (i : Fin 2)
    (F : Shell 2 → ℝ≥0∞) (k : Shell 3) : ℝ≥0∞ :=
  if massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ∈ Icc h (2*h) then
    ENNReal.ofReal ((h / radius k)^2) *
      ∫⁻ z, F (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k
  else 0

theorem measurable_hardShiftSlabSquare (c : Constants) (B h : ℝ) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) : Measurable (hardShiftSlabSquare c B h i F) := by
  have hw : Measurable (fun k : Shell 3 => ENNReal.ofReal ((h / radius k)^2)) :=
    ((measurable_const.div measurable_shiftRadius).pow_const 2).ennreal_ofReal
  exact (hw.mul (measurable_hardShiftRowTest c i hF)).piecewise (measurableSet_hardShiftSlab c B h) measurable_const

def hardShiftSlabPrice (c : Constants) (h : ℝ) : ℝ≥0∞ :=
  (solid univ * ENNReal.ofReal
    (h^2 / ((2*Real.pi)^3 * 2) * (Real.log 32 - 2 * Real.log (h/c.mass)))) *
      ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6)

set_option maxHeartbeats 2200000 in
theorem hardShiftSlabSquare_bound (c : Constants) {B h : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hh : 0 < h) (hc : 2*h ≤ c.mass) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, hardShiftSlabSquare c B h i F k ∂occupationSpectralMeasure 1) ≤
      hardShiftSlabPrice c h * ∫⁻ p, F p ∂occupationSpectralMeasure 0 := by
  let a := h * (h/c.mass)^6
  let b := 2*h * (2*h/c.mass)^4
  have hm : 0 < c.mass := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by
    have h₁ : h/c.mass ≤ 1 := (div_le_one hm).mpr (by linarith)
    have h₀ : 0 ≤ h/c.mass := div_nonneg hh.le hm.le
    have hpow : (h/c.mass)^6 ≤ (h/c.mass)^4 := pow_le_pow_of_le_one h₀ h₁ (by decide)
    calc
      _ ≤ h * (h/c.mass)^4 := mul_le_mul_of_nonneg_left hpow hh.le
      _ ≤ b := by unfold b; gcongr <;> linarith
  let M := hardShiftSlabSquare c B h i F
  have hM : Measurable M := measurable_hardShiftSlabSquare c B h i hF
  let E : Set Space3 := {q | ‖q‖ ∈ Icc a b}
  have hE : MeasurableSet E := measurable_norm measurableSet_Icc
  rw [lintegral_occupationSpectralMeasure 1 hM, ← hardShiftIncomingChartTest_coarea hF]
  rw [show (volume : Measure Four) = (volume : Measure ℝ).prod (volume : Measure Space3) from rfl,
    lintegral_prod_symm' _ (measurable_occupationFibreIntegral 1 hM), ← lintegral_const_mul _]
  · apply lintegral_mono
    intro v
    let G := hardShiftIncomingChartTest v F
    have hG : Measurable G := measurable_hardShiftIncomingChartTest v hF
    have hzero (e : ℝ) (he : e ∉ Icc h (2*h)) : occupationFibreIntegral 1 (e,v) M = 0 := by
      apply occupationFibreIntegral_eq_zero_of_eq_zero_on_total
      intro p hp
      have hpe : energy p = e := congrArg Prod.fst hp
      simp [M, hardShiftSlabSquare, hpe, he]
    have heq : (fun e : ℝ => occupationFibreIntegral 1 (e,v) M) =
        (Icc h (2*h)).indicator (fun e => occupationFibreIntegral 1 (e,v) M) := by
      funext e
      by_cases he : e ∈ Icc h (2*h)
      · rw [indicator_of_mem he]
      · rw [indicator_of_notMem he, hzero e he]
    change (∫⁻ e : ℝ, occupationFibreIntegral 1 (e,v) M) ≤
      hardShiftSlabPrice c h * ∫⁻ z, G z ∂sampleMeasure
    rw [heq, lintegral_indicator measurableSet_Icc]
    let H : ℝ → Space3 → ℝ≥0∞ := fun e q => ENNReal.ofReal ((h / ‖q‖)^2) *
      ∫⁻ n : Angle, ∫⁻ z,
        hardShiftChartDensity c v q i e n z.1 z.2 * G z ∂sampleMeasure ∂phaseTwo
    calc
      _ ≤ ∫⁻ e in Icc h (2*h), ∫⁻ q in E, H e q ∂occupationLegMeasure := by
        apply lintegral_mono
        intro e
        change occupationFibreIntegral 1 (e,v) M ≤ ∫⁻ q in E, H e q ∂occupationLegMeasure
        by_cases hP : (e,v) ∈ futureCone
        · rw [hardShiftTriple_fibre _ hP hM, ← lintegral_indicator hE]
          change (∫⁻ q in threeBodySoftDomain (e,v), ∫⁻ n : Angle,
            M (hardShiftTriple (e,v) q n) ∂phaseTwo ∂occupationLegMeasure) ≤ _
          rw [← lintegral_indicator (measurableSet_threeBodySoftDomain (e,v))]
          apply lintegral_mono
          intro q
          dsimp only
          by_cases hq : q ∈ threeBodySoftDomain (e,v)
          · rw [indicator_of_mem hq]
            suffices hbound :
                (∫⁻ n : Angle, M (hardShiftTriple (e,v) q n) ∂phaseTwo) ≤ E.indicator (H e) q from hbound
            by_cases hqE : q ∈ E
            · rw [indicator_of_mem hqE]
              have hv (n : Angle) : radius (hardShiftTriple (e,v) q n) = ‖q‖ :=
                congrArg Norm.norm (Fin.snoc_last _ _)
              unfold H
              have hKm : Measurable (fun n : Angle => ∫⁻ z,
                  hardShiftChartDensity c v q i e n z.1 z.2 * G z ∂sampleMeasure) := by
                have hmap : Measurable (fun z : Angle × Sample => ((e,z.1),z.2)) :=
                  (measurable_const.prodMk measurable_fst).prodMk measurable_snd
                have hcurve := (measurable_hardShiftChartDensity c v q i).comp hmap
                let K : Angle × Sample → ℝ≥0∞ := fun z =>
                  hardShiftChartDensity c v q i e z.1 z.2.1 z.2.2 * G z.2
                have hK : Measurable K := hcurve.mul (hG.comp measurable_snd)
                exact hK.lintegral_prod_right'
              rw [← lintegral_const_mul _ hKm]
              apply lintegral_mono
              intro n
              change hardShiftSlabSquare c B h i F (hardShiftTriple (e,v) q n) ≤ _
              unfold hardShiftSlabSquare
              split_ifs with good
              · rw [hv n, hardShiftTriple_incomingRow c hB hsmall hP hq n i good.1 good.2.1 hF]
              · exact bot_le
            · rw [indicator_of_notMem hqE]
              apply le_of_eq
              rw [← lintegral_zero]
              apply lintegral_congr
              intro n
              unfold M hardShiftSlabSquare
              split_ifs with good
              · have hr := hardShiftMask_dyadic_radius c hB hh good.1 good.2.1 good.2.2
                rw [show radius (hardShiftTriple (e,v) q n) = ‖q‖ from
                  congrArg Norm.norm (Fin.snoc_last _ _)] at hr
                exact (hqE (show ‖q‖ ∈ Icc a b from hr)).elim
              · rfl
          · rw [indicator_of_notMem hq]
            exact bot_le
        · rw [occupationFibreIntegral_eq_zero_outside 1 hP]
          exact bot_le
      _ ≤ _ := by
        have hlog : Real.log (b/a) = Real.log 32 - 2 * Real.log (h/c.mass) :=
          hardShift_dyadic_radius_log c hh
        unfold hardShiftSlabPrice
        rw [← hlog, mul_assoc]
        exact hardShiftChartDensity_annulus_energyFirst c v i hh hc ha hab hG
  · let G : Space3 × Sample → ℝ≥0∞ := fun z => hardShiftIncomingChartTest z.1 F z.2
    have hG : Measurable G := by
      have hmap : Measurable (fun z : Space3 × Sample => ((z.2.1,z.1),z.2.2) : _ → Four × Angle) := by
        fun_prop
      exact (hF.comp (measurable_boostedRestPair.comp hmap)).piecewise
        (isOpen_futureCone.measurableSet.preimage hmap.fst) measurable_const
    exact hG.lintegral_prod_right'

end QG.Scalar.Scattering
