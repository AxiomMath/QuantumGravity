import QG.Scalar.Scattering.Shifts.HardShiftDyadicSchur
import QG.Scalar.Scattering.Shifts.HardShiftRowMeasure
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration

/-! Exact action of the sampling measure on a nonnegative incoming test.
The timelike indicator in the input chart implements the same coarea as
the physical two-particle measure. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftIncomingRowInstance1 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private measurable_shiftIncoming from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

def hardShiftIncomingChartTest (v : Space3) (F : Shell 2 → ℝ≥0∞) (z : Sample) : ℝ≥0∞ :=
  if (z.1,v) ∈ futureCone then F (boostedRestPair (z.1,v) z.2) else 0

theorem measurable_hardShiftIncomingChartTest (v : Space3) {F : Shell 2 → ℝ≥0∞}
    (hF : Measurable F) : Measurable (hardShiftIncomingChartTest v F) := by
  let j : Sample → Four × Angle := fun z => ((z.1,v),z.2)
  have hj : Measurable j := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact (hF.comp (measurable_boostedRestPair.comp hj)).piecewise
    (isOpen_futureCone.measurableSet.preimage hj.fst) measurable_const

theorem hardShiftIncomingChartTest_coarea {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Space3, ∫⁻ z, hardShiftIncomingChartTest v F z ∂sampleMeasure) =
      ∫⁻ p : Shell 2, F p ∂occupationSpectralMeasure 0 := by
  rw [lintegral_occupationSpectralMeasure 0 hF]
  rw [show (volume : Measure Four) = (volume : Measure ℝ).prod (volume : Measure Space3) from rfl,
    lintegral_prod_symm' _ (measurable_occupationFibreIntegral 0 hF)]
  apply lintegral_congr
  intro v
  unfold sampleMeasure
  rw [lintegral_prod _ (measurable_hardShiftIncomingChartTest v hF).aemeasurable]
  apply lintegral_congr
  intro t
  by_cases ht : (t,v) ∈ futureCone
  · simp only [hardShiftIncomingChartTest, ht, ite_true, occupationFibreIntegral]
  · rw [occupationFibreIntegral_eq_zero_outside 0 ht]
    simp [hardShiftIncomingChartTest, ht]

set_option maxHeartbeats 1500000 in
theorem hardShiftTriple_incomingRow (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (n : Angle) (i : Fin 2)
    (hk : massShell (hardShiftTriple P q n))
    (hm : hardShiftMask c B (arguments (hardShiftTriple P q n)) ≠ 0)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    let k := hardShiftTriple P q n
    (∫⁻ z, F (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k) =
      ∫⁻ z, hardShiftChartDensity c P.2 q i P.1 n z.1 z.2 *
        hardShiftIncomingChartTest P.2 F z ∂sampleMeasure := by
  dsimp only
  let k := hardShiftTriple P q n
  let G := hardShiftIncomingChartTest P.2 F
  have hG : Measurable G := measurable_hardShiftIncomingChartTest P.2 hF
  have hGeom := hardShiftMask_geometry c hB hsmall k hk hm
  have hinc : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
  have hin₀ := (measurable_shiftIncoming c i).comp hinc
  have hin : Measurable (fun z : Sample => incoming c k i z.1 z.2) := by
    simpa only [Function.comp_def] using hin₀
  have hΦ : Measurable (fun z : Sample => ((shifted c k i z.1).1,z.2)) := by
    simp_rw [hardShift_shiftedEnergy_affine]
    fun_prop
  calc
    _ = ∫⁻ z, G ((shifted c k i z.1).1,z.2) ∂hardShiftRowMeasure k := by
      unfold hardShiftRowMeasure
      have hw := (measurable_hardShiftRowWeight k).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun z => F (incoming c k i z.1 z.2)) from hF.comp hin),
        lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun z => G ((shifted c k i z.1).1,z.2)) from hG.comp hΦ)]
      apply lintegral_congr
      intro z
      by_cases hb : |z.1| < 1/2
      · have h := hGeom.2.2 i z.1 hb
        have ht : ((shifted c k i z.1).1,P.2) = shifted c k i z.1 := by
          refine Prod.ext rfl ?_
          change P.2 = (total k).2
          exact (congrArg Prod.snd (hardShiftTriple_total hP hq n)).symm
        have hc : shifted c k i z.1 ∈ futureCone := by
          have hs := Real.sqrt_pos.mp h.2
          rw [minkowski, real_inner_self_eq_norm_sq] at hs
          exact (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp (by nlinarith only [hs])
        change _ * F (incoming c k i z.1 z.2) =
          _ * (if ((shifted c k i z.1).1,P.2) ∈ futureCone then
            F (boostedRestPair ((shifted c k i z.1).1,P.2) z.2) else 0)
        rw [ht, ite_eq_left hc, incoming_eq_boostedRestPair c k i z.1 z.2 h]
      · have h0 : hardShiftRowWeight k z = 0 := by
          rw [hardShiftRowWeight, hardShift_jitter_eq_zero (le_of_not_gt hb), zero_mul]
        simp [Pi.mul_apply, h0]
    _ = _ := by
      rw [hardShiftRowMeasure_lintegral c k (hk.1 2) i hG]
      unfold sampleMeasure
      have hpair : Measurable (fun z : Sample => ((P.1,n),z)) :=
        measurable_const.prodMk measurable_id
      have hK₀ := (measurable_hardShiftChartDensity c P.2 q i).comp hpair
      have hK : Measurable (fun z : Sample =>
          hardShiftChartDensity c P.2 q i P.1 n z.1 z.2 * G z) := by
        change Measurable ((fun z : Sample => hardShiftChartDensity c P.2 q i P.1 n z.1 z.2) * G)
        exact hK₀.mul hG
      rw [lintegral_prod_symm' _ hK]
      exact lintegral_congr fun a => lintegral_congr fun t => by
        rw [hardShiftChartDensity_eq c hP hq i n t a]

end QG.Scalar.Scattering
