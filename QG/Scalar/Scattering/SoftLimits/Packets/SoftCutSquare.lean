import QG.Scalar.Scattering.Shifts.HardShiftMarkedBound
import QG.Scalar.Scattering.SoftLimits.Packets.SoftAnnulus

/-! The physical hard-shift square estimate on a total-momentum cut and marked annulus. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

open private measurable_shiftTotal measurable_shiftRadius
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

set_option maxHeartbeats 2200000 in
/-- The cut-square integral on the physical three-body measure is bounded by the
uniform chart column price times the marked annulus price and incoming integral. -/
theorem hardShift_soft_cutSquare (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (D : ℝ) (i : Fin 2)
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    {K : Set Four} (hK : MeasurableSet K) (henergy : ∀ T ∈ K, T.1 ≤ h)
    {C : ℝ≥0∞} {F : Shell 2 → ℝ≥0∞} (hF : Measurable F)
    (hcolumn : ∀ v q : Space3, ‖q‖ ∈ Icc a b → ∀ t n₀,
      (∫⁻ e in {e : ℝ | (e,v) ∈ K}, ∫⁻ n,
        hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤ C) :
    (∫⁻ k in {k : Shell 3 | total k ∈ K ∧ radius k ∈ Icc a b},
      hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) ≤
      (solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a))) *
        (C * ∫⁻ p, F p ∂occupationSpectralMeasure 0) := by
  let P : Set (Shell 3) := {k | total k ∈ K ∧ radius k ∈ Icc a b}
  have hP : MeasurableSet P :=
    (measurable_shiftTotal hK).inter (measurable_shiftRadius measurableSet_Icc)
  let M := P.indicator (hardShiftCutSquare c B D i F)
  have hM : Measurable M := (measurable_hardShiftCutSquare c B D i hF).indicator hP
  let E : Set Space3 := {q | ‖q‖ ∈ Icc a b}
  have hE : MeasurableSet E := measurable_norm measurableSet_Icc
  let A := solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a))
  change (∫⁻ k in P, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) ≤
    A * (C * ∫⁻ p, F p ∂occupationSpectralMeasure 0)
  rw [← lintegral_indicator hP]
  change (∫⁻ k, M k ∂occupationSpectralMeasure 1) ≤ _
  rw [lintegral_occupationSpectralMeasure 1 hM, ← hardShiftIncomingChartTest_coarea hF,
    show (volume : Measure Four) = (volume : Measure ℝ).prod (volume : Measure Space3) from rfl,
    lintegral_prod_symm' _ (measurable_occupationFibreIntegral 1 hM)]
  have hGjoint : Measurable (fun z : Space3 × Sample => hardShiftIncomingChartTest z.1 F z.2) := by
    let j : Space3 × Sample → Four × Angle := fun z => ((z.2.1,z.1),z.2.2)
    have hj : Measurable j := by unfold j; fun_prop
    exact (hF.comp (measurable_boostedRestPair.comp hj)).piecewise
      (isOpen_futureCone.measurableSet.preimage hj.fst) measurable_const
  rw [← mul_assoc, ← lintegral_const_mul _ hGjoint.lintegral_prod_right']
  apply lintegral_mono
  intro v
  let S : Set ℝ := {e | (e,v) ∈ K}
  have hS : MeasurableSet S := (measurable_id.prodMk measurable_const) hK
  have hslice : (fun e : ℝ => occupationFibreIntegral 1 (e,v) M) =
      S.indicator (fun e => occupationFibreIntegral 1 (e,v) M) := by
    funext e
    by_cases he : e ∈ S
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he]
      apply occupationFibreIntegral_eq_zero_of_eq_zero_on_total
      intro k hk
      have hkP : k ∉ P := by
        intro hkp
        apply he
        change (e,v) ∈ K
        rw [← hk]
        exact hkp.1
      exact indicator_of_notMem hkP _
  change (∫⁻ e : ℝ, occupationFibreIntegral 1 (e,v) M) ≤
    (A * C) * ∫⁻ z, hardShiftIncomingChartTest v F z ∂sampleMeasure
  rw [hslice, lintegral_indicator hS, mul_assoc]
  let G := hardShiftIncomingChartTest v F
  have hG : Measurable G := measurable_hardShiftIncomingChartTest v hF
  let R (e : ℝ) (q : Space3) (n : Angle) :=
    ∫⁻ z, hardShiftChartDensity c v q i e n z.1 z.2 * G z ∂sampleMeasure
  let w (q : Space3) := ENNReal.ofReal ((h / ‖q‖)^2)
  calc
    _ ≤ ∫⁻ e in S, ∫⁻ q in E, w q * (∫⁻ n, R e q n ∂phaseTwo) ∂occupationLegMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with e he
      by_cases hfuture : (e,v) ∈ futureCone
      · rw [hardShiftTriple_fibre _ hfuture hM, ← lintegral_indicator hE]
        change (∫⁻ q in threeBodySoftDomain (e,v), ∫⁻ n : Angle,
          M (hardShiftTriple (e,v) q n) ∂phaseTwo ∂occupationLegMeasure) ≤ _
        rw [← lintegral_indicator (measurableSet_threeBodySoftDomain (e,v))]
        apply lintegral_mono
        intro q
        by_cases hq : q ∈ threeBodySoftDomain (e,v)
        · rw [indicator_of_mem hq]
          have hr (n : Angle) : radius (hardShiftTriple (e,v) q n) = ‖q‖ :=
            congrArg Norm.norm (Fin.snoc_last _ _)
          by_cases hann : q ∈ E
          · rw [indicator_of_mem hann]
            have hR : Measurable (R e q) := by
              have hj : Measurable (fun z : Angle × Sample => ((e,z.1),z.2) : _ → Sample × Sample) :=
                (measurable_const.prodMk measurable_fst).prodMk measurable_snd
              exact (((measurable_hardShiftChartDensity c v q i).comp hj).mul
                (hG.comp measurable_snd)).lintegral_prod_right'
            rw [← lintegral_const_mul _ hR]
            apply lintegral_mono
            intro n
            let k := hardShiftTriple (e,v) q n
            have ht : total k = (e,v) := hardShiftTriple_total hfuture hq n
            have hk : k ∈ P := by
              change total k ∈ K ∧ radius (hardShiftTriple (e,v) q n) ∈ Icc a b
              rw [ht, hr]
              exact ⟨he, hann⟩
            change M k ≤ w q * R e q n
            rw [show M k = hardShiftCutSquare c B D i F k from indicator_of_mem hk _]
            unfold hardShiftCutSquare
            split_ifs with good
            · rw [hardShiftTriple_incomingRow c hB hsmall hfuture hq n i good.1 good.2.1 hF]
              change ENNReal.ofReal ((energy k / radius k)^2) * R e q n ≤ w q * R e q n
              apply mul_le_mul' _ le_rfl
              apply ENNReal.ofReal_le_ofReal
              have heq : energy k = e := congrArg Prod.fst ht
              have he₀ : 0 ≤ e := (norm_nonneg v).trans (show ‖v‖ < e from hfuture).le
              have he₁ : e ≤ h := henergy (e,v) he
              rw [heq, hr]
              exact pow_le_pow_left₀ (div_nonneg he₀ (norm_nonneg q))
                (div_le_div_of_nonneg_right he₁ (norm_nonneg q)) 2
            · exact bot_le
          · rw [indicator_of_notMem hann, ← lintegral_zero]
            apply le_of_eq
            apply lintegral_congr
            intro n
            have hk : hardShiftTriple (e,v) q n ∉ P := by
              intro hk
              have hkr : radius (hardShiftTriple (e,v) q n) ∈ Icc a b := hk.2
              rw [hr] at hkr
              exact hann hkr
            exact indicator_of_notMem hk _
        · rw [indicator_of_notMem hq]
          exact bot_le
      · rw [occupationFibreIntegral_eq_zero_outside 1 hfuture]
        exact bot_le
    _ ≤ _ := hardShift_soft_annulus c v i hh ha hab hS hG (hcolumn v)

end QG.Scalar.Scattering
