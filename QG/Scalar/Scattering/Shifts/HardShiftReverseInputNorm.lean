import QG.Scalar.Scattering.Shifts.HardShiftReversePairing
import QG.Scalar.Scattering.Shifts.HardShiftReverseMeasurable

/-! Exact squared norm of a Cartesian two-shell test in the reverse input
chart, restricted to the future cone. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShiftInputEquiv hardShiftInputEquiv_preserves hardShiftPairSpectral_eq
  from QG.Scalar.Scattering.Shifts.HardShiftReversePairing
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

local instance reverseInputPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseInputSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

def hardShiftReverseInputDomain : Set (Space3 × Sample) := {y | ‖y.1‖ < y.2.1}

def hardShiftReverseInputTest (u : Sector 2) (s : Spins 2) : Space3 × Sample → ℂ :=
  hardShiftReverseInputDomain.indicator (fun y => u (hardShiftIncomingPair y.1 y.2) s)

theorem measurableSet_hardShiftReverseInputDomain : MeasurableSet hardShiftReverseInputDomain :=
  measurableSet_lt measurable_fst.norm measurable_snd.fst

theorem measurable_hardShiftReverseInputTest {u : Sector 2} (s : Spins 2)
    (hu : Measurable (fun k => u k s)) : Measurable (hardShiftReverseInputTest u s) :=
  (hu.comp measurable_hardShiftIncomingPair_joint).indicator measurableSet_hardShiftReverseInputDomain

theorem hardShiftReverseInput_lintegral {f : Shell 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Space3 × Sample, hardShiftReverseInputDomain.indicator
      (fun y => f (hardShiftIncomingPair y.1 y.2)) y ∂(volume : Measure Space3).prod sampleMeasure) =
      ∫⁻ k, f k ∂occupationSpectralMeasure 0 := by
  let C := futureCone ×ˢ (univ : Set Angle)
  let F := fun x : Four × Angle => f (boostedRestPair x.1 x.2)
  have hC : MeasurableSet C := isOpen_futureCone.measurableSet.prod MeasurableSet.univ
  have hF : Measurable F := hf.comp measurable_boostedRestPair
  have hPr : (volume.restrict futureCone).prod phaseTwo =
      ((volume : Measure Four).prod phaseTwo).restrict C := by
    unfold C
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure Four)) (ν := phaseTwo)
        futureCone (univ : Set Angle))
  have hμ : occupationSpectralMeasure 0 = Measure.map (fun x : Four × Angle => boostedRestPair x.1 x.2)
      (((volume : Measure Four).prod phaseTwo).restrict C) := by
    rw [← hardShiftPairSpectral_eq,pairSpectral_eq_map,hPr]
  calc
    _ = ∫⁻ y, C.indicator F y ∂(volume : Measure Four).prod phaseTwo := by
      rw [← hardShiftInputEquiv_preserves.map_eq,
        lintegral_map (hF.indicator hC) hardShiftInputEquiv.measurable]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ hardShiftReverseInputDomain
      · have hcy : hardShiftInputEquiv y ∈ C := ⟨hy,mem_univ _⟩
        rw [indicator_of_mem hy,indicator_of_mem hcy]
        rfl
      · have hcy : hardShiftInputEquiv y ∉ C := fun h => hy h.1
        rw [indicator_of_notMem hy,indicator_of_notMem hcy]
    _ = _ := by
      rw [lintegral_indicator hC,hμ,lintegral_map hf measurable_boostedRestPair]

theorem hardShiftReverseInputTest_cartesian_sq (c : Constants) {u : Sector 2} (s : Spins 2)
    (hu : Measurable (fun k => u k s)) :
    (∫⁻ y, ENNReal.ofReal (‖hardShiftReverseInputTest u s y‖^2)
      ∂(volume : Measure Space3).prod sampleMeasure) =
      spectralNormalization * ∫⁻ k, ENNReal.ofReal (‖cartesian c u k s‖^2) := by
  let f (k : Shell 2) := ENNReal.ofReal (‖u k s‖^2)
  have hf : Measurable f := (hu.norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ y, hardShiftReverseInputDomain.indicator
      (fun y => f (hardShiftIncomingPair y.1 y.2)) y ∂(volume : Measure Space3).prod sampleMeasure := by
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ hardShiftReverseInputDomain
      · simp only [hardShiftReverseInputTest,indicator_of_mem hy,f]
      · simp [hardShiftReverseInputTest,indicator_of_notMem hy]
    _ = _ := by
      rw [hardShiftReverseInput_lintegral hf,lintegral_hardShiftCartesian_sq c 0 hu]

open private hardShiftShifted_jitter from QG.Scalar.Scattering.Shifts.HardShiftReverseRow
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction

theorem hardShiftReverseCoeff_incomingFuture (c : Constants) (B D : ℝ)
    {v : Space3} {i : Fin 2} {a : Spins 3} {s : Spins 2}
    {o : HardShiftOutgoingFibre} {z : Sample}
    (h : hardShiftReverseCoeff c B D v i a s o z ≠ 0) :
    (v,z) ∈ hardShiftReverseInputDomain := by
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  let u := hardShiftToJitter c k i z
  have hguard : out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
      activeSample k u ∧ future (shifted c k i u.1) := by
    by_contra hn
    exact h (ite_eq_right hn)
  have ht : total k = (o.1,v) := hardShiftTriple_total hguard.1.1 hguard.1.2 o.2.2
  have hf := hardShift_cone_of_future hguard.2.2.2.2.2
  change shifted c k i (hardShiftToJitter c k i z).1 ∈ futureCone at hf
  rw [hardShiftShifted_jitter c k (hguard.2.1.1 2) i z,ht] at hf
  exact hf

theorem hardShiftReverseRow_zero_off_future (c : Constants) (B D t : ℝ)
    (v : Space3) (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (z : Sample)
    (hz : (v,z) ∉ hardShiftReverseInputDomain) :
    hardShiftReverseRow c B D t v i a s w z = 0 := by
  have hzero (o : HardShiftOutgoingFibre) : hardShiftReverseCoeff c B D v i a s o z = 0 := by
    by_contra h
    exact hz (hardShiftReverseCoeff_incomingFuture c B D h)
  simp [hardShiftReverseRow,hzero]

theorem hardShiftReverseInputTest_memLp (c : Constants) {u : Sector 2} (s : Spins 2)
    (hu : Measurable (fun k => u k s))
    (hL : MemLp (fun k => cartesian c u k s) 2 (volume : Measure (Shell 2))) :
    MemLp (hardShiftReverseInputTest u s) 2 ((volume : Measure Space3).prod sampleMeasure) := by
  have hm := measurable_hardShiftReverseInputTest s hu
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [hardShiftReverseInputTest_cartesian_sq c s hu]
  have hI := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hfin := hI.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)] at hfin
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end QG.Scalar.Scattering
