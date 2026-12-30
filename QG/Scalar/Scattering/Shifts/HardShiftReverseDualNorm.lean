import QG.Scalar.Scattering.Shifts.HardShiftReverseInputNorm
import QG.Scalar.Scattering.Shifts.HardShiftReverseLimit
import QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

/-! Cauchy–Schwarz in the exact reverse chart, with the canonical
Cartesian normalization for arbitrary physical test sections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private sectorDiag_ofReal from QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

local instance reverseDualPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseDualSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

def hardShiftReverseChartNorm (R : Space3 × Sample → ℂ) : ℝ :=
  Real.sqrt ((∫⁻ y, ENNReal.ofReal (‖R y‖^2)
    ∂(volume : Measure Space3).prod sampleMeasure).toReal)

private theorem reverseNorm_from_integral {R : Space3 × Sample → ℂ}
    (hR : MemLp R 2 ((volume : Measure Space3).prod sampleMeasure)) :
    hardShiftReverseChartNorm R = Real.sqrt (∫ y, ‖R y‖^2 ∂(volume : Measure Space3).prod sampleMeasure) := by
  unfold hardShiftReverseChartNorm
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR)
    (ae_of_all _ fun _ => sq_nonneg _)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

theorem hardShiftReverseChartNorm_tendsto {R : ℝ → Space3 × Sample → ℂ}
    (hR : Tendsto (fun t => ∫⁻ y, ENNReal.ofReal (‖R t y‖^2)
      ∂(volume : Measure Space3).prod sampleMeasure) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => hardShiftReverseChartNorm (R t)) (cocompact ℝ) (𝓝 0) := by
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hR
  simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero, hardShiftReverseChartNorm] using
    Real.continuous_sqrt.continuousAt.tendsto.comp ht

private theorem reverseInputChartNorm_le (c : Constants) {u : Sector 2} (s : Spins 2)
    (hu : Measurable (fun k => u k s))
    (hU : ∀ j, MemLp (fun k => cartesian c u k j) 2 (volume : Measure (Shell 2))) :
    hardShiftReverseChartNorm (hardShiftReverseInputTest u s) ≤
      (2*Real.pi)^2 * normSector (cartesian c u) := by
  unfold hardShiftReverseChartNorm
  rw [hardShiftReverseInputTest_cartesian_sq c s hu,ENNReal.toReal_mul,Real.sqrt_mul
    ENNReal.toReal_nonneg]
  have hN : Real.sqrt spectralNormalization.toReal = (2*Real.pi)^2 := by
    unfold spectralNormalization
    rw [ENNReal.toReal_ofReal (by positivity),show (2*Real.pi)^4 = ((2*Real.pi)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [hN]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.sqrt_le_sqrt
  have hmono : (∫⁻ k, ENNReal.ofReal (‖cartesian c u k s‖^2)) ≤
      ENNReal.ofReal ((sectorInner (cartesian c u) (cartesian c u)).re) := by
    rw [sectorDiag_ofReal hU]
    exact Finset.single_le_sum (f := fun j : Spins 2 => ∫⁻ k : Shell 2,
      ENNReal.ofReal (‖cartesian c u k j‖^2)) (fun _ _ => zero_le) (Finset.mem_univ s)
  have hf := sectorInner_diag_nonneg (cartesian c u)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono).trans_eq (ENNReal.toReal_ofReal hf)

theorem hardShiftReverseRow_component_dual_le (c : Constants) (B D t : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) {u : Sector 2}
    (hu : Measurable (fun k => u k s))
    (hU : ∀ j, MemLp (fun k => cartesian c u k j) 2 (volume : Measure (Shell 2)))
    (hR : MemLp (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2)
      2 ((volume : Measure Space3).prod sampleMeasure)) :
    Integrable (fun v : Space3 => ∫ z : Sample,
      conj (hardShiftReverseRow c B D t v i a s w z) * u (hardShiftIncomingPair v z) s ∂sampleMeasure)
      volume ∧
    ‖∫ v : Space3, ∫ z : Sample,
      conj (hardShiftReverseRow c B D t v i a s w z) * u (hardShiftIncomingPair v z) s ∂sampleMeasure‖ ≤
      ((2*Real.pi)^2 * hardShiftReverseChartNorm
        (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2)) *
        normSector (cartesian c u) := by
  let μ := (volume : Measure Space3).prod sampleMeasure
  let R (y : Space3 × Sample) := hardShiftReverseRow c B D t y.1 i a s w y.2
  let U := hardShiftReverseInputTest u s
  have hUt : MemLp U 2 μ := hardShiftReverseInputTest_memLp c s hu (hU s)
  have hRc : MemLp (fun y => conj (R y)) 2 μ := by
    apply hR.of_le_mul (Complex.continuous_conj.measurable.comp_aemeasurable
      hR.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (c := 1)
    exact ae_of_all _ fun y => by simp
  have hI : Integrable (fun y => conj (R y) * U y) μ := hRc.integrable_mul hUt
  have hfun (v : Space3) : (∫ z : Sample,
      conj (hardShiftReverseRow c B D t v i a s w z) * u (hardShiftIncomingPair v z) s ∂sampleMeasure) =
      ∫ z : Sample, conj (R (v,z)) * U (v,z) ∂sampleMeasure := by
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : (v,z) ∈ hardShiftReverseInputDomain
    · have hval : U (v,z) = u (hardShiftIncomingPair v z) s := indicator_of_mem hz _
      change _ = conj (R (v,z)) * U (v,z)
      rw [hval]
    · have hzero := hardShiftReverseRow_zero_off_future c B D t v i a s w z hz
      change conj (R (v,z)) * _ = conj (R (v,z)) * _
      have hr : R (v,z) = 0 := hzero
      simp [hr]
  refine ⟨hI.integral_prod_left.congr (ae_of_all _ fun v => (hfun v).symm),?_⟩
  have hEq : (∫ v : Space3, ∫ z : Sample,
      conj (hardShiftReverseRow c B D t v i a s w z) * u (hardShiftIncomingPair v z) s ∂sampleMeasure) =
      ∫ y, conj (R y) * U y ∂μ := by
    rw [integral_prod _ hI]
    exact integral_congr_ae (ae_of_all _ hfun)
  rw [hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h₂ : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hCS := integral_mul_norm_le_Lp_mul_Lq h₂
    (show MemLp R (ENNReal.ofReal 2) μ by simpa using hR)
    (show MemLp U (ENNReal.ofReal 2) μ by simpa using hUt)
  simp only [norm_mul,Complex.norm_conj]
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hCS
  refine hCS.trans ?_
  change _ ≤ ((2*Real.pi)^2 * hardShiftReverseChartNorm R) * normSector (cartesian c u)
  calc
    _ = hardShiftReverseChartNorm R * hardShiftReverseChartNorm U :=
      congrArg₂ (· * ·) (reverseNorm_from_integral (show MemLp R 2 μ from hR)).symm
        (reverseNorm_from_integral hUt).symm
    _ ≤ hardShiftReverseChartNorm R * ((2*Real.pi)^2 * normSector (cartesian c u)) :=
      mul_le_mul_of_nonneg_left (reverseInputChartNorm_le c s hu hU) (Real.sqrt_nonneg _)
    _ = ((2*Real.pi)^2 * hardShiftReverseChartNorm R) * normSector (cartesian c u) := by ring

end QG.Scalar.Scattering
