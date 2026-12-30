import QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Uniform Hilbert–Schmidt bounds for the actual compact-annulus
densities after removing one momentum on each side. -/

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

/-- A localized coefficient on two lists, at their common spatial
total. The input and output keep all but their last momenta. -/
def spatialTrialCoefficient (c : Constants) {m n : ℕ}
    (K : Shell (m+1) × Shell ((n+1)+1) → ℂ)
    (P : Space3) (z : Shell m × (Shell n × Space3)) : ℂ :=
  K (atSpatial c P z.1, atSpatial c P (Fin.snoc z.2.1 z.2.2))

theorem spatialTrialCoefficient_measurable (c : Constants) {m n : ℕ}
    {K : Shell (m+1) × Shell ((n+1)+1) → ℂ} (hmK : Measurable K) :
    Measurable (fun z : Space3 × (Shell m × (Shell n × Space3)) =>
      spatialTrialCoefficient c K z.1 z.2) :=
  hmK.comp (((measurable_atSpatial c m).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_atSpatial c (n+1)).comp
      (measurable_fst.prodMk ((measurable_shell_snoc n).comp measurable_snd.snd))))

private def trialCoefficientBox (m n : ℕ) (R : ℝ) : Set (Shell m × (Shell n × Space3)) :=
  closedBall 0 R ×ˢ (closedBall 0 R ×ˢ closedBall 0 R)

private theorem trialCoefficientBox_compact (m n : ℕ) (R : ℝ) :
    IsCompact (trialCoefficientBox m n R) :=
  IsCompact.prod (isCompact_closedBall _ _)
    (IsCompact.prod (isCompact_closedBall _ _) (isCompact_closedBall _ _))

private theorem trialCoefficient_support (c : Constants) {m n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (P : Space3) {z : Shell m × (Shell n × Space3)}
    (hz : spatialTrialCoefficient c K P z ≠ 0) : z ∈ trialCoefficientBox m n R := by
  obtain ⟨ho, hi⟩ := hK hz
  change (∀ i, ‖(atSpatial c P z.1) i‖ ≤ R) at ho
  change (∀ i, ‖(atSpatial c P (Fin.snoc z.2.1 z.2.2)) i‖ ≤ R) at hi
  simp only [atSpatial_eq_snoc] at ho hi
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa only [Fin.snoc_castSucc] using ho i.castSucc
  · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa only [Fin.snoc_castSucc] using hi i.castSucc.castSucc
  · rw [mem_closedBall, dist_zero_right]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hi (Fin.last n).castSucc

/-- A uniform pointwise bound on a compact active-momentum coefficient
gives a uniform square-integrable kernel. The cost uses the finite box
volume of precisely the retained Cartesian momenta. -/
theorem spatialTrialCoefficient_HilbertSchmidt (c : Constants) {m n : ℕ} {R C : ℝ}
    (hR : 0 ≤ R) {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (P : Space3) :
    let μ := (volume : Measure (Shell m)).prod ((volume : Measure (Shell n)).prod volume)
    MemLp (spatialTrialCoefficient c K P) 2 μ ∧
      (∫ z, ‖spatialTrialCoefficient c K P z‖^2 ∂μ) ≤
        C^2 * μ.real (trialCoefficientBox m n R) := by
  intro μ
  let D := trialCoefficientBox m n R
  let f := spatialTrialCoefficient c K P
  have hm : Measurable f :=
    (spatialTrialCoefficient_measurable c hmK).comp (measurable_const.prodMk measurable_id)
  have hD : MeasurableSet D := (trialCoefficientBox_compact m n R).measurableSet
  have he : D.indicator f = f := by
    funext z
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      exact (by_contra fun hf => hz (trialCoefficient_support c hR hK P hf)).symm
  have hf (z) : ‖f z‖ ≤ C := hC _
  have : IsFiniteMeasure (μ.restrict D) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    dsimp [μ,D,trialCoefficientBox]
    simp only [Measure.prod_prod]
    exact ENNReal.mul_lt_top (isCompact_closedBall _ _).measure_lt_top
      (ENNReal.mul_lt_top (isCompact_closedBall _ _).measure_lt_top (isCompact_closedBall _ _).measure_lt_top)
  have hi : MemLp f 2 μ := by
    rw [← he, memLp_indicator_iff_restrict hD.nullMeasurableSet]
    exact MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hf)
  refine ⟨hi, ?_⟩
  have hEq : (fun z => ‖f z‖^2) = D.indicator (fun z => ‖f z‖^2) := by
    funext z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hzero : f z = 0 := by_contra fun hh => hz (trialCoefficient_support c hR hK P hh)
      simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  change (∫ z, ‖f z‖^2 ∂μ) ≤ _
  rw [hEq, integral_indicator hD]
  calc
    _ ≤ ∫ _ : Shell m × (Shell n × Space3), C^2 ∂μ.restrict D :=
      integral_mono_ae (hi.integrable_norm_pow (by norm_num)).restrict (integrable_const _)
        (Filter.Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _) (hf z) 2)
    _ = _ := by
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
        ← measureReal_def, mul_comm]

end QG.Scalar.Scattering
