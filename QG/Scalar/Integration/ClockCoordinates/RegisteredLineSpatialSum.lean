import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialRead
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-! Sum the squared spatial norms on the original fine-label partition. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredLineReference

open private dyad spatialCell_measurable spatial_partition spatialRead_restrict spatialRead_zero
  spatialRead_aestronglyMeasurable from QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialRead
open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

set_option autoImplicit false

variable (s : Schedule) (j : ℕ) (μ : Measure Front.Fine)
  (hμ : ∀ᵐ q ∂μ, Eligible s q.1.1 (BH.total q.1) q.1.2.2.1)
  (T : ℝ → ℝ → Op completedHilbert) (P : Op completedHilbert)
  (L : ℝ → ℝ → completedHilbert.E →ₗ[ℂ] (Front.Fine × Space3 → completedHilbert.E))

local notation "ν" => μ.prod (volume : Measure Space3)

variable
  (hmass : ∀ u : completedHilbert.E,
    (∑' k : SpatialKey s j, ENNReal.ofReal (‖T k.val.1 k.val.2 u‖ ^ 2)) =
      ENNReal.ofReal (‖P u‖ ^ 2))
  (hrow : ∀ (k : SpatialKey s j) (u : completedHilbert.E),
    let f := L k.val.1 k.val.2 (T k.val.1 k.val.2 u)
    let m := μ.prod (volume : Measure Space3)
    MemLp f 2 m ∧
      (∀ᵐ q ∂m, f q ≠ 0 → q ∈ spatialCell j k.val.1 k.val.2) ∧
      (∫ q, ‖f q‖ ^ 2 ∂m) = ‖T k.val.1 k.val.2 u‖ ^ 2)

include hμ hmass hrow in
private theorem spatialRead_lintegral (u : completedHilbert.E) :
    (∫⁻ q, ‖spatialRead j T L u q‖ₑ ^ (2 : ℕ) ∂ν) = ENNReal.ofReal (‖P u‖ ^ 2) := by
  rw [spatial_partition s j μ hμ, lintegral_add_measure, lintegral_sum_measure]
  have hzero : (∫⁻ q in (dyad j)ᶜ, ‖spatialRead j T L u q‖ₑ ^ (2 : ℕ) ∂ν) = 0 := by
    rw [← lintegral_zero (μ := (ν).restrict (dyad j)ᶜ)]
    apply lintegral_congr_ae
    filter_upwards [spatialRead_zero j μ T L u] with q hq
    simp [hq]
  rw [hzero, zero_add, ← hmass u]
  apply tsum_congr
  intro k
  let f := L k.val.1 k.val.2 (T k.val.1 k.val.2 u)
  let C := spatialCell j k.val.1 k.val.2
  obtain ⟨hf, hsupport, hnorm⟩ := hrow k u
  calc
    (∫⁻ q in C, ‖spatialRead j T L u q‖ₑ ^ (2 : ℕ) ∂ν) =
        ∫⁻ q in C, ‖f q‖ₑ ^ (2 : ℕ) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [spatialRead_restrict j μ T L k.val.1 k.val.2 u] with q hq
      exact congrArg (fun v : completedHilbert.E => ‖v‖ₑ ^ (2 : ℕ)) hq
    _ = ∫⁻ q, ‖f q‖ₑ ^ (2 : ℕ) ∂ν := by
      rw [← lintegral_indicator (spatialCell_measurable j k.val.1 k.val.2)]
      apply lintegral_congr_ae
      filter_upwards [hsupport] with q hq
      by_cases hqC : q ∈ C
      · exact indicator_of_mem hqC _
      · have hz : f q = 0 := not_not.mp (mt hq hqC)
        simp [hz]
    _ = ∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂ν := by
      apply lintegral_congr
      intro q
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ q, ‖f q‖ ^ 2 ∂ν) := by
      have hi : Integrable (fun q => ‖f q‖ ^ 2) ν :=
        (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
      exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all ν fun q => sq_nonneg ‖f q‖)).symm
    _ = ENNReal.ofReal (‖T k.val.1 k.val.2 u‖ ^ 2) := congrArg ENNReal.ofReal hnorm

include hμ hmass hrow in
private theorem spatialRead_memLp (u : completedHilbert.E) : MemLp (spatialRead j T L u) 2 ν := by
  apply (memLp_two_iff (spatialRead_aestronglyMeasurable s j μ T L hμ u
    (fun k => (hrow k u).1))).mpr
  rw [spatialRead_lintegral s j μ hμ T P L hmass hrow u]
  exact ENNReal.ofReal_lt_top

private def spatialLinear :
    completedHilbert.E →ₗ[ℂ] Lp completedHilbert.E 2 ν where
  toFun u := (spatialRead_memLp s j μ hμ T P L hmass hrow u).toLp (spatialRead j T L u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(spatialRead_memLp s j μ hμ T P L hmass hrow (u + v)).coeFn_toLp,
      Lp.coeFn_add ((spatialRead_memLp s j μ hμ T P L hmass hrow u).toLp _)
        ((spatialRead_memLp s j μ hμ T P L hmass hrow v).toLp _),
      (spatialRead_memLp s j μ hμ T P L hmass hrow u).coeFn_toLp,
      (spatialRead_memLp s j μ hμ T P L hmass hrow v).coeFn_toLp] with q huv hadd hu hv
    rw [huv, hadd, Pi.add_apply, hu, hv]
    by_cases hj : q.1.1.1 = j <;> simp [spatialRead, hj]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [(spatialRead_memLp s j μ hμ T P L hmass hrow (a • u)).coeFn_toLp,
      Lp.coeFn_smul a ((spatialRead_memLp s j μ hμ T P L hmass hrow u).toLp _),
      (spatialRead_memLp s j μ hμ T P L hmass hrow u).coeFn_toLp] with q hau hsmul hu
    rw [RingHom.id_apply, hau, hsmul, Pi.smul_apply, hu]
    by_cases hj : q.1.1.1 = j <;> simp [spatialRead, hj]

private theorem spatialLinear_norm (u : completedHilbert.E) :
    ‖spatialLinear s j μ hμ T P L hmass hrow u‖ = ‖P u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : ‖spatialLinear s j μ hμ T P L hmass hrow u‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (‖P u‖ ^ 2) := by
    rw [enorm_Lp_sq, ← spatialRead_lintegral s j μ hμ T P L hmass hrow u]
    apply lintegral_congr_ae
    exact (spatialRead_memLp s j μ hμ T P L hmass hrow u).coeFn_toLp.mono fun _ hq =>
      congrArg (fun v : completedHilbert.E => ‖v‖ₑ ^ (2 : ℕ)) hq
  simpa only [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_ofReal (sq_nonneg _)] using
    congrArg ENNReal.toReal h

variable (hP : IsStarProjection P)

/-- The original spatial read with the exact norm of the band projection. -/
def spatialCLM : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν :=
  (spatialLinear s j μ hμ T P L hmass hrow).mkContinuous 1 fun u => by
    rw [spatialLinear_norm s j μ hμ T P L hmass hrow u]
    exact P.le_of_opNorm_le hP.norm_le u

theorem spatialCLM_norm (u : completedHilbert.E) :
    ‖spatialCLM s j μ hμ T P L hmass hrow hP u‖ = ‖P u‖ :=
  spatialLinear_norm s j μ hμ T P L hmass hrow u

theorem spatialCLM_ae (u : completedHilbert.E) :
    spatialCLM s j μ hμ T P L hmass hrow hP u =ᵐ[ν] spatialRead j T L u :=
  (spatialRead_memLp s j μ hμ T P L hmass hrow u).coeFn_toLp

end QG.Scalar.Integration.RegisteredLineReference
