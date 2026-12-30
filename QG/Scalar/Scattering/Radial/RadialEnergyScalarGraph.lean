import QG.Scalar.Scattering.Radial.RadialEnergyKernel
import QG.Scalar.Scattering.Radial.OccupationRadialPV
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted intertwining on the full scalar graph, using the actual sharp excisions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem radialWidthOperator_principal_graph (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (f : RadialScalarL2) :
    ∀ᵐ x ∂(volume : Measure ℝ), Tendsto
      (fun ε => ∫ y in excision x ε, (kernel ϑ width x y : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (radialWidthOperator ϑ width f x)) := by
  cases width with
  | none => exact starRadialOperator_principal_L2 ϑ f
  | some w => exact radialFourierOperator_principal ϑ hw f

private theorem measurable_excision (x ε : ℝ) : MeasurableSet (excision x ε) :=
  (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet

private theorem integrable_radialEnergyCommuteKernel_mul (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    (v : Space3) {S : ℝ} (hS : 0 ≤ S) (a x : ℝ) (g : RadialScalarL2) :
    Integrable (fun y => (radialEnergyCommuteKernel ϑ width v S a x y : ℂ) * g y) := by
  let I := Icc (x-1) (x+1)
  let F (y : ℝ) := (radialEnergyCommuteKernel ϑ width v S a x y : ℂ) * g y
  have hmeas : Measurable F := by
    apply Measurable.mul _ (Lp.stronglyMeasurable g).measurable
    apply Measurable.complex_ofReal
    have h := measurable_radialEnergyCommuteKernel (X := ℝ) ϑ width
      (v := fun _ => v) (S := fun _ => S) measurable_const measurable_const a
    exact h.comp (measurable_const (a := (0, x)).prodMk measurable_id)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hi := ((Lp.memLp g).mono_measure (Measure.restrict_le_self (s := I))).integrable (by norm_num)
  have hI : IntegrableOn F I := by
    refine (hi.norm.const_mul (radialEnergyCommuteEntryBound B a)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    change ‖(radialEnergyCommuteKernel ϑ width v S a x y : ℂ) * g y‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (abs_radialEnergyCommuteKernel_le ϑ hw hB hcut v hS a x y).trans ?_
    by_cases hy : y ∈ I
    · exact (indicator_of_mem hy _).le
    · rw [indicator_of_notMem hy]
      exact radialEnergyCommuteEntryBound_nonneg hB _
  refine ((integrable_indicator_iff measurableSet_Icc).2 hI).congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ I
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem hy]
    have hh := abs_radialEnergyCommuteKernel_le ϑ hw hB hcut v hS a x y
    rw [indicator_of_notMem hy] at hh
    have hh' := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    simp only [hh', Complex.ofReal_zero, zero_mul]

private theorem tendsto_radialCommute_excision (x : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun ε => ∫ y in excision x ε, f y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  have hlim : ∀ᵐ y ∂(volume : Measure ℝ), Tendsto
      (fun ε => (excision x ε).indicator f y) (𝓝[>] 0) (𝓝 (f y)) := by
    filter_upwards [show ∀ᵐ y ∂(volume : Measure ℝ), y ∉ ({x} : Set ℝ) from
      compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hp : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < |x-y| := (gt_mem_nhds hp).filter_mono nhdsWithin_le_nhds
    refine tendsto_const_nhds.congr' (hnear.mono fun ε hε => ?_)
    exact (indicator_of_mem (show y ∈ excision x ε from hε) f).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall fun ε => hf.aestronglyMeasurable.indicator (measurable_excision x ε))
    (Eventually.of_forall fun ε => ae_of_all _ fun y => by
      by_cases hy : y ∈ excision x ε <;> simp [hy, norm_nonneg]) hf.norm hlim
  simpa only [integral_indicator (measurable_excision x _)] using h

/-- For any graph pair of multiplication by the energy power, the actual
fixed or star radial transform intertwines with the transform plus the
absolutely integrable relative commutator. -/
theorem radialEnergyScalar_weighted_ae (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) (v : Space3)
    {S : ℝ} (hS : 0 ≤ S) (a : ℝ) (f g : RadialScalarL2)
    (hg : g =ᵐ[volume] fun y => ((radialEnergy ϑ v S y ^ a : ℝ) : ℂ) * f y) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ((radialEnergy ϑ v S x ^ a : ℝ) : ℂ) * radialWidthOperator ϑ width f x =
      radialWidthOperator ϑ width g x + ∫ y, (radialEnergyCommuteKernel ϑ width v S a x y : ℂ) * g y := by
  filter_upwards [radialWidthOperator_principal_graph ϑ hw f,
    radialWidthOperator_principal_graph ϑ hw g] with x hfT hgT
  set F := fun y => (radialEnergyCommuteKernel ϑ width v S a x y : ℂ) * g y
  have hF : Integrable F := integrable_radialEnergyCommuteKernel_mul ϑ hw hB hcut v hS a x g
  refine tendsto_nhds_unique (hfT.const_mul _) ((hgT.add (tendsto_radialCommute_excision x hF)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have hgi := radialSlice_integrable_L2 ϑ hw g x hε
  rw [← integral_add hgi hF.integrableOn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hg] with y hy
  unfold F
  rw [hy]
  have hK := congrArg (fun r : ℝ => (r : ℂ)) (radialEnergyCommuteKernel_mul_power ϑ width v hS a x y)
  push_cast at hK
  linear_combination (f y) * hK

end QG.Scalar.Scattering
