import QG.Scalar.Scattering.LateTime.Groups.LateRadialPlane
import QG.Scalar.Scattering.Radial.RadialPVFixed
import QG.Scalar.Scattering.Radial.RadialProduct
import Mathlib.Analysis.Calculus.Rademacher

/-! The positive-radius truncation of the fixed-width radial principal value. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- On a Lipschitz scalar fibre, removing radii up to `δ` costs at most
`2*K*L*δ` almost everywhere, uniformly for widths in `(0,1]`. -/
theorem late_group_fold (ϑ : Cutoff) {w K L δ : ℝ} (hw : WidthValid (some w))
    (hK : 0 ≤ K) (hcut : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K)
    (hL : 0 ≤ L) (hδ : δ ∈ Ioc (0 : ℝ) 1) {f : ℝ → ℂ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * |x-y|) (u : RadialScalarL2)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ‖radialFourierOperator ϑ w u x - (∫ r in δ..1, (ϑ.value r / (Real.pi * r) : ℝ) •
        (f (x-w*r) - f (x+w*r)))‖ ≤ 2 * K * L * δ := by
  have hLip : LipschitzWith ⟨L, hL⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (f x) (f y) ≤ L * dist x y
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hf x y
  have hDeriv : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ f x :=
    hLip.ae_differentiableAt
  filter_upwards [radialFourierOperator_principal ϑ hw u, hDeriv] with x hPV hx
  let G (r : ℝ) := (ϑ.value r / (Real.pi * r) : ℝ) • (f (x-w*r) - f (x+w*r))
  have hFold := tendsto_radial_principalValue_fold ϑ hw.1 hw.2 x hLip.continuous hx.hasDerivAt
  have hPVeq : radialFourierOperator ϑ w u x = ∫ r in Ioi (0 : ℝ), G r := by
    apply tendsto_nhds_unique hPV
    refine hFold.congr (fun ε => ?_)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu] with y hy
    rw [hy]
  have hInterval : (∫ r in Ioi (0 : ℝ), G r) = ∫ r in (0 : ℝ)..1, G r := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have hzero : ϑ.value r = 0 := Function.notMem_support.mp fun h =>
      hr.2 ⟨hr.1, (ϑ.support (subset_tsupport _ h)).2.le⟩
    simp only [G, hzero, zero_div, zero_smul]
  have hbound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : ‖G r‖ ≤ 2 * K * L := by
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hcoef : |ϑ.value r / (Real.pi * r)| ≤ K / r := by
      rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hr.1)]
      exact (div_le_div_of_nonneg_right (hcut r ⟨hr.1.le, hr.2⟩)
        (mul_nonneg Real.pi_pos.le hr.1.le)).trans
        (div_le_div_of_nonneg_left hK hr.1 (le_mul_of_one_le_left hr.1.le hπ))
    have hdiff : ‖f (x-w*r) - f (x+w*r)‖ ≤ (2 * L) * r := by
      calc
        _ ≤ L * |(x-w*r) - (x+w*r)| := hf _ _
        _ = (2 * L) * (w*r) := by
          rw [show x-w*r-(x+w*r) = -(2*(w*r)) by ring, abs_neg,
            abs_of_nonneg (by positivity [hw.1, hr.1])]
          ring
        _ ≤ (2 * L) * r :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.1.le hw.2) (by positivity)
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (K / r) * ((2 * L) * r) :=
        mul_le_mul hcoef hdiff (norm_nonneg _) (div_nonneg hK hr.1.le)
      _ = 2 * K * L := by field_simp [hr.1.ne']
  have hInt : IntervalIntegrable G volume 0 1 := by
    have hϑ : Continuous ϑ.value := (ϑ.smooth 0).continuous
    have hfc : Continuous f := hLip.continuous
    have hMeas : Measurable G := by unfold G; fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)).ne
      (C := 2 * K * L)).mono' hMeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
  have hNear : IntervalIntegrable G volume 0 δ := hInt.mono_set' (by
    rw [uIoc_of_le hδ.1.le, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc le_rfl hδ.2)
  have hTail : IntervalIntegrable G volume δ 1 := hInt.mono_set' (by
    rw [uIoc_of_le hδ.2, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc hδ.1.le le_rfl)
  change ‖radialFourierOperator ϑ w u x - (∫ r in δ..1, G r)‖ ≤ 2 * K * L * δ
  rw [hPVeq, hInterval, ← intervalIntegral.integral_add_adjacent_intervals hNear hTail,
    add_sub_cancel_right]
  have hNearBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := G) (a := 0) (b := δ) (C := 2 * K * L) (fun r hr =>
      hbound r ((Ioc_subset_Ioc le_rfl hδ.2) (by rwa [uIoc_of_le hδ.1.le] at hr)))
  simpa only [sub_zero, abs_of_pos hδ.1] using hNearBound

end QG.Scalar.Scattering
