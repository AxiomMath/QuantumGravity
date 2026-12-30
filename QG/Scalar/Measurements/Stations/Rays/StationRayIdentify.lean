import QG.Scalar.Measurements.Stations.Rays.StationRayDual
import QG.Scalar.Measurements.Stations.Rays.StationRayMode
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatFlux
import QG.Scalar.Measurements.Stations.Rays.StationCutSeparate

/-! Identification of the regular raised wave with the marked optical derivative. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open Barriers (modes)
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial
open private stationFlat_support_Icc from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


variable {d : ℝ}

private theorem rayTrace_sep {f g : ℝ → ℝ} (hf : Continuous f) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioo 0 d →
      (IntegrableOn (fun x => g x * v x) (Ioi 0) ∧
        (∫ x, v x * f x) = ∫ x in Ioi (0:ℝ), g x * v x)) :
    EqOn f g (Ioo 0 d) := by
  have cont : ContinuousOn g (Ioo 0 d) := hg.mono Ioo_subset_Ioi_self
  have loc : LocallyIntegrableOn (f-g) (Ioo 0 d) volume :=
    (hf.continuousOn.sub cont).locallyIntegrableOn measurableSet_Ioo
  have test (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
      (hs : tsupport v ⊆ Ioo 0 d) : (∫ x, v x • (f-g) x) = 0 := by
    obtain ⟨hi,he⟩ := h v hv hc hs
    have off (x : ℝ) (hx : x ∉ Ioi (0:ℝ)) : g x * v x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (f := v) (fun ht => hx (hs ht).1),mul_zero]
    have h₁ : Integrable (fun x => v x * f x) :=
      (hv.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right
    have h₂ := hi.integrable_of_forall_notMem_eq_zero off
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero off] at he
    simpa only [smul_eq_mul,Pi.sub_apply,mul_sub,mul_comm _ (g _)] using
      (integral_sub h₁ h₂).trans (sub_eq_zero.mpr he)
  have hae : f =ᵐ[volume.restrict (Ioo 0 d)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc test)]
      with x hx he
    exact sub_eq_zero.mp (he hx)
  exact Measure.eqOn_of_ae_eq hae hf.continuousOn cont
    (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)

/-- Test the actual marked cone before raising the wave. The normalization
√ℏ here is the one in the physical cut reading. -/
theorem stationRayIdentify (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (j : ModeIndex)
    (hc : ContinuousOn (deriv (Canonical.FlatCone.profile c modes z U j)) (Ioi 0))
    (hd : 0 < d) {h W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (read : ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
      (∫ x, deriv h x * g x) = (pairAmp z (stationRayMode c I j g)).im)
    (observe : ∀ f : ℝ → ℝ, RadialEnergyData j.degree f → (∀ r > d, f r = 0) →
      (∫ r in (0:ℝ)..d, f r * deriv W r) =
        ∫ r in (0:ℝ)..d, lowerAll j.degree f r * deriv h r) :
    ∀ r ∈ Ioo (0:ℝ) d,
      Real.sqrt c.hbar * deriv W r = deriv (Canonical.FlatCone.profile c modes z U j) r := by
  refine fun _ hr => rayTrace_sep (f := fun r => Real.sqrt c.hbar * deriv W r)
    (continuous_const.mul (hW.continuous_deriv (by simp))) hc ?_ hr
  intro v hv hvc hs
  obtain ⟨hi,he⟩ := stationFlat_profile_flux c I hz hU j hv hvc (hs.trans Ioo_subset_Ioi_self)
  have h₀ (r : ℝ) (hr : r ≤ 0) : v r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h₁ => hr.not_gt (hs h₁).1
  have hOff (r : ℝ) (hr : d < r) : v r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h₁ => hr.not_ge (hs h₁).2.le
  obtain ⟨lo,hi'⟩ := lowerAll_preserves_support j.degree hd.le h₀ hOff
  have hs' : Function.support (lowerAll j.degree v) ⊆ Ioc 0 d :=
    fun r h₁ => ⟨lt_of_not_ge fun hr => h₁ (lo _ hr),le_of_not_gt fun hr => h₁ (hi' _ hr)⟩
  have compact : HasCompactSupport (lowerAll j.degree v) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (stationFlat_support_Icc lo hi')
  have pair := read _ ((gramData_of_smooth_compact hv hvc).lowerAll j.degree) compact
  rw [stationRayMode_lower] at pair
  change _ = (pairAmp z ((Real.sqrt c.hbar : ℂ) • modeAmp c I j v)).im at pair
  rw [pair_smul_right,Complex.im_ofReal_mul] at pair
  refine ⟨hi,?_⟩
  calc
    _ = Real.sqrt c.hbar * ∫ r in (0:ℝ)..d, v r * deriv W r := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        ((Function.support_mul_subset_left ..).trans
          ((subset_tsupport v).trans (hs.trans Ioo_subset_Ioc_self))), ← integral_const_mul]
      simp only [mul_left_comm]
    _ = Real.sqrt c.hbar * ∫ r, deriv h r * lowerAll j.degree v r := by
      rw [observe v (stationRayEnergyData _ hv hs) hOff,
        intervalIntegral.integral_eq_integral_of_support_subset
          ((Function.support_mul_subset_left ..).trans hs')]
      simp only [mul_comm]
    _ = _ := by rw [he,pair,← mul_assoc,Real.mul_self_sqrt c.quantum.le]

end QG.Scalar.Measurements.Stations
