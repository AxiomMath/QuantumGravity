import QG.Scalar.Fields.Newton.Angular.HighPriceComposite
import QG.Scalar.Fields.Newton.Angular.HighPriceReading
import QG.Scalar.Fields.Newton.Activation.NewtonMassSmooth

/-! The squared mass profile extends the phase price to the full strong ball. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The squared mass profile is smooth after any fixed real scaling of its energy argument. -/
theorem high_price_profile_smooth (c : Constants) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ContDiff ℝ ∞ (fun e : ℝ => movingOrderedWaitTaylorMassProfile c a (s * e) ^ 2) :=
  ((newton_mass_profile_smooth c ha).comp (contDiff_const.mul contDiff_id)).pow 2

/-- The cutoff is locally zero above the collar, so the price on the
smaller set also bounds the cut Hamiltonian on the entire ball. -/
theorem high_price_cut (c : Constants) {a : ℝ} (ha : 0 < a) (s : ℝ) {r : ℝ}
    (hr : r ≤ 1) {f : E → ℝ}
    (hf : HighPhasePrice {z : E | ‖z‖ ≤ r ∧ s * strongFree z ≤ 2 * (c.mass * a)} f) :
    HighPhasePrice {z : E | ‖z‖ ≤ r}
      (fun z => movingOrderedWaitTaylorMassProfile c a (s * strongFree z) ^ 2 * f z) := by
  let Z := {z : E | ‖z‖ ≤ r ∧ s * strongFree z ≤ 2 * (c.mass * a)}
  let F (z : E) := movingOrderedWaitTaylorMassProfile c a (s * strongFree z) ^ 2 * f z
  let g (p : Fin 2 → ℝ) := movingOrderedWaitTaylorMassProfile c a (s * p 0) ^ 2 * p 1
  let legs : Fin 2 → E → ℝ := ![strongFree, f]
  have hg : ContDiff ℝ ∞ g :=
    ((high_price_profile_smooth c ha s).comp (contDiff_apply ℝ ℝ (0 : Fin 2))).mul
      (contDiff_apply ℝ ℝ (1 : Fin 2))
  have hLegs (i : Fin 2) : HighPhasePrice Z (legs i) := by
    fin_cases i
    · exact high_price_free.mono (fun z hz => hz.1.trans hr)
    · exact hf
  have hF : HighPhasePrice Z F := by
    simpa only [g, legs, F, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (HighPhasePrice.comp hg hLegs)
  obtain ⟨hPair, hSmooth, C, hC, hBound, hLow⟩ := hF
  have hMass : 0 < c.mass * a :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hOff {z : E} (hz : 2 * (c.mass * a) < s * strongFree z) :
      F =ᶠ[𝓝 z] fun _ => 0 := by
    have hCont : ContinuousAt (fun q : E => s * strongFree q) z :=
      continuousAt_const.mul (strongFree_hasFDerivAt z).continuousAt
    filter_upwards [hCont.tendsto.eventually_const_lt hz] with q hq
    have hZero : movingOrderedWaitTaylorMassProfile c a (s * strongFree q) = 0 := by
      by_contra hActive
      have hUpper := (movingOrderedWaitTaylorMassProfile_support c ha hActive).2
      linarith only [hUpper, hq, hMass]
    simp [F, hZero]
  have hOffGrad {z : E} (hz : 2 * (c.mass * a) < s * strongFree z) :
      newtonGradient F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(hOff hz).fderiv (𝕜 := ℝ)] with q hq
    apply newton_gradient_of_pair
    intro v
    simp [hq]
  change HighPhasePrice {z : E | ‖z‖ ≤ r} F
  refine ⟨hPair, hSmooth, C, hC, ?_, ?_⟩
  · intro z hz
    by_cases hEnergy : s * strongFree z ≤ 2 * (c.mass * a)
    · exact hBound z ⟨hz, hEnergy⟩
    · have hOutside := lt_of_not_ge hEnergy
      have hGrad := hOffGrad hOutside
      rw [(hOff hOutside).eq_of_nhds, hGrad.eq_of_nhds, hGrad.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      simpa only [abs_zero, norm_zero, ContinuousLinearMap.opNorm_zero] using
        And.intro hC (And.intro hC hC)
  · intro u hu y v hy hyW hv hSupport hz
    by_cases hEnergy : s * strongFree (newtonPoint y) ≤ 2 * (c.mass * a)
    · exact hLow hu hy hyW hv hSupport ⟨hz, hEnergy⟩
    · refine ⟨(hPair (newtonPoint y)).differentiableAt, ?_⟩
      rw [(hOff (lt_of_not_ge hEnergy)).fderiv_eq (𝕜 := ℝ), fderiv_const_apply, zero_apply, abs_zero]
      exact mul_nonneg hC (newton_low_price_nonneg u y v)

end QG.Scalar.Fields
