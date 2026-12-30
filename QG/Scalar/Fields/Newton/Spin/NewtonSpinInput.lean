import QG.Scalar.Fields.Newton.Spin.NewtonSpinFibre
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSlice

/-! Normalized changed-leg inputs as Bochner L² spin fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering FittedCartesianSymmetry

set_option autoImplicit false

/-- The physical changed-leg input with its factorial normalization, curried
over the unchanged spectator coordinates. -/
def newtonSpinInput {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (s d k : ℕ) :
    H.E →L[ℂ] Lp (NewtonSpin k) 2 (spectatorMeasure V s d) :=
  (Real.sqrt (((s+k).factorial : ℝ) / s.factorial) : ℂ) •
    ((newtonSpinFibre (spectatorMeasure V s d) k).toContinuousLinearMap.comp
      (trialAnnularFockChangedLegInput F hV s d k))

/-- The normalized input costs the square root of the falling factorial times
the norm of the physical annular count projection. -/
theorem newtonSpinInput_norm_le {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (s d k : ℕ) (v : H.E) :
    ‖newtonSpinInput F hV s d k v‖ ≤
      Real.sqrt (((s+k).factorial : ℝ) / s.factorial) *
        ‖trialAnnularProjection F hV (s+k) d v‖ := by
  have hNorm : ‖trialAnnularFockChangedLegInput F hV s d k v‖ =
      ‖trialAnnularProjection F hV (s+k) d v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      newton_changed_pair F hV s d k v v]
  change ‖(Real.sqrt (((s+k).factorial : ℝ) / s.factorial) : ℂ) •
    newtonSpinFibre (spectatorMeasure V s d) k (trialAnnularFockChangedLegInput F hV s d k v)‖ ≤ _
  rw [norm_smul, LinearIsometry.norm_map, hNorm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- On a coherent vector the curried input has the unchanged spectator wave
as its scalar factor and the annular spin product as its fibre. -/
theorem newtonSpinInput_expVec_ae {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (s d k : ℕ) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ z ∂spectatorMeasure V s d, newtonSpinInput F hV s d k (F.expVec f) z =
      newtonSpectator V f z • newtonSpinProduct k (newton_indicator_amp hV hf) := by
  let τ := spectatorMeasure V s d
  let a : ℂ := Real.sqrt (((s+k).factorial : ℝ) / s.factorial)
  let v := trialAnnularFockChangedLegInput F hV s d k (F.expVec f)
  let w := newtonSpinProduct k (newton_indicator_amp hV hf)
  have hInput : newtonSpinInput F hV s d k (F.expVec f) = newtonSpinFibre τ k (a • v) :=
    (map_smul (newtonSpinFibre τ k) a v).symm
  rw [hInput]
  filter_upwards [newtonSpinFibre_ae τ k (a • v),
    Measure.ae_ae_eq_curry_of_prod (newton_annular_factor_ae F hV s d k hf)] with z hz hSlice
  apply Lp.ext
  filter_upwards [hz, hSlice, Lp.coeFn_smul (newtonSpectator V f z) w] with q hq hqSlice hqSmul
  change (newtonSpinFibre τ k (a • v) z) q = (newtonSpectator V f z • w) q
  rw [hq, hqSmul, Pi.smul_apply]
  exact hqSlice

end QG.Scalar.Fields
