import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanAngularCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMeanForcing

/-! Separate bounds for the phase mean and the oscillatory configuration
on the exact projected flow, with the original configuration at entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private periodic_evalMode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMeanForcing

private theorem carrierMeanReadout_configurationSources (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (x : Space3) :
    carrierMeanReadout (sourceDensity s (configurationSources s n a u j)) x =
      carrierMeanReadout (sourceDensity s (a j)) x + carrierCutMeanReadout n x (u (.inl j)) := by
  let b := cylinderCutToSource s n (Or.inl rfl) (u (.inl j))
  have hInt (c : HarmonicLp 1) : Integrable (sourceDensity s c 0) volume :=
    (modeSourceNorm_L1_integrable
      (fun l => (sourceDensity_measurable s c l).aestronglyMeasurable)
      ((modeSourceNorm_sourceDensity s c).trans_lt enorm_lt_top)).1 0
  change carrierMeanReadout (sourceDensity s (a j + b)) x = _
  rw [carrierMeanReadout_congr (sourceDensity_add s (a j) b 0) x,
    carrierMeanReadout_add x (hInt (a j)) (hInt b), carrierCutMeanReadout_apply]
  exact congrArg (carrierMeanReadout (sourceDensity s (a j)) x + ·)
    (carrierMeanReadout_congr (cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) 0) x)

/-- The normalized phase mean of the reached configuration evolves by the
actual cutoff time-rate mean. The estimate uses the whole signed interval. -/
theorem abs_carrierPhaseMean_reachedConfigurationReadout_le (s n : ℕ) (q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    {r A U : ℝ} (hu₀ : ∀ j, u 0 (.inl j) = 0)
    (hFlow : ∀ τ ∈ Ioo (-r) r, ∀ j,
      HasDerivAt (fun t => u t (.inl j)) (u τ (.inr (0,j))) τ)
    (hA : ∀ j x, |(carrierMeanReadout (sourceDensity s (a j)) x).re| ≤ A)
    (hU : ∀ τ ∈ Ioo (-r) r, carrierReachedMeanRate n (u τ) ≤ U)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) (j : ReducedComponent) (x : Space3) :
    |carrierPhaseMean (2 * Real.pi)
      (fun θ => reachedConfigurationReadout s n q θ x a (u t) j)| ≤ A + U * |t| := by
  let f := sourceDensity s (configurationSources s n a (u t) j)
  have hf : ∀ l, AEStronglyMeasurable (f l) volume :=
    fun l => (sourceDensity_measurable s _ l).aestronglyMeasurable
  have h₀f : modeSourceNorm 0 1 f < ∞ :=
    ((modeSourceNorm_order_mono (Nat.zero_le s) 1 f).trans_eq
      (modeSourceNorm_sourceDensity s _)).trans_lt enorm_lt_top
  change |carrierPhaseMean (2 * Real.pi) (fun θ => (evalMode q f θ x).re)| ≤ _
  rw [carrierPhaseMean_evalMode q f x hf h₀f]
  dsimp only [f]
  rw [carrierMeanReadout_configurationSources, Complex.add_re]
  let E := Complex.reCLM.comp ((carrierCutMeanReadout n x).restrictScalars ℝ)
  have hf₀ : E (u 0 (.inl j)) = 0 := by rw [hu₀ j, map_zero]
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := by
    have hr := (abs_nonneg t).trans_lt (abs_lt.mpr ht)
    exact ⟨neg_lt_zero.mpr hr, hr⟩
  have hDiff := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ => (E.hasFDerivAt.comp_hasDerivAt τ (hFlow τ hτ j)).hasDerivWithinAt)
    (fun τ hτ => by
      simpa only [E, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars',
        Function.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs] using
        (abs_carrierCutMeanReadout_le_carrierReachedMeanRate n (u τ) (0,j) x).trans (hU τ hτ))
    hzero ht
  change ‖E (u t (.inl j)) - E (u 0 (.inl j))‖ ≤ U * ‖t - 0‖ at hDiff
  rw [hf₀, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hDiff
  exact (abs_add_le _ _).trans (add_le_add (hA j x) hDiff)

/-- The lifted longitudinal compatibility controls the oscillatory part,
with the discarded entrance derivative kept explicitly. -/
theorem abs_reachedConfigurationReadout_sub_phaseMean_le (s n : ℕ) (hs : 0 < s)
    {Q G X R : ℝ} (hQ : 0 < Q) (hG : 0 ≤ G) (hX : 0 ≤ X + R)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (v₀ : CylinderL2) (x : Space3)
    (hComp : u (.inr ((2 : Axis).succ,j)) =
      cylinderCut n v₀ + cylinderCutDerivative Q n 2 (u (.inl j)))
    (hRate : ∀ θ, |(cylinderCutReadout n 0 θ x (u (.inr ((2 : Axis).succ,j)))).re| ≤ G)
    (hOrd : ∀ θ, |(evalMode 0 (phaseModeDerivative 0 2
      (sourceDensity s (configurationSources s n a u j))) θ x).re| ≤ X)
    (hTail : ∀ θ, |(evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n 0 θ x v₀).re| ≤ R) (θ : ℝ) :
    |reachedConfigurationReadout s n 0 θ x a u j -
      carrierPhaseMean (2 * Real.pi) (fun φ => reachedConfigurationReadout s n 0 φ x a u j)| ≤
      (G + X + R) / Q * (2 * Real.pi) := by
  let f := sourceDensity s (configurationSources s n a u j)
  have h₁ : modeSourceNorm 1 1 f < ∞ :=
    ((modeSourceNorm_order_mono hs 1 f).trans_eq
      (modeSourceNorm_sourceDensity s _)).trans_lt enorm_lt_top
  have hper : Function.Periodic (fun φ => (evalMode 0 f φ x).re) (2 * Real.pi) :=
    fun φ => congrArg Complex.re (periodic_evalMode 0 f x φ)
  have hDer φ := hasDerivAt_evalMode_angular_re (f := f) (sourceDensity_measurable s _) h₁ φ x
  have hCompat φ := carrierReachedMean_angular_compatibility s n hs Q φ x a u j v₀ hComp
  have hBound := abs_sub_carrierPhaseMean_le_of_longitudinal
    (by positivity : 0 < 2 * Real.pi) hQ.ne' hG hX hper hDer hCompat hRate
    (fun φ => (abs_sub _ _).trans (add_le_add (hOrd φ) (hTail φ))) θ
  simpa only [reachedConfigurationReadout, f, abs_of_pos hQ, add_assoc] using hBound

end QG.Scalar.Geometry.AuxiliaryPrice
