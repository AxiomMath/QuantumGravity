import QG.Scalar.BlackHoles.Records.OpticalTransport.PositivePulse
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The comparison column for a positive pulse in the interaction picture. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Spectral
open QG.Canonical.AppliedControls

variable {H : Hilbert}

/-- The evolving column uses the integrated mass of the same pulse envelope. -/
def positivePulseOrbit (U : Unitary H H) (a : ℝ) (φ : ℝ → ℝ) (v : H.E) (t : ℝ) :
    H.E := (positiveUnitaryLog U).bounded (forward 1 (∫ q in a..t, φ q)) v

theorem positivePulseOrbit_start (U : Unitary H H) (a : ℝ) (φ : ℝ → ℝ) (v : H.E) :
    positivePulseOrbit U a φ v a = v := by
  unfold positivePulseOrbit
  rw [intervalIntegral.integral_same, show forward 1 0 = 1 by ext; simp [forward], boundedOne]

theorem positivePulseOrbit_end (U : Unitary H H) {a b : ℝ} (φ : ℝ → ℝ)
    (hφ : smoothDensity φ a b) (v : H.E) :
    positivePulseOrbit U a φ v b = U v := by
  have hs := (subset_tsupport φ).trans (hφ.2.2.2.trans Ioo_subset_Ioc_self)
  unfold positivePulseOrbit
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs, hφ.2.2.1,
    positiveUnitaryLog_applied]
  rfl

/-- The partial pulse is the exact isolated comparison on the full Hilbert
space. Its derivative uses the installed positive generator. -/
theorem positivePulseOrbit_hasDerivAt (U : Unitary H H) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (v : H.E) (t : ℝ) :
    HasDerivAt (positivePulseOrbit U a φ v)
      ((-Complex.I) • ((positivePulse U hab φ hφ).op t (positivePulseOrbit U a φ v t))) t := by
  let S := positiveUnitaryLog U
  let L := logValue S
  let s := ∫ q in a..t, φ q
  let w := S.bounded (forward 1 s) v
  have hc : Continuous φ := (hφ.1 0).continuous
  have hs := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg := positiveUnitaryLog_graph U v
  have he : S.bounded (forward 1 s) (L v) = L w :=
    graphUnique (Spectral.boundedPreserves freqMeas (forwardBB 1 s) hg)
      (positiveUnitaryLog_graph U w)
  have hd := (spectral_forward_hasDerivAt S hg s).scomp t hs
  change HasDerivAt (positivePulseOrbit U a φ v) ((-Complex.I) • (φ t • L w)) t
  change HasDerivAt (positivePulseOrbit U a φ v)
    (φ t • ((-Complex.I) • S.bounded (forward 1 s) (L v))) t at hd
  rwa [he, smul_comm (φ t) (-Complex.I)] at hd

private theorem movingUnitary_hasDerivAt (W : ℝ → Unitary H H)
    (hW : Continuous (fun p : ℝ × H.E => W p.1 p.2))
    {u : ℝ → H.E} {t : ℝ} {v w : H.E}
    (hu : HasDerivAt u v t) (hw : HasDerivAt (fun q => W q (u t)) w t) :
    HasDerivAt (fun q => W q (u q)) (w + W t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hu hw ⊢
  have ht : Tendsto (fun q : ℝ => t + q) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hc : Continuous (fun q : ℝ => t + q) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hm := (hW.tendsto (t, v)).comp (ht.prodMk_nhds hu)
  have he (q : ℝ) : q⁻¹ • (W (t + q) (u (t + q)) - W t (u t)) =
      q⁻¹ • (W (t + q) (u t) - W t (u t)) +
        W (t + q) (q⁻¹ • (u (t + q) - u t)) := by
    simp only [← Complex.coe_smul, map_smul, map_sub, smul_sub]
    abel
  simp_rw [he]
  exact hw.add hm

/-- The moving partial pulse includes the derivative of the physical frame
on the current column. Its remaining derivative is exactly the placed
positive control on that same column. -/
theorem placedPositivePulseOrbit_hasDerivAt (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (v : H.E)
    {t : ℝ} {k : H.E}
    (hW : Continuous (fun p : ℝ × H.E => W p.1 p.2))
    (hk : HasDerivAt (fun q => W q (positivePulseOrbit U a φ v t)) k t) :
    HasDerivAt (fun q => W q (positivePulseOrbit U a φ v q))
      (k + (-Complex.I) • (placedPositivePulse U W hab φ hφ).op t
        (W t (positivePulseOrbit U a φ v t))) t := by
  have hd := movingUnitary_hasDerivAt W hW (positivePulseOrbit_hasDerivAt U hab φ hφ v t) hk
  simp only [map_smul] at hd
  convert hd using 2
  rw [placedPositivePulse_op]
  rw [show (unitaryOp (W t)).adjoint = unitaryOp (W t).symm from (W t).adjoint_eq_symm]
  let w := positivePulseOrbit U a φ v t
  change (-Complex.I) • (φ t • W t (logValue (positiveUnitaryLog U) ((W t).symm (W t w)))) =
    (-Complex.I) • W t (φ t • logValue (positiveUnitaryLog U) w)
  simp only [(W t).symm_apply_apply, ← Complex.coe_smul, map_smul]

end QG.Scalar.Records
