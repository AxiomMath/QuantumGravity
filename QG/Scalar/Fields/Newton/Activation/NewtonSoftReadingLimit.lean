import QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings

/-! Limits of the six soft readings along converging energy amplitudes. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false

private theorem ampLp_weighted_intensity (g : Amp) (hg : Amplitude g) (w : Space3 → ℝ) :
    (∫ k, ‖ampLp g k‖ ^ 2 * w k) = ∫ k, w k * ScalarModel.sq g k := by
  apply integral_congr_ae
  filter_upwards [frameRep_ampLp hg] with k hk
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Component => ℂ)]
  change (∑ d, ‖frameRep (ampLp g) k d‖ ^ 2) * w k = _
  rw [hk, mul_comm]
  rfl

/-- For converging energy amplitudes and a positive limiting ratio, the
six readings converge to the energy and direction moments of the limit. -/
theorem newton_soft_reading_limit (c : Constants) (F : Profiles)
    {j : ℕ → ℕ} {L r : ℕ → ℝ} {s : ℝ} (hj : Tendsto j atTop atTop)
    (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n) (hs : 0 < s)
    (h : Tendsto (fun n => L n / r n) atTop (𝓝 s)) (ζ : ℕ → ℝ → ℝ)
    {f : ℕ → Amp} {y : Amp} (hE : ∀ n, Amplitude (toEnergy c (f n))) (hy : Amplitude y)
    (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0)) (i : Fin 6) :
    Tendsto (fun n => newtonReading (f n) (L n) (r n)
      (newtonActivationLeg c F (j n) (r n) (ζ n) i.succ)) atTop
      (𝓝 (s / c.mass * ∫ k,
        ![1, 1, 1, unitDirection k 0, unitDirection k 1, unitDirection k 2] i * ScalarModel.sq y k)) := by
  let d (n : ℕ) (k : Space3) :=
    newtonSoftWeights F (j n) ((L n / r n)⁻¹ * (c.length * ‖k‖)) k i
  let D (k : Space3) := ![1, 1, 1, unitDirection k 0, unitDirection k 1, unitDirection k 2] i
  have hMeas (n : ℕ) : AEStronglyMeasurable (d n) volume :=
    (newton_soft_weights_measurable_bound c F (j n) (L n / r n) i).1.aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ k ∂(volume : Measure Space3), |d n k| ≤ 1 :=
    ae_of_all _ (newton_soft_weights_measurable_bound c F (j n) (L n / r n) i).2
  have hLim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => d n k) atTop (𝓝 (D k)) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    exact tendsto_const_nhds.congr' ((newton_soft_weights_eventually c F hj hs h hk i).mono
      fun _ hn => hn.symm)
  have hI := newton_weighted_intensity_limit (fun n => ampLp (toEnergy c (f n))) (ampLp y) d
    ((ampLp_tendsto hE hy).mpr hY) (Eventually.of_forall hMeas) (Eventually.of_forall hBound) hLim
  rw [ampLp_weighted_intensity y hy D] at hI
  have hEnergyInt : Tendsto (fun n => ∫ k, d n k * ScalarModel.sq (toEnergy c (f n)) k) atTop
      (𝓝 (∫ k, D k * ScalarModel.sq y k)) :=
    hI.congr fun n => ampLp_weighted_intensity (toEnergy c (f n)) (hE n) (d n)
  refine ((h.div_const c.mass).mul hEnergyInt).congr fun n => ?_
  exact (newton_soft_readings c F (j n) (hL n) (hr n) (ζ n) (f n) i).symm

end QG.Scalar.Fields
