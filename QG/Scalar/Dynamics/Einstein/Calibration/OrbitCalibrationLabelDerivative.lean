import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLabelTopology
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationControlDerivative

/-! Differentiation in the physical label norms at the actual energy
representatives. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private orbit_control_rep_sub from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationControlDerivative

set_option autoImplicit false

private theorem orbit_label_derivative_of_weight {W : Space3 → ℝ} (hW : Measurable W)
    {y g : ℝ → Amp} {s : ℝ} (hy : ∀ t, Amplitude (y t)) (hg : ∀ t, Amplitude (g t))
    (hY : ∀ t, Amplitude (weightAmp W (y t))) (hG : ∀ t, Amplitude (weightAmp W (g t)))
    (hCont : ContinuousAt (fun t => ampLp (weightAmp W (g t))) s)
    (hDeriv : ∀ᶠ u in 𝓝 s, HasDerivAt (fun t => orbitPoint (hy t)) (orbitPoint (hg u)) u) :
    HasDerivAt (fun t => ampLp (weightAmp W (y t))) (ampLp (weightAmp W (g s))) s := by
  have hWeighted {a b : Amp} (h : a =ᵐ[volume] b) :
      weightAmp W a =ᵐ[volume] weightAmp W b :=
    h.mono fun p hp => congrArg (fun v => (W p : ℂ) • v) hp
  have hPoint {a : Amp} (ha : Amplitude a) (hw : Amplitude (weightAmp W a)) :
      Amplitude (weightAmp W (frameRep (orbitPoint ha))) ∧
        ampLp (weightAmp W (frameRep (orbitPoint ha))) = ampLp (weightAmp W a) := by
    have he := hWeighted (orbit_point_rep ha)
    have hv := amplitude_of_ae_eq hw he.symm
    exact ⟨hv, ampLp_congr hv hw he⟩
  have hLimit := (ampLp_tendsto hG (hG s)).mp hCont
  have hControl (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in 𝓝 s, OrbitControl W (orbitPoint (hg u) - orbitPoint (hg s)) ε := by
    filter_upwards [hLimit.eventually_lt_const hε] with u hu
    have he : weightAmp W (frameRep (↑(orbitPoint (hg u) - orbitPoint (hg s)) : RealFrameAmbient))
        =ᵐ[volume] weightAmp W (g u - g s) :=
      hWeighted ((orbit_control_rep_sub (orbitPoint (hg u)) (orbitPoint (hg s))).trans
        ((orbit_point_rep (hg u)).sub (orbit_point_rep (hg s))))
    have hw : Amplitude (weightAmp W (g u - g s)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hG u) (hG s)
    apply (orbit_control_iff hW _ hε.le).mpr
    refine ⟨amplitude_of_ae_eq hw he.symm, ?_⟩
    rw [normAmp_ae_eq he, weightAmp_sub]
    exact hu.le
  have h := orbit_control_weighted_deriv hW hDeriv hControl
    (fun t => (hPoint (hy t) (hY t)).1) (hPoint (hg s) (hG s)).1
  have hPath : (fun t => ampLp (weightAmp W (frameRep (orbitPoint (hy t))))) =
      (fun t => ampLp (weightAmp W (y t))) :=
    funext fun t => (hPoint (hy t) (hY t)).2
  rw [hPath, (hPoint (hg s) (hG s)).2] at h
  exact h

/-- Moment continuity of the derivative gives both label derivatives
at the chosen time on the original amplitude representatives. -/
theorem orbit_label_derivative (c : Constants) (m : ℕ) {y g : ℝ → Amp} {s : ℝ}
    (hy : ∀ t, Amplitude (y t)) (hg : ∀ t, Amplitude (g t))
    (hyMoments : ∀ t, X m (y t) ∧ Amplitude (weightAmp orbitInfraWeight (y t)))
    (hgMoments : ∀ t, X m (g t) ∧ Amplitude (weightAmp orbitInfraWeight (g t)))
    (hOrder : Tendsto (fun t => xNorm m (g t - g s)) (𝓝 s) (𝓝 0))
    (hInfra : Tendsto (fun t => normAmp (weightAmp orbitInfraWeight (g t - g s))) (𝓝 s) (𝓝 0))
    (hDeriv : ∀ᶠ u in 𝓝 s, HasDerivAt (fun t => orbitPoint (hy t)) (orbitPoint (hg u)) u) :
    HasDerivAt (fun t => ampLp (toAmp c (y t))) (ampLp (toAmp c (g s))) s ∧
      HasDerivAt (fun t => ampLp (weightAmp (labelWeight m) (toAmp c (y t))))
        (ampLp (weightAmp (labelWeight m) (toAmp c (g s)))) s := by
  let a (p : Space3) := (Real.sqrt (c.hbar * ‖p‖))⁻¹
  let b (p : Space3) := labelWeight m p * a p
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := (LabelBounds.measurable_labelWeight m).mul ha
  have hA (x : Amp) : weightAmp a x = toAmp c x := rfl
  have hB (x : Amp) : weightAmp b x = weightAmp (labelWeight m) (toAmp c x) := by
    funext p
    simp only [b, a, weightAmp, toAmp, weightedAmp, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  have hyValid (t : ℝ) := orbit_label_moments_of_energy c m (hyMoments t).1 (hyMoments t).2
  have hgValid (t : ℝ) := orbit_label_moments_of_energy c m (hgMoments t).1 (hgMoments t).2
  obtain ⟨hCont, hWeightedCont⟩ := orbit_label_continuousAt c m hgMoments hOrder hInfra
  constructor
  · simpa only [hA] using orbit_label_derivative_of_weight ha hy hg
      (fun t => (hA (y t)).symm ▸ (hyValid t).1) (fun t => (hA (g t)).symm ▸ (hgValid t).1)
      (by simpa only [hA] using hCont) hDeriv
  · simpa only [hB] using orbit_label_derivative_of_weight hb hy hg
      (fun t => (hB (y t)).symm ▸ (hyValid t).2.1) (fun t => (hB (g t)).symm ▸ (hgValid t).2.1)
      (by simpa only [hB] using hWeightedCont) hDeriv

end QG.Scalar.Dynamics.Einstein
