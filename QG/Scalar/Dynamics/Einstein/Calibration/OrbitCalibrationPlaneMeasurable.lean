import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCut

/-! Position measurability of the actual real assigned cubic. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open Boson.TensorTests (screenCoordinate measurable_screenCoordinate)
open private planeLocalWave plane_local_wave_valid plane_local_wave_congr from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneForm
open private cubic_value_congr_on_annuli from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCut
open private responseCalibrationChi_measurable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private responseCalibrationAnnularCubic_measurable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveBound
open private measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option maxHeartbeats 300000

private theorem measurable_plane_integral {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (ν : Measure V) [SFinite ν] {F : U × V → ℂ} (hF : Measurable F) :
    Measurable (fun p : U => ∫ k : V, F (p, k) ∂ν) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem plane_local_wave_measurable {j : ℕ} (t : Index j) (ℓ : ℝ) {z : Amp}
    (hz : ∀ d, Measurable (fun k => z k d)) (a : Component) :
    Measurable (fun q : Space3 × Space3 => planeLocalWave t ℓ z q.1 q.2 a) := by
  let χ := responseCalibrationChi (radius t)
  have hχ : Measurable χ := responseCalibrationChi_measurable (radius t)
  have hχc : Measurable (fun k => (χ k : ℂ)) := Complex.continuous_ofReal.measurable.comp hχ
  have hCenter : Continuous (fun q : (Space3 × Space3) × Space3 => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hDiff : Continuous (fun q : (Space3 × Space3) × Space3 => q.2 - q.1.2) :=
    continuous_snd.sub (continuous_snd.comp continuous_fst)
  have hPhase : Measurable (fun q : (Space3 × Space3) × Space3 => cis ⟪q.1.1,q.2 - q.1.2⟫_ℝ) :=
    measurable_cis_delay ((hCenter.inner (𝕜 := ℝ) hDiff).measurable)
  have hOuter : Measurable (Prod.fst : (Space3 × Space3) × Space3 → Space3 × Space3) := measurable_fst
  have hInput : Measurable (Prod.snd : (Space3 × Space3) × Space3 → Space3) := measurable_snd
  have hOutput : Measurable (fun q : (Space3 × Space3) × Space3 => q.1.2) :=
    (measurable_snd : Measurable (Prod.snd : Space3 × Space3 → Space3)).comp hOuter
  have hMomenta : Measurable (fun q : (Space3 × Space3) × Space3 => (q.1.2, q.2)) :=
    hOutput.prodMk hInput
  let K (r : Space3 × Space3) := trialWindowKernel (patch ℓ) 0 r.1 r.2
  have hK₀ : Measurable K := trialWindowKernel_measurable (g := patch ℓ) (patch_measurable ℓ) 0
  have hAtZero : Measurable (fun q : (Space3 × Space3) × Space3 =>
      trialWindowKernel (patch ℓ) 0 q.1.2 q.2) :=
    Measurable.comp (g := K) (f := fun q : (Space3 × Space3) × Space3 => (q.1.2, q.2))
      hK₀ hMomenta
  have hKernel : Measurable (fun q : (Space3 × Space3) × Space3 =>
      trialWindowKernel (patch ℓ) q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (Space3 × Space3) × Space3 => trialWindowKernel (patch ℓ) q.1.1 q.1.2 q.2) =
        (fun q => cis ⟪q.1.1,q.2 - q.1.2⟫_ℝ * trialWindowKernel (patch ℓ) 0 q.1.2 q.2) from
      funext fun q => trialWindowKernel_translate (patch ℓ) q.1.1 q.1.2 q.2]
    exact hPhase.mul hAtZero
  let T (d : Component) (q : Space3 × Space3) :=
    (χ q.2 : ℂ) * screenCoordinate d q.2 a *
      ∫ k, trialWindowKernel (patch ℓ) q.1 q.2 k * ((χ k : ℂ) * z k d)
  change Measurable (fun q => ∑ d, T d q)
  refine Finset.measurable_sum (f := T) _ fun d _ => ?_
  let F (q : (Space3 × Space3) × Space3) :=
    trialWindowKernel (patch ℓ) q.1.1 q.1.2 q.2 * ((χ q.2 : ℂ) * z q.2 d)
  have hF : Measurable F := hKernel.mul ((hχc.mul (hz d)).comp measurable_snd)
  have hInt : Measurable (fun q : Space3 × Space3 => ∫ k : Space3, F (q, k)) :=
    measurable_plane_integral volume hF
  exact ((hχc.comp measurable_snd).mul ((measurable_screenCoordinate d a).comp measurable_snd)).mul hInt

private theorem plane_shift_wave_measurable {j : ℕ} (t : Index j) (ℓ : ℝ) {z : Amp}
    (hz : ∀ d, Measurable (fun k => z k d)) (a : Component) :
    Measurable (fun q : Space3 × Space3 => shiftAmp (planeLocalWave t ℓ z q.1) q.2 a) := by
  have hW := plane_local_wave_measurable t ℓ hz a
  have hRotate : Measurable (fun q : Space3 × Space3 => rotateScalar (planeLocalWave t ℓ z q.1) q.2 a) := by
    by_cases ha : a = sc
    · have hI : Measurable (fun q : Space3 × Space3 =>
          Complex.I * planeLocalWave t ℓ z q.1 q.2 a) := measurable_const.mul hW
      simpa [rotateScalar, signAmp, undoScalar, ha] using hI
    · simpa [rotateScalar, signAmp, undoScalar, ha] using hW
  have hNeg := hRotate.comp (measurable_fst.prodMk measurable_snd.neg)
  simp only [shiftAmp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, realMate]
  exact measurable_const.mul (hRotate.sub (Complex.continuous_conj.measurable.comp hNeg))

private theorem plane_cubic_shift_measurable {j : ℕ} (c : Constants) (s : Fin 3 → Index j) (ℓ : ℝ)
    (z : Fin 3 → Amp) (hz : ∀ t d, Measurable (fun k => z t k d)) :
    Measurable (fun p : Space3 =>
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
        (shiftAmp (planeLocalWave (s 0) ℓ (z 0) p))
        (shiftAmp (planeLocalWave (s 1) ℓ (z 1) p))
        (shiftAmp (planeLocalWave (s 2) ℓ (z 2) p))) := by
  have hPlane : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.neg.sub measurable_snd
  let F (a : Spins 3) (q : Space3 × (Space3 × Space3)) := spinTriple (a 0) (a 1) (a 2)
    (fun k => responseCalibrationAnnularCubic c j (dyadicCut 0).rho step (radius ∘ s) k a)
    (shiftAmp (planeLocalWave (s 0) ℓ (z 0) q.1))
    (shiftAmp (planeLocalWave (s 1) ℓ (z 1) q.1))
    (shiftAmp (planeLocalWave (s 2) ℓ (z 2) q.1)) q.2
  let T (a : Spins 3) (p : Space3) := ∫ q : Space3 × Space3, F a (p, q)
  change Measurable (fun p => ∑ a, T a p)
  refine Finset.measurable_sum (f := T) _ fun a _ => ?_
  have hK : Measurable (fun q : Space3 × (Space3 × Space3) =>
      responseCalibrationAnnularCubic c j (dyadicCut 0).rho step (radius ∘ s) (planeTriple q.2) a) :=
    (responseCalibrationAnnularCubic_measurable c j ((dyadicCut 0).smooth 0).1.continuous.measurable
      (step_smooth 0).continuous.measurable (radius ∘ s) a).comp (hPlane.comp measurable_snd)
  have hCenter : Measurable (Prod.fst : Space3 × (Space3 × Space3) → Space3) := measurable_fst
  have hPair : Measurable (Prod.snd : Space3 × (Space3 × Space3) → Space3 × Space3) := measurable_snd
  have hLeft : Measurable (fun q : Space3 × (Space3 × Space3) => q.2.1) :=
    (measurable_fst : Measurable (Prod.fst : Space3 × Space3 → Space3)).comp hPair
  have hRight : Measurable (fun q : Space3 × (Space3 × Space3) => q.2.2) :=
    (measurable_snd : Measurable (Prod.snd : Space3 × Space3 → Space3)).comp hPair
  let W₀ (q : Space3 × Space3) := shiftAmp (planeLocalWave (s 0) ℓ (z 0) q.1) q.2 (a 0)
  have hBase₀ : Measurable W₀ := plane_shift_wave_measurable (s 0) ℓ (z := z 0) (hz 0) (a 0)
  have hW₀ : Measurable (fun q : Space3 × (Space3 × Space3) =>
      shiftAmp (planeLocalWave (s 0) ℓ (z 0) q.1) q.2.1 (a 0)) :=
    Measurable.comp (g := W₀) (f := fun q : Space3 × (Space3 × Space3) => (q.1, q.2.1))
      hBase₀ (hCenter.prodMk hLeft)
  let W₁ (q : Space3 × Space3) := shiftAmp (planeLocalWave (s 1) ℓ (z 1) q.1) q.2 (a 1)
  have hBase₁ : Measurable W₁ := plane_shift_wave_measurable (s 1) ℓ (z := z 1) (hz 1) (a 1)
  have hW₁ : Measurable (fun q : Space3 × (Space3 × Space3) =>
      shiftAmp (planeLocalWave (s 1) ℓ (z 1) q.1) q.2.2 (a 1)) :=
    Measurable.comp (g := W₁) (f := fun q : Space3 × (Space3 × Space3) => (q.1, q.2.2))
      hBase₁ (hCenter.prodMk hRight)
  let W₂ (q : Space3 × Space3) := shiftAmp (planeLocalWave (s 2) ℓ (z 2) q.1) q.2 (a 2)
  have hBase₂ : Measurable W₂ := plane_shift_wave_measurable (s 2) ℓ (z := z 2) (hz 2) (a 2)
  have hW₂ : Measurable (fun q : Space3 × (Space3 × Space3) =>
      shiftAmp (planeLocalWave (s 2) ℓ (z 2) q.1) (-q.2.1 - q.2.2) (a 2)) :=
    Measurable.comp (g := W₂) (f := fun q : Space3 × (Space3 × Space3) => (q.1, -q.2.1 - q.2.2))
      hBase₂ (hCenter.prodMk (hLeft.neg.sub hRight))
  have hF : Measurable (F a) := ((hK.mul hW₀).mul hW₁).mul hW₂
  exact measurable_plane_integral volume hF

/-- The real assigned cubic of arbitrary valid localized inputs is
measurable in the common center. -/
theorem orbit_plane_form_measurable {j : ℕ} (c : Constants) (s : Fin 3 → Index j) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (z : Fin 3 → Amp) (hz : ∀ t, Amplitude (z t)) :
    Measurable (fun p => (((assignedMask s).term c).form
      (fun t => coordinates 0 (planeLocalWave (s t) ℓ (z t) p))).re) := by
  let Z (t : Fin 3) : Amp := frameRep (ampLp (z t))
  have hZ (t : Fin 3) : z t =ᵐ[volume] Z t := (frameRep_ampLp (hz t)).symm
  have hZm (t : Fin 3) (d : Component) : Measurable (fun k => Z t k d) :=
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) d).measurable.comp
      (Lp.stronglyMeasurable (ampLp (z t))).measurable
  let V (p : Space3) (t : Fin 3) := planeLocalWave (s t) ℓ (Z t) p
  have hV (p : Space3) (t : Fin 3) : Amplitude (V p t) := by
    change Amplitude (planeLocalWave (s t) ℓ (Z t) p)
    rw [← plane_local_wave_congr (s t) ℓ (hZ t) p]
    exact plane_local_wave_valid (s t) hℓ (hz t) p
  let C (p : Space3) := responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
    (shiftAmp (V p 0)) (shiftAmp (V p 1)) (shiftAmp (V p 2))
  have hCm : Measurable C := plane_cubic_shift_measurable c s ℓ Z hZm
  have hEq (p : Space3) :
      (((assignedMask s).term c).form (fun t => coordinates 0 (planeLocalWave (s t) ℓ (z t) p))).re =
        1 / (2 * Real.sqrt 2) * (C p).re := by
    rw [orbit_plane_form_congr_ae c s ℓ hZ p]
    have h := assignedMask_term s c (V p) (hV p)
    rw [cubic_value_congr_on_annuli s c (fun t => frameRep (shift (V p t))) (fun t => shiftAmp (V p t))
      (fun t => (shift_rep (hV p t)).mono fun _ hk _ => hk)] at h
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  rw [funext hEq]
  exact measurable_const.mul (Complex.continuous_re.measurable.comp hCm)

/-- The real trilinear form is measurable in the common localization centre
for every fixed triple of screen inputs. -/
theorem orbitPlaneForm_measurable {j : ℕ} (c : Constants) (s : Fin 3 → Index j) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (z : Fin 3 → ↥screenSpace) :
    Measurable (fun p : Space3 => orbitPlaneForm c s hℓ p z) := by
  simpa only [orbit_plane_form_apply] using
    orbit_plane_form_measurable c s hℓ (fun t => frameRep (z t)) (fun t => screen_valid (z t))

end QG.Scalar.Dynamics.Einstein
