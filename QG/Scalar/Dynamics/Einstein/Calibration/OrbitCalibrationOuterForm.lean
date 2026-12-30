import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter
import QG.Scalar.Fields.Operators.LabelDual

/-! Real bilinearity and the summed bound for the annular exterior pairing. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private calibrationInverseFourier_congr from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledFourier
open private outer_taper_valid outer_input_integrable from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {j : ℕ}

private theorem orbit_outer_fourier_congr (t : Index j) {z w : Amp} (h : z =ᵐ[volume] w)
    (a : Component) (b : Space3) : orbitOuterFourier t z a b = orbitOuterFourier t w a b := by
  unfold orbitOuterFourier
  apply calibrationInverseFourier_congr _ b
  filter_upwards [h] with k hk
  simp only [weightAmp, hk]

theorem orbit_outer_pair_congr (t : Index j) {z z' w w' : Amp}
    (hz : z =ᵐ[volume] z') (hw : w =ᵐ[volume] w') (b : Space3) :
    orbitOuterPair t z w b = orbitOuterPair t z' w' b := by
  simp only [orbitOuterPair, orbit_outer_fourier_congr t hz, orbit_outer_fourier_congr t hw]

private theorem orbit_outer_fourier_add (t : Index j) {z w : Amp} (hz : Amplitude z)
    (hw : Amplitude w) (a : Component) (b : Space3) :
    orbitOuterFourier t (z + w) a b = orbitOuterFourier t z a b + orbitOuterFourier t w a b := by
  let phase (k : Space3) := cis (-⟪k, -b⟫_ℝ)
  have hPhase : AEStronglyMeasurable phase volume := by
    have h : Continuous phase := by unfold phase cis; fun_prop
    exact h.aestronglyMeasurable
  have hIntegrable (v : Amp) (hv : Amplitude v) :
      Integrable (fun k => phase k * weightAmp (pairTaper t) v k a) := by
    have hInput := outer_input_integrable t (outer_taper_valid t hv) a
    refine hInput.norm.mono' (hPhase.mul hInput.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [norm_mul, show ‖phase k‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  have hAdd (k : Space3) :
      phase k * weightAmp (pairTaper t) (z + w) k a =
        phase k * weightAmp (pairTaper t) z k a + phase k * weightAmp (pairTaper t) w k a := by
    simp [weightAmp, Pi.smul_apply, smul_eq_mul, mul_add]
  change (fourierNormalization : ℂ) * (∫ k, phase k * weightAmp (pairTaper t) (z + w) k a) =
    (fourierNormalization : ℂ) * (∫ k, phase k * weightAmp (pairTaper t) z k a) +
    (fourierNormalization : ℂ) * (∫ k, phase k * weightAmp (pairTaper t) w k a)
  simp_rw [hAdd]
  rw [integral_add (hIntegrable z hz) (hIntegrable w hw), mul_add]

private theorem orbit_outer_fourier_smul (t : Index j) (r : ℝ) (z : Amp)
    (a : Component) (b : Space3) :
    orbitOuterFourier t (r • z) a b = r • orbitOuterFourier t z a b := by
  have hScale (k : Space3) :
      cis (-⟪k, -b⟫_ℝ) * weightAmp (pairTaper t) (r • z) k a =
        (r : ℂ) * (cis (-⟪k, -b⟫_ℝ) * weightAmp (pairTaper t) z k a) := by
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  simp only [orbitOuterFourier, responseCalibrationInstalledInverseFourier, regularRemovedFourier,
    hScale, integral_const_mul, Complex.real_smul]
  rw [mul_left_comm]

private def orbitOuterComponent (t : Index j) (b : Space3) (a : Component) : screenSpace →ₗ[ℝ] ℂ where
  toFun v := orbitOuterFourier t (frameRep v) a b
  map_add' v w := by
    change orbitOuterFourier t (frameRep (v + w : screenSpace)) a b =
      orbitOuterFourier t (frameRep v) a b + orbitOuterFourier t (frameRep w) a b
    rw [Submodule.coe_add, orbit_outer_fourier_congr t (frameRep_add (v : RealFrameAmbient) w),
      orbit_outer_fourier_add t (screen_valid v) (screen_valid w)]
  map_smul' r v := by
    change orbitOuterFourier t (frameRep (r • v : screenSpace)) a b =
      r • orbitOuterFourier t (frameRep v) a b
    have hRep : frameRep (r • (v : RealFrameAmbient)) =ᵐ[volume] r • frameRep v := by
      filter_upwards [Lp.coeFn_smul r (v : RealFrameAmbient)] with k hk
      exact congrArg WithLp.ofLp hk
    rw [Submodule.coe_smul, orbit_outer_fourier_congr t hRep, orbit_outer_fourier_smul]

private theorem outer_re_smul_left (r : ℝ) (x y : ℂ) :
    (conj (r • x) * y).re = r * (conj x * y).re := by
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
  simp [Complex.mul_re]

private theorem outer_re_smul_right (r : ℝ) (x y : ℂ) :
    (conj x * (r • y)).re = r * (conj x * y).re := by
  rw [Complex.real_smul, mul_left_comm]
  simp [Complex.mul_re]

/-- The pointwise exterior pairing on the real space of screen amplitudes. -/
def orbitOuterForm (t : Index j) (b : Space3) : screenSpace →ₗ[ℝ] screenSpace →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => ∑ a, (conj (orbitOuterComponent t b a v) * orbitOuterComponent t b a w).re
      map_add' := by
        intro w₁ w₂
        simp only [map_add, mul_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := by
        intro r w
        simp only [map_smul, RingHom.id_apply, outer_re_smul_right, smul_eq_mul, Finset.mul_sum] }
  map_add' v₁ v₂ := by
    ext w
    change (∑ a, (conj (orbitOuterComponent t b a (v₁ + v₂)) * orbitOuterComponent t b a w).re) =
      (∑ a, (conj (orbitOuterComponent t b a v₁) * orbitOuterComponent t b a w).re) +
      ∑ a, (conj (orbitOuterComponent t b a v₂) * orbitOuterComponent t b a w).re
    simp only [map_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
  map_smul' r v := by
    ext w
    change (∑ a, (conj (orbitOuterComponent t b a (r • v)) * orbitOuterComponent t b a w).re) =
      r * ∑ a, (conj (orbitOuterComponent t b a v) * orbitOuterComponent t b a w).re
    simp only [map_smul, outer_re_smul_left, Finset.mul_sum]

theorem orbit_outer_form_apply (t : Index j) (b : Space3) (v w : screenSpace) :
    orbitOuterForm t b v w = orbitOuterPair t (frameRep v) (frameRep w) b := rfl

theorem orbit_outer_pair_sum_bound {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    Integrable (fun b => ∑ t : Index j, orbitOuterPair t z w b) ∧
      (∫ b, |∑ t : Index j, orbitOuterPair t z w b|) ≤
        ∑ t : Index j, normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) w) := by
  have hIntegral (t : Index j) := (orbit_outer_pair_bound t hz hw).1
  have hSum : Integrable (fun b => ∑ t : Index j, orbitOuterPair t z w b) :=
    integrable_finsetSum _ fun t _ => hIntegral t
  refine ⟨hSum, ?_⟩
  calc
    _ ≤ ∫ b, ∑ t : Index j, |orbitOuterPair t z w b| :=
      integral_mono_ae hSum.abs (integrable_finsetSum _ fun t _ => (hIntegral t).abs)
        (ae_of_all _ fun b => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ t : Index j, ∫ b, |orbitOuterPair t z w b| :=
      integral_finsetSum _ fun t _ => (hIntegral t).abs
    _ ≤ _ := Finset.sum_le_sum fun t _ => (orbit_outer_pair_bound t hz hw).2

end QG.Scalar.Dynamics.Einstein
