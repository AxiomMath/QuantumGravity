import QG.Scalar.Fields.Newton.Readings.HighArcAt
import QG.Scalar.Geometry.Flow.CutLimit

/-! Smooth ordinary amplitudes and the physical velocity of the signed arc. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Geometry (x_smul)
open QG.Scalar.Geometry.Dirichlet (vectorField_amplitude_bound)
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- Every fixed polynomial norm is controlled by the corresponding
ordinary label weight. -/
theorem broad_arc_smooth {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) : SmoothEnergy f := by
  intro m
  let w (k : Space3) := bracket k ^ m
  have hMeas : Measurable w := by unfold w bracket; fun_prop
  have hDom (k : Space3) : |w k| ≤ 1 * |labelWeight m k| := by
    have hNonneg : 0 ≤ bracket k := Real.sqrt_nonneg _
    have hBracket : bracket k ≤ 1 + ‖k‖ := by
      unfold bracket
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
    dsimp only [w]
    rw [abs_of_nonneg (pow_nonneg hNonneg m), one_mul,
      abs_of_nonneg (labelWeight_nonneg m k), labelWeight]
    exact (pow_le_pow_left₀ hNonneg hBracket m).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hWeight : xWeight m f = weightAmp w f := by
    funext k
    exact (Complex.coe_smul (w k) (f k)).symm
  rw [X, hWeight]
  exact (weightAmp_budget hf hMeas (hw m) zero_le_one hDom).1

/-- Removing the positive dilation factor from the signed arc gives the
ordinary derivative with its free rotation and signed interaction term. -/
theorem broad_arc_velocity {c : Constants} {l q : ℝ} {y : ℝ → Amp} {a : Amp → ℝ} {D : Amp}
    {B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))} {K : ℝ}
    (hl : 0 < l) (hy : SmoothEnergy (y q)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y s))))
    (hD : NewtonJetLine completedSectors (toAmp c (y q)) a D B K) (hd : HighArcAt c l y a q D) :
    SmoothEnergy (toAmp c (y q)) ∧ SmoothEnergy ((-1/c.hbar) • D) ∧
      HasDerivAt (fun s => ampLp (toAmp c (y s)))
        (ampLp (vectorField (toAmp c (y q)) + (-1/c.hbar) • D)) q := by
  have hSmooth := broad_arc_smooth (hf q) (hw q)
  have hDSmooth := broad_arc_smooth hD.valid hD.weighted
  let v := vectorField (toAmp c (y q)) + (-1/c.hbar) • D
  have hv : Amplitude v := amplitude_add (vectorField_amplitude_bound (hSmooth 2)).1
    (line_valid hD.valid (-1/c.hbar))
  have hVelocity : highVelocity c l (y q) D = l • v := by
    funext k i
    simp only [highVelocity, v, vectorField, weightAmp, Pi.smul_apply, Pi.add_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
    ring
  have hLabel (s : ℝ) : ampLp (broadLabel c l y s) = l • ampLp (toAmp c (y s)) :=
    ampLp_real_smul (hf s) l
  have hDeriv : HasDerivAt (fun s => ampLp (broadLabel c l y s))
      (ampLp (highVelocity c l (y q) D)) q := (hd.labels hy hf (fun s => hw s 1) hD).1
  simp only [hLabel, hVelocity, ampLp_real_smul hv] at hDeriv
  refine ⟨hSmooth, fun m => x_smul (-1/c.hbar) (hDSmooth m), ?_⟩
  have hUnscale := hDeriv.const_smul l⁻¹
  change HasDerivAt (fun s => l⁻¹ • (l • ampLp (toAmp c (y s)))) (l⁻¹ • (l • ampLp v)) q at hUnscale
  change HasDerivAt (fun s => ampLp (toAmp c (y s))) (ampLp v) q
  simpa only [inv_smul_smul₀ hl.ne'] using hUnscale

end QG.Scalar.Dynamics.Radiation
