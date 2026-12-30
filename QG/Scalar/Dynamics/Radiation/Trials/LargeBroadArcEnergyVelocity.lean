import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcAt

/-! The physical energy velocity of the signed arc in the order-zero coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm coordinates_smul x_add x_smul)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub vectorField_amplitude_bound xNorm_zero_eq_normAmp x_sub)
open QG.Scalar.Laboratory (newton_label_derivative newton_label_lower_amplitudes newtonSignedLabel)

open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private X_zero_iff toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

theorem broad_arc_energy_velocity {c : Constants} {l q : ℝ} {y : ℝ → Amp} {a : Amp → ℝ} {D : Amp}
    {B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))} {K : ℝ}
    (hl : 0 < l) (hy : ∀ s, SmoothEnergy (y s)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y s))))
    (hD : NewtonJetLine completedSectors (toAmp c (y q)) a D B K) (hd : HighArcAt c l y a q D) :
    HasDerivAt (fun s => coordinates 0 (y s))
      (coordinates 0 (vectorField (y q + (-Complex.I) • toAmp c D))) q := by
  let V := highVelocity c l (y q) D
  let G := (-Complex.I) • toAmp c D
  let v := vectorField (y q + G)
  obtain ⟨hFree, hFreeW⟩ := high_free_line c (hy q) (hf q)
  have hV : Amplitude V := line_valid (amplitude_add hFree hD.valid) _
  have hVW : Amplitude (weightAmp (labelWeight 1) V) := by
    dsimp only [V, highVelocity]
    rw [weightAmp_real_smul, weighted_amp_add]
    exact line_valid (amplitude_add (hFreeW 1) (hD.weighted 1)) _
  have hv : Amplitude v :=
    (vectorField_amplitude_bound (x_add (hy q 2)
      (high_gradient_weight c 2 hD.valid (hD.weighted 2)).1)).1
  have hSignedAE : newtonSignedLabel c G =ᵐ[volume] D := high_gradient_label c D
  have hVelocity : toEnergy c V =ᵐ[volume] l • v := by
    filter_upwards [toEnergy_toAmp c (y q), hSignedAE] with k hk hSigned
    funext i
    let w : ℂ := Real.sqrt (c.hbar * ‖k‖)
    have hYk : w * toAmp c (y q) k i = y q k i := by
      simpa only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, w] using congrFun hk i
    have hDk : D k i = Complex.I * (w * G k i) := by
      simpa only [newtonSignedLabel, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, w] using (congrFun hSigned i).symm
    have hSquare : w * w = (c.hbar : ℂ) * (‖k‖ : ℝ) := by
      simpa only [w, Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ))
        (Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)))
    simp only [V, v, toEnergy, weightedAmp, highVelocity, vectorField, weightAmp, Pi.smul_apply,
      Pi.add_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one]
    change w * ((-1 / (c.hbar : ℂ) * (l : ℂ)) *
      (Complex.I * ((c.hbar : ℂ) * (‖k‖ : ℝ) * toAmp c (y q) k i) + D k i)) =
      (l : ℂ) * (-Complex.I * (‖k‖ : ℝ) * (y q k i + G k i))
    rw [hDk, ← hYk]
    calc
      _ = (-1 / (c.hbar : ℂ) * (l : ℂ)) * Complex.I *
          ((c.hbar : ℂ) * (‖k‖ : ℝ) * (w * toAmp c (y q) k i) + (w * w) * G k i) := by ring
      _ = _ := by
        rw [hSquare]
        field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
  have hyAmp (s : ℝ) : Amplitude (y s) := (X_zero_iff _).mp (hy s 0)
  have hLabel (s : ℝ) : ampLp (l • toEnergy c (toAmp c (y s))) = l • ampLp (y s) :=
    (ampLp_congr (line_valid (newton_label_lower_amplitudes c (hf s) (hw s 1)).1 l)
      (line_valid (hyAmp s) l) ((toEnergy_toAmp c (y s)).const_smul l)).trans
      (ampLp_real_smul (hyAmp s) l)
  have hVelocityLp : ampLp (toEnergy c V) = l • ampLp v :=
    (ampLp_congr (newton_label_lower_amplitudes c hV hVW).1 (line_valid hv l) hVelocity).trans
      (ampLp_real_smul hv l)
  have hDeriv := (newton_label_derivative c (L := l) hf (fun s => hw s 1) hV hVW hd.2.2).2.1
  simp only [hLabel, hVelocityLp] at hDeriv
  have hEnergy : HasDerivAt (fun s => ampLp (y s)) (ampLp v) q := by
    have hUnscale := hDeriv.const_smul l⁻¹
    change HasDerivAt (fun s => l⁻¹ • (l • ampLp (y s))) (l⁻¹ • (l • ampLp v)) q at hUnscale
    simpa only [inv_smul_smul₀ hl.ne'] using hUnscale
  have hLim := hEnergy.tendsto_slope_zero
  rw [tendsto_iff_norm_sub_tendsto_zero] at hLim
  change HasDerivAt (fun s => coordinates 0 (y s)) (coordinates 0 v) q
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hLim
  intro r
  let d := r⁻¹ • (y (q + r) - y q) - v
  have hDiff : X 0 (y (q + r) - y q) := x_sub (hy _ 0) (hy _ 0)
  have hDiffAmp := (X_zero_iff _).mp hDiff
  have hvX := (X_zero_iff _).mpr hv
  have hdX : X 0 d := x_sub (x_smul _ hDiff) hvX
  have hCoord : coordinates 0 d =
      r⁻¹ • (coordinates 0 (y (q + r)) - coordinates 0 (y q)) - coordinates 0 v := by
    dsimp only [d]
    rw [coordinates_sub (x_smul _ hDiff) hvX, coordinates_smul _ hDiff, coordinates_sub (hy _ 0) (hy _ 0)]
  have hLp : ampLp d = r⁻¹ • (ampLp (y (q + r)) - ampLp (y q)) - ampLp v := by
    dsimp only [d]
    rw [ampLp_sub (line_valid hDiffAmp _) hv, ampLp_real_smul hDiffAmp, ampLp_sub (hyAmp _) (hyAmp q)]
  rw [← hCoord, ← hLp, ampLp_norm ((X_zero_iff _).mp hdX), ← xNorm_zero_eq_normAmp]
  exact coordinates_norm_le_xNorm hdX

end QG.Scalar.Dynamics.Radiation
