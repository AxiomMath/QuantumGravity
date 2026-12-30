import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! The weighted label derivative supplies both derivatives of the moving frame. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- The weight dominates one, so the weighted first-order remainder
controls the unweighted remainder. Subtracting the current label
preserves the derivative in the weighted norm. -/
theorem middle_label_deriv {X : ℝ → Amp} {g : Amp} {s : ℝ}
    (h : ∀ t, Amplitude (X t))
    (hw : ∀ t, Amplitude (weightAmp (labelWeight 1) (X t)))
    (hg : Amplitude g) (hgW : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1) (X t)))
      (ampLp (weightAmp (labelWeight 1) g)) s) :
    HasDerivAt (fun t => ampLp (X t)) (ampLp g) s ∧
      (∀ q, Amplitude (weightAmp (labelWeight 1) (X q - X s))) ∧
      HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (X q - X s)))
        (ampLp (weightAmp (labelWeight 1) g)) s := by
  have hSub (q : ℝ) : Amplitude (weightAmp (labelWeight 1) (X q - X s)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hw q) (hw s)
  refine ⟨?_, hSub, ?_⟩
  · apply HasDerivAt.of_isLittleO
    refine (Asymptotics.isBigO_of_le _ ?_).trans_isLittleO hd.isLittleO
    intro q
    let R := X q - X s - (q - s) • g
    have hR : Amplitude R :=
      amplitude_sub (amplitude_sub (h q) (h s)) (amplitude_smul ((q - s : ℝ) : ℂ) hg)
    have hRw : Amplitude (weightAmp (labelWeight 1) R) := by
      dsimp only [R]
      rw [weightAmp_sub, weightAmp_real_smul]
      exact amplitude_sub (hSub q) (amplitude_smul ((q - s : ℝ) : ℂ) hgW)
    have hNorm := normAmp_le_of_component_le hR hRw fun k i => by
      have hk := labelWeight_ge_one 1 k
      rw [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hk)]
      exact le_mul_of_one_le_left (norm_nonneg _) hk
    have hResidual (Y : ℝ → Amp) {a : Amp} (hY : ∀ t, Amplitude (Y t)) (ha : Amplitude a) :
        ampLp (Y q - Y s - (q - s) • a) = ampLp (Y q) - ampLp (Y s) - (q - s) • ampLp a := by
      have hScale : Amplitude ((q - s) • a) := amplitude_smul ((q - s : ℝ) : ℂ) ha
      rw [ampLp_sub (amplitude_sub (hY q) (hY s)) hScale, ampLp_sub (hY q) (hY s),
        ampLp_real_smul ha]
    rw [← ampLp_norm hR, ← ampLp_norm hRw] at hNorm
    simpa only [R, weightAmp_sub, weightAmp_real_smul, hResidual X h hg,
      hResidual (fun t => weightAmp (labelWeight 1) (X t)) hw hgW] using hNorm
  · simpa only [weightAmp_sub, ampLp_sub (hw _) (hw s)] using
      hd.sub_const (ampLp (weightAmp (labelWeight 1) (X s)))

end QG.Scalar.Dynamics.Einstein
