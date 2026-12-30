import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Differentiation of a moving displacement using a weighted increment. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private ordinary_displacement_add from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The weighted derivative is needed only for the increment from the
current label. The fixed displacement contributes the scalar Weyl phase. -/
theorem broad_displacement_derivative {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {f : ℝ → Amp} {g : Amp} (hf : ∀ b, Amplitude (f b)) (hg : Amplitude g)
    (hgw : Amplitude (weightAmp (labelWeight 1) g)) {t : ℝ}
    (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp g) t)
    (hw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b - f t)))
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b - f t)))
      (ampLp (weightAmp (labelWeight 1) g)) t)
    {v : ℝ → H.E} {v' z y : H.E} (hv : HasDerivAt v v' t)
    (hz : Graph ((S.fock h).energy.power 1) (v t) z)
    {A : Spectrum H} (hA : Stone A (fun b => S.displacement (b • g)))
    (hy : Graph A.operator (v t) y) :
    HasDerivAt (fun b => S.displacement (f b) (v b))
      (S.displacement (f t) (v' + Complex.I • (y + (pairAmp (f t) g).im • v t))) t := by
  let d (b : ℝ) := f b - f t
  have hD (b : ℝ) : Amplitude (d b) := amplitude_sub (hf b) (hf t)
  have hDt : d t = 0 := sub_self _
  have hPairLeft : pairAmp 0 g = 0 := by simp [pairAmp]
  have hPairRight : pairAmp (f t) 0 = 0 := by simp [pairAmp]
  have hDiff : HasDerivAt (fun b => ampLp (d b)) (ampLp g) t := by
    simpa only [d, ampLp_sub (hf _) (hf t)] using hd.sub_const (ampLp (f t))
  have hMove : HasDerivAt (fun b => S.displacement (d b) (v b)) (v' + Complex.I • y) t := by
    simpa only [hDt, hPairLeft, Complex.zero_im, zero_smul, add_zero, S.displacement_zero]
      using marked_moving_displacement_derivative S hh hD hw hg hgw hDiff hdw hv hz hA hy
  have hPair := (hasDerivAt_const t (ampLp (f t))).inner (𝕜 := ℂ) hDiff
  simp only [inner_zero_left, add_zero, ampLp_inner (hf t) (hD _), ampLp_inner (hf t) hg] at hPair
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hPair
  change HasDerivAt (fun b => (pairAmp (f t) (d b)).im) (pairAmp (f t) g).im t at hIm
  have hPhase : HasDerivAt (fun b => Complex.exp (Complex.I * (pairAmp (f t) (d b)).im))
      (Complex.I * ((pairAmp (f t) g).im : ℝ)) t := by
    simpa only [hDt, hPairRight, Complex.zero_im, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, mul_one] using (hIm.ofReal_comp.const_mul Complex.I).cexp
  have hOp :=
    ((unitaryOp (S.displacement (f t))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hMove
  change HasDerivAt (fun b => S.displacement (f t) (S.displacement (d b) (v b)))
    (S.displacement (f t) (v' + Complex.I • y)) t at hOp
  have hProd := hPhase.smul hOp
  change HasDerivAt (fun b => Complex.exp (Complex.I * (pairAmp (f t) (d b)).im) •
    S.displacement (f t) (S.displacement (d b) (v b))) _ t at hProd
  have hWeyl (b : ℝ) : Complex.exp (Complex.I * (pairAmp (f t) (d b)).im) •
      S.displacement (f t) (S.displacement (d b) (v b)) = S.displacement (f b) (v b) := by
    simpa only [d, add_sub_cancel] using (ordinary_displacement_add S (hf t) (hD b) (v b)).symm
  have hCoeff : S.displacement (f t) (v' + Complex.I • y) +
      (Complex.I * ((pairAmp (f t) g).im : ℝ)) • S.displacement (f t) (v t) =
      S.displacement (f t) (v' + Complex.I • (y + (pairAmp (f t) g).im • v t)) := by
    simp only [smul_add, map_add, map_smul, ← Complex.coe_smul, smul_smul, add_assoc]
  simpa only [hWeyl, hDt, hPairRight, Complex.zero_im, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, S.displacement_zero, hCoeff] using hProd

end QG.Scalar.Dynamics.Radiation
