import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeUncut

/-! Centered additive graphs on physically displaced inputs. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Fields
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The centered additive graph after displacement by a scaled label. -/
theorem broad_additive_action {H : Hilbert} (S : Sectors H) (c : Constants)
    {L : ℝ} (hL : 0 < L) {w : Space3 → ℝ} (hw : Measurable w) {f : Amp}
    (hf : Amplitude f) (hfω : Amplitude (weightAmp (fun k => c.hbar*‖k‖) f))
    (hfw : Amplitude (weightAmp w f))
    (hfw₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {X : Spectrum H}
    (hX : Stone X (fun s => S.displacement (s • (Complex.I • weightAmp w f))))
    {v z e l : H.E} (hz : Graph ((S.fock c.hbar).energy.power 1) v z)
    (he : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v e)
    (hl : Graph X.operator v l) :
    let a := (pairAmp f (weightAmp w f)).re
    let D := S.displacement (L • f)
    Graph (((sharpAdditiveObservable w hw).spectral S).mult (fun t => ((t/L - L*a : ℝ) : ℂ)))
      (D v) (D (L⁻¹ • e + l)) := by
  let A := (sharpAdditiveObservable w hw).spectral S
  let a := (pairAmp f (weightAmp w f)).re
  let D := S.displacement (L • f)
  let g := Complex.I • weightAmp w f
  have hfω' : Amplitude (weightAmp (fun k => c.hbar*‖k‖) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfω L
  have hfw' : Amplitude (weightAmp w (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfw L
  have hfw₁' : Amplitude (weightAmp w (weightAmp (labelWeight 1) (L • f))) := by
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid hfw₁ L
  have hPhase : Complex.I • weightAmp w (L • f) = L • g := by
    rw [weightAmp_real_smul, smul_comm]
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S (line_valid (amplitude_smul Complex.I hfw) L)
  have hY' : Stone Y (fun s => S.displacement (s • (Complex.I • weightAmp w (L • f)))) := by
    simpa only [hPhase] using hY
  have hl' := ordinary_graph_real_smul S L hX hY hl
  have hDisplaced := uncapped_charge_displacement c.quantum S hw (line_valid hf L)
    hfω' hfw' hfw₁' hY' hz he hl'
  have hPair : (pairAmp (L • f) (weightAmp w (L • f))).re = L^2 * a := by
    rw [weightAmp_real_smul]
    change (pairAmp ((L : ℂ) • f) ((L : ℂ) • weightAmp w f)).re = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hPair] at hDisplaced
  have hScaled := graphSmul freqMeas hDisplaced ((L⁻¹ : ℝ) : ℂ)
  have hCentered := graphAdd (A := A) (freqMeas.const_smul _) measurable_const hScaled
    (graphConst A (D v) (-((L*a : ℝ) : ℂ)))
  have hSymbol : ((L⁻¹ : ℝ) : ℂ) • freq + (fun _ : ℝ => -((L*a : ℝ) : ℂ)) =
      fun t : ℝ => ((t/L - L*a : ℝ) : ℂ) := by
    funext t
    rw [show t/L = L⁻¹*t by rw [div_eq_inv_mul]]
    simp [freq, sub_eq_add_neg]
  change Graph (A.mult _) (D v)
    (((L⁻¹ : ℝ) : ℂ) • D (e + L • l + (L^2*a) • v) + (-((L*a : ℝ) : ℂ)) • D v) at hCentered
  rw [hSymbol, ← Complex.ofReal_neg] at hCentered
  simp only [Complex.coe_smul, ← map_smul, ← map_add] at hCentered
  have hLinear : L⁻¹*L = 1 := inv_mul_cancel₀ hL.ne'
  have hCentre : L⁻¹*(L^2*a) = L*a := by field_simp [hL.ne']
  have hVector : L⁻¹ • (e + L • l + (L^2*a) • v) + (-(L*a)) • v =
      L⁻¹ • e + l := by
    rw [smul_add, smul_add, smul_smul, smul_smul, hLinear, hCentre, one_smul,
      neg_smul, add_assoc, add_neg_cancel, add_zero]
  rwa [hVector] at hCentered

end QG.Scalar.Dynamics.Radiation
