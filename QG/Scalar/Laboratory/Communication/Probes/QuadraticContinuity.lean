import QG.Scalar.Fields.Transfers.MovingWickCovariance

/-! Continuity of the quadratic Wick coefficients along a complex amplitude line. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem quadratic_continuous (P : WickForm) {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) :
    Continuous (fun z : ℂ => pairAmp (P.quadraticVelocity (a + z • b))
      (P.quadraticVelocity (a + z • b))) ∧
    Continuous (fun z : ℂ => (P.quadraticPart.translated (shift (a + z • b))).r) := by
  have hIb : Amplitude (Complex.I • b) := amplitude_smul _ hb
  have hShift (z : ℂ) : shift (a + z • b) =
      shift a + z.re • shift b + z.im • shift (Complex.I • b) := by
    have hz : ((z.re : ℂ) • b) + (z.im : ℂ) • (Complex.I • b) = z • b := by
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [← hz, ← add_assoc, shift_add (amplitude_add ha (amplitude_smul _ hb)) (amplitude_smul _ hIb),
      shift_add ha (amplitude_smul _ hb), shift_smul _ hb, shift_smul _ hIb]
  let U (z : ℂ) := shift (a + z • b)
  have hU : Continuous U := by
    simp only [U, hShift]
    exact (continuous_const.add (Complex.continuous_re.smul continuous_const)).add
      (Complex.continuous_im.smul continuous_const)
  let Q := P.quadraticPart
  have hB : Continuous (fun z => Q.B (U z)) := Q.B.continuous.comp hU
  let D (u : realFrameSpace) := (Q.translated u).drift 1
  have hInner (u v : realFrameSpace) : ⟪D u, v⟫_ℝ = -(2 * Q.B u v) := by
    let L : realFrameSpace →L[ℝ] ℝ := (Q.translated u).L
    let q : realFrameSpace := riesz L
    have hq : ⟪q, v⟫_ℝ = L v := riesz_apply L v
    change ⟪(-(1 : ℝ)) • q, v⟫_ℝ = _
    calc
      _ = -(1 : ℝ) * ⟪q, v⟫_ℝ := real_inner_smul_left q v (-1)
      _ = _ := by
        rw [hq]
        simp [L, Q, WickForm.translated, WickForm.quadraticPart]
  have hSmul (t : ℝ) (u v : realFrameSpace) : ⟪t • D u, v⟫_ℝ = t * ⟪D u, v⟫_ℝ :=
    real_inner_smul_left (D u) v t
  have hDrift (z : ℂ) : D (U z) =
      D (shift a) + z.re • D (shift b) + z.im • D (shift (Complex.I • b)) := by
    apply ext_inner_right ℝ
    intro v
    simp only [inner_add_left, hSmul, hInner, U, hShift, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hD : Continuous (fun z => D (U z)) := by
    simp only [hDrift]
    exact (continuous_const.add (Complex.continuous_re.smul continuous_const)).add
      (Complex.continuous_im.smul continuous_const)
  constructor
  · change Continuous (fun z => pairAmp (configuration (D (U z))) (configuration (D (U z))))
    simp only [config_pair]
    exact Complex.continuous_ofReal.comp (hD.inner (𝕜 := ℝ) hD)
  · change Continuous (fun z => Q.r + Q.L (U z) + Q.B (U z) (U z))
    exact (continuous_const.add (Q.L.continuous.comp hU)).add (hB.clm_apply hU)

end QG.Scalar.Measurements.Laboratory
