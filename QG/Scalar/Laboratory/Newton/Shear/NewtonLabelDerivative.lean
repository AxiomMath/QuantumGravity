import Mathlib.Analysis.Calculus.Deriv.Slope
import QG.Boson.LabelBounds
import QG.Scalar.Fields.Operators.Infrared

/-! Differentiation in the first label weight implies differentiation in
the ordinary, energy and zeroth label norms. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private pointMul pointMul_one pointMul_sub pointMul_real_smul pointMul_bound
  amp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false

private def firstLabelWeight (k : Space3) : ℂ := labelWeight 1 k

private theorem firstLabelWeight_norm (k : Space3) : ‖firstLabelWeight k‖ = labelWeight 1 k :=
  Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by unfold labelWeight; positivity))

private theorem firstLabelWeight_ge (k : Space3) : 1 + ‖k‖ ≤ labelWeight 1 k := by
  rw [labelWeight, pow_one]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

private theorem weight_zero_bound (k : Space3) :
    ‖(labelWeight 0 k : ℂ)‖ ≤ 1 * ‖firstLabelWeight k‖ := by
  rw [one_mul, firstLabelWeight_norm, Complex.norm_real,
    Real.norm_of_nonneg (by unfold labelWeight; positivity)]
  simp only [labelWeight, pow_zero, one_mul, pow_one]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg k))

private theorem energy_weight_bound (c : Constants) (k : Space3) :
    ‖(Real.sqrt (c.hbar * ‖k‖) : ℂ)‖ ≤ Real.sqrt c.hbar * ‖firstLabelWeight k‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul c.quantum.le, firstLabelWeight_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine le_trans ?_ (firstLabelWeight_ge k)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity, by nlinarith only [norm_nonneg k, sq_nonneg ‖k‖]⟩

private theorem pointMul_energy (c : Constants) (f : Amp) :
    pointMul (fun k => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) f = toEnergy c f := by
  funext k i
  simp only [pointMul, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem energy_weight_measurable (c : Constants) :
    Measurable (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) := by fun_prop

/-- The order-one weighted domain gives the physical energy and infrared
amplitudes of both a centre and its velocity. -/
theorem newton_label_lower_amplitudes (c : Constants) {a : Amp} (ha : Amplitude a)
    (hW : Amplitude (weightAmp (labelWeight 1) a)) :
    Amplitude (toEnergy c a) ∧ Amplitude (weightAmp (labelWeight 0) a) := by
  have hEnergy := (pointMul_bound ha (energy_weight_measurable c) hW (energy_weight_bound c)).1
  rw [pointMul_energy] at hEnergy
  exact ⟨hEnergy, (pointMul_bound ha (LabelBounds.measurable_labelWeight 0).complex_ofReal
    hW weight_zero_bound).1⟩

private theorem label_derivative_of_multiplier {F : ℝ → Amp} {g : Amp} {u : ℝ}
    (hF : ∀ r, Amplitude (F r)) (hW : ∀ r, Amplitude (pointMul firstLabelWeight (F r)))
    (hg : Amplitude g) (hWg : Amplitude (pointMul firstLabelWeight g))
    (hd : HasDerivAt (fun r => ampLp (pointMul firstLabelWeight (F r)))
      (ampLp (pointMul firstLabelWeight g)) u)
    {w : Space3 → ℂ} (hm : Measurable w) {K : ℝ} (hK : ∀ k, ‖w k‖ ≤ K * ‖firstLabelWeight k‖) :
    HasDerivAt (fun r => ampLp (pointMul w (F r))) (ampLp (pointMul w g)) u := by
  let q (t : ℝ) := t⁻¹ • (F (u + t) - F u) - g
  have hq (t : ℝ) : Amplitude (q t) := by
    dsimp only [q]
    rw [← amp_real_smul]
    exact amplitude_sub (amplitude_smul _ (amplitude_sub (hF (u + t)) (hF u))) hg
  have quotient_norm (v : Space3 → ℂ) (hV : ∀ r, Amplitude (pointMul v (F r)))
      (hVg : Amplitude (pointMul v g)) (t : ℝ) :
      ‖t⁻¹ • (ampLp (pointMul v (F (u + t))) - ampLp (pointMul v (F u))) -
        ampLp (pointMul v g)‖ = normAmp (pointMul v (q t)) := by
    let a := pointMul v (F (u + t)) - pointMul v (F u)
    have ha : Amplitude a := amplitude_sub (hV (u + t)) (hV u)
    have hb : Amplitude (t⁻¹ • a) := by
      rw [← amp_real_smul]
      exact amplitude_smul _ ha
    have hc := amplitude_sub hb hVg
    have hEq : pointMul v (q t) = t⁻¹ • a - pointMul v g := by
      dsimp only [q]
      rw [pointMul_sub, pointMul_real_smul, pointMul_sub]
    rw [hEq, ← ampLp_norm hc, ampLp_sub hb hVg, ampLp_real_smul _ ha]
    rw [show ampLp a = ampLp (pointMul v (F (u + t))) - ampLp (pointMul v (F u)) from
      ampLp_sub (hV (u + t)) (hV u)]
  have hqW (t : ℝ) : Amplitude (pointMul firstLabelWeight (q t)) := by
    dsimp only [q]
    rw [pointMul_sub, pointMul_real_smul, pointMul_sub, ← amp_real_smul]
    exact amplitude_sub (amplitude_smul _ (amplitude_sub (hW (u + t)) (hW u))) hWg
  have hF' (r : ℝ) : Amplitude (pointMul w (F r)) :=
    (pointMul_bound (hF r) hm (hW r) hK).1
  have hg' : Amplitude (pointMul w g) := (pointMul_bound hg hm hWg hK).1
  have hLim := hd.tendsto_slope_zero
  rw [tendsto_iff_norm_sub_tendsto_zero] at hLim
  simp_rw [quotient_norm firstLabelWeight hW hWg] at hLim
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [quotient_norm w hF' hg']
  exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun t => (pointMul_bound (hq t) hm (hqW t) hK).2)
    (by simpa only [mul_zero] using hLim.const_mul K)

/-- The same scaled curve and velocity differentiate in the three weaker
norms at every point where the order-one weighted derivative exists. -/
theorem newton_label_derivative (c : Constants) {f : ℝ → Amp} {g : Amp} {u L : ℝ}
    (hf : ∀ r, Amplitude (f r)) (hw : ∀ r, Amplitude (weightAmp (labelWeight 1) (f r)))
    (hg : Amplitude g) (hwg : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
      (ampLp (weightAmp (labelWeight 1) g)) u) :
    HasDerivAt (fun r => ampLp (L • f r)) (ampLp g) u ∧
      HasDerivAt (fun r => ampLp (L • toEnergy c (f r))) (ampLp (toEnergy c g)) u ∧
      HasDerivAt (fun r => ampLp (L • weightAmp (labelWeight 0) (f r)))
        (ampLp (weightAmp (labelWeight 0) g)) u := by
  let F (r : ℝ) := L • f r
  have hF (r : ℝ) : Amplitude (F r) := by
    dsimp only [F]
    rw [← amp_real_smul]
    exact amplitude_smul _ (hf r)
  have hW (r : ℝ) : Amplitude (pointMul firstLabelWeight (F r)) := by
    dsimp only [F]
    rw [pointMul_real_smul, ← amp_real_smul]
    exact amplitude_smul _ (hw r)
  have lower {w : Space3 → ℂ} (hm : Measurable w) {K : ℝ}
      (hK : ∀ k, ‖w k‖ ≤ K * ‖firstLabelWeight k‖) :=
    label_derivative_of_multiplier hF hW hg hwg hd hm hK
  have hOrd := lower (w := fun _ => 1) measurable_const (K := 1) fun k => by
    rw [norm_one, one_mul, firstLabelWeight_norm]
    exact (le_add_of_nonneg_right (norm_nonneg k)).trans (firstLabelWeight_ge k)
  have hEnergy := lower (energy_weight_measurable c) (energy_weight_bound c)
  have hInfrared := lower (LabelBounds.measurable_labelWeight 0).complex_ofReal weight_zero_bound
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pointMul_one, F] using hOrd
  · simpa only [F, pointMul_real_smul, pointMul_energy] using hEnergy
  · have hEq (a : Amp) : pointMul (fun k => (labelWeight 0 k : ℂ)) a =
        weightAmp (labelWeight 0) a := rfl
    have hComm (a : Amp) : weightAmp (labelWeight 0) (L • a) =
        L • weightAmp (labelWeight 0) a :=
      pointMul_real_smul (fun k => (labelWeight 0 k : ℂ)) L a
    simpa only [F, hEq, hComm] using hInfrared

end QG.Scalar.Laboratory
