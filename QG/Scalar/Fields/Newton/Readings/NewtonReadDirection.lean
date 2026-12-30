import QG.Scalar.Fields.Newton.Readings.NewtonReadLine
import QG.Scalar.Fields.Newton.Readings.NewtonReadings
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-! The signed variation and weighted amplitude of a Newton reading direction. -/

noncomputable section

open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson
open private readSum_amplitude from QG.Scalar.Fields.Newton.Readings.NewtonReadLine
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem newton_reading_derivative {f h : Amp} (hf : Amplitude f) (hh : Amplitude h)
    (L r : ℝ) (w : Space3 → ℝ) (hfW : Amplitude (weightAmp (newtonPulledWeight L r w) f))
    (hhW : Amplitude (weightAmp (newtonPulledWeight L r w) h)) :
    HasDerivAt (fun t : ℝ => newtonReading (f + t • h) L r w)
      (-2 * (pairAmp (Complex.I • weightAmp (newtonPulledWeight L r w) f) h).im) 0 := by
  let W := newtonPulledWeight L r w
  let F := weightAmp W f
  let K := weightAmp W h
  let a := (pairAmp f F).re
  let b := (pairAmp F h).re
  let q := (pairAmp h K).re
  have hEq (t : ℝ) : newtonReading (f + t • h) L r w = a + (2 * b) * t + q * t^2 := by
    change (pairAmp (f + t • h) (weightAmp W (f + t • h))).re = _
    rw [weighted_amp_add, weightAmp_real_smul]
    change (pairAmp (f + t • h) (F + t • K)).re = _
    rw [pair_add_left hf (line_valid hh t) (amplitude_add hfW (line_valid hhW t)),
      pair_add_right hfW (line_valid hhW t) hf, pair_add_right hfW (line_valid hhW t) (line_valid hh t)]
    simp only [← Complex.coe_smul, pair_smul_left, pair_smul_right, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, a, b, q]
    rw [← pair_move_weight W f h, ← pair_conj F h, Complex.conj_re]
    ring
  have hPoly : HasDerivAt (fun t : ℝ => a + (2 * b) * t + q * t^2) (2 * b) 0 := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, zero_pow (by decide : (2 : ℕ) - 1 ≠ 0),
      mul_zero, mul_one, zero_add, add_zero] using
      ((hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' 0).const_mul (2 * b))).fun_add
        (((hasDerivAt_id' 0).pow 2).const_mul q)
  have hSign : (pairAmp (Complex.I • F) h).im = -b := by
    rw [pair_smul_left]
    simp [b, Complex.mul_im]
  change HasDerivAt _ (-2 * (pairAmp (Complex.I • F) h).im) 0
  rw [hSign, show -2 * -b = 2 * b by ring]
  exact hPoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)

/-- The derivative of a smooth function of the additive readings is
the signed imaginary pairing of its first-order direction. -/
theorem newton_read_direction_derivative {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    {f h : Amp} (hf : Amplitude f) (hh : Amplitude h) (L r : ℝ) (w : Fin d → Space3 → ℝ)
    (hfW : ∀ j, Amplitude (weightAmp (newtonPulledWeight L r (w j)) f))
    (hhW : ∀ j, Amplitude (weightAmp (newtonPulledWeight L r (w j)) h)) :
    let x (j : Fin d) := newtonReading f L r (w j)
    let u (j : Fin d) := Complex.I • weightAmp (newtonPulledWeight L r (w j)) f
    HasDerivAt (fun t : ℝ => g (fun j => newtonReading (f + t • h) L r (w j)))
      (-2 * (pairAmp (newtonReadDirection g x u) h).im) 0 := by
  intro x u
  let path (t : ℝ) (j : Fin d) := newtonReading (f + t • h) L r (w j)
  let v (j : Fin d) := -2 * (pairAmp (u j) h).im
  have hx : x = path 0 := by funext j; simp [path, x]
  have hPath : HasDerivAt path v 0 :=
    hasDerivAt_pi.mpr fun j => newton_reading_derivative hf hh L r (w j) (hfW j) (hhW j)
  have hDiff : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hComp := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath hx
  let coeff (j : Fin d) := fderiv ℝ g x (Pi.single j 1)
  let p (j : Fin d) := coeff j • u j
  have hp (j : Fin d) : Amplitude (p j) :=
    line_valid (amplitude_smul _ (hfW j)) _
  have hBasis : (∑ j, v j • (Pi.single j 1 : Fin d → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hApply : fderiv ℝ g x v = ∑ j, coeff j * v j := by
    conv_lhs => rw [← hBasis]
    simp only [map_sum, map_smul, smul_eq_mul, coeff]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hPair (I : Finset (Fin d)) :
      -2 * (pairAmp (∑ j ∈ I, p j) h).im = ∑ j ∈ I, coeff j * v j := by
    induction I using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert j I hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        pair_add_left (hp j) (readSum_amplitude I p hp) hh, Complex.add_im, mul_add, ih]
      have hScalar : (pairAmp (p j) h).im = coeff j * (pairAmp (u j) h).im := by
        simp only [p, ← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hScalar]
      simp only [v]
      ring
  change HasDerivAt (g ∘ path) (-2 * (pairAmp (∑ j, p j) h).im) 0
  rw [hPair Finset.univ, ← hApply]
  exact hComp

/-- The first-order direction preserves any common label weight and
costs at most the number of readings times the jet and label bounds. -/
theorem newton_read_direction_weighted {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (u : Fin d → Amp) (p : ℕ) {D M : ℝ} (_hD : 0 ≤ D) (hM : 0 ≤ M)
    (hJet : ‖iteratedFDeriv ℝ 1 g x‖ ≤ M)
    (hu : ∀ j, Amplitude (weightAmp (labelWeight p) (u j)))
    (huD : ∀ j, normAmp (weightAmp (labelWeight p) (u j)) ≤ D) :
    Amplitude (weightAmp (labelWeight p) (newtonReadDirection g x u)) ∧
      normAmp (weightAmp (labelWeight p) (newtonReadDirection g x u)) ≤ (d : ℝ) * M * D := by
  let coeff (j : Fin d) := fderiv ℝ g x (Pi.single j 1)
  let z (j : Fin d) := coeff j • weightAmp (labelWeight p) (u j)
  have hz (j : Fin d) : Amplitude (z j) := line_valid (hu j) _
  have hWeight (I : Finset (Fin d)) :
      weightAmp (labelWeight p) (∑ j ∈ I, coeff j • u j) = ∑ j ∈ I, z j := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext k
      exact smul_zero _
    | insert j I hj ih =>
      simp only [Finset.sum_insert hj, weighted_amp_add, weightAmp_real_smul, ih, z]
  have hNorm (I : Finset (Fin d)) : normAmp (∑ j ∈ I, z j) ≤ ∑ j ∈ I, normAmp (z j) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I hj ih =>
      simp only [Finset.sum_insert hj]
      exact (normAmp_add_bound (hz j) (readSum_amplitude I z hz)).trans (add_le_add le_rfl ih)
  have hCoeff (j : Fin d) : |coeff j| ≤ M := by
    have h := abs_newtonReadCoefficient_le g x 1 (fun _ => j)
    simpa [newtonReadCoefficient, coeff] using h.trans hJet
  change Amplitude (weightAmp (labelWeight p) (∑ j, coeff j • u j)) ∧
    normAmp (weightAmp (labelWeight p) (∑ j, coeff j • u j)) ≤ _
  rw [hWeight Finset.univ]
  refine ⟨readSum_amplitude Finset.univ z hz, (hNorm Finset.univ).trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin d, M * D := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show z j = coeff j • weightAmp (labelWeight p) (u j) from rfl,
        normAmp_real_smul _ (hu j)]
      exact mul_le_mul (hCoeff j) (huD j) (Real.sqrt_nonneg _) hM
    _ = _ := by simp [mul_assoc]

end QG.Scalar.Fields
