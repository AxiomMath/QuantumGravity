import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseBudget
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Fixed-frequency smoothness to the order supplied by the envelope.
Each spatial derivative spends one envelope weight. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

theorem modeSourceNorm_phaseModeDerivative_le {f : ModeDensity} (Q : ℝ) (i : Axis) (n : ℕ)
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm n 1 (phaseModeDerivative Q i f) ≤
      ‖((1 + |Q| : ℝ) : ℂ)‖ₑ * modeSourceNorm (n+1) 1 f := by
  rw [← modeSourceNorm_const_mul]
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable (phaseModeDerivative_measurable Q i hf l).aestronglyMeasurable) fun k => ?_
  rw [norm_weightedMode, norm_weightedMode, phaseModeDerivative, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := (norm_auxModeMultiplier_le Q i l k).trans (phaseFrequency_norm_le Q (l,k))
  calc
    auxModeWeight n l k * (‖auxModeMultiplier Q i l k‖ * ‖f l k‖) ≤
        auxModeWeight n l k * (((1 + |Q|) * auxModeWeight 1 l k) * ‖f l k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
        (auxModeWeight_nonneg n l k)
    _ = _ := by simp only [auxModeWeight, pow_succ]; ring

private theorem space3_axis_expansion (u : Space3) : (∑ i : Axis, u i • axis i) = u := by
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j) (∑ i : Axis, u i • axis i) = u j
  rw [map_sum]
  change (∑ i : Axis, (u i • axis i) j) = u j
  simp only [PiLp.smul_apply, axis, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

/-- Absolute summability with the order-(n) envelope gives (C^n) regularity
of the physical phase section, for every fixed carrier frequency and phase. -/
theorem contDiff_evalMode_of_modeNorm {f : ModeDensity} (Q t : ℝ) (n : ℕ)
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm n 1 f < ∞) :
    ContDiff ℝ n (evalMode Q f t) := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_evalMode_of_integrable Q t hf
      (phaseFrequencyIntegrable_of_modeNorm hf h))
  | succ n ih =>
    have hI := phaseFrequencyIntegrable_of_modeNorm hf h
    have hM := phaseFrequency_firstMoment Q hf
      ((modeSourceNorm_order_mono (Nat.succ_le_succ (Nat.zero_le n)) 1 _).trans_lt h)
    have h₁ := contDiff_one_evalMode Q t hf hI hM
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨h₁.differentiable one_ne_zero, by simp, fun u => ?_⟩
    have he : (fun x => fderiv ℝ (evalMode Q f t) x u) =
        fun x => ∑ i : Axis, (u i : ℂ) * evalMode Q (phaseModeDerivative Q i f) t x := by
      funext x
      conv_lhs => rw [← space3_axis_expansion u]
      simp only [map_sum, map_smul, fderiv_evalMode_apply_axis Q t x _ hf hI hM, Complex.real_smul]
    rw [he]
    exact ContDiff.sum fun i _ => contDiff_const.mul
      (ih (phaseModeDerivative_measurable Q i hf)
        ((modeSourceNorm_phaseModeDerivative_le Q i n hf).trans_lt (ENNReal.mul_lt_top enorm_lt_top h)))

theorem reconstructedAux_graph_slot_contDiff_order {s : ℕ} (Q t : ℝ)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) :
    ContDiff ℝ s (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) := by
  have hMass : modeSourceNorm s 1 (graphDensity s (z j)) < ∞ :=
    (affineAuxJetMode_norm_le s z (.inl j)).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have he : auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j =
      Complex.reCLM ∘ evalMode Q (graphDensity s (z j)) t :=
    funext fun x => reconstructedAux_slot_evalMode Q t _ j x
  rw [he]
  exact Complex.reCLM.contDiff.comp
    (contDiff_evalMode_of_modeNorm Q t s (graphDensity_measurable s (z j)) hMass)

end QG.Scalar.Geometry.AuxiliaryPrice
