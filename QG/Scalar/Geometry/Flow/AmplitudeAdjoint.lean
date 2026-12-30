import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Convert the symplectic pairing of physical amplitudes to the real
pairing used in the norm estimate. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem toAmp_complex_smul (c : Constants) (a : ℂ) (v : Amp) :
    toAmp c (a • v) = a • toAmp c v := by
  funext k
  exact smul_comm (Real.sqrt (c.hbar * ‖k‖))⁻¹ a (v k)

private theorem ampCore_unit_smul {c : Constants} {a : ℂ} (ha : ‖a‖ = 1)
    {v : Amp} (hv : AmpCore c v) :
    AmpCore c (a • v) ∧ normAmp (a • v) = normAmp v := by
  have hA := (amplitude_norm_of_X (hv.1 2)).1
  refine ⟨⟨fun m => ?_, ?_⟩, ?_⟩
  · have he : xWeight m (a • v) = a • xWeight m v := by
      funext k
      exact smul_comm (bracket k ^ m) a (v k)
    rw [X, he]
    exact amplitude_smul a (hv.1 m)
  · rw [toAmp_complex_smul]
    exact amplitude_smul a hv.2
  · rw [← ampLp_norm (amplitude_smul a hA), ampLp_smul a hA, norm_smul, ha, one_mul, ampLp_norm hA]

/-- The real adjoint obtained from a symplectic adjoint by rotating the
argument and result by inverse unit complex scalars. -/
def amplitudeAdjoint (U P : Amp → Amp) (w : Amp) : Amp :=
  (-Complex.I) • U (P (Complex.I • w))

theorem amplitudeAdjoint_bound (c : Constants) {U P : Amp → Amp} {C : ℝ}
    (hU : ∀ y, AmpCore c y → AmpCore c (U y) ∧ normAmp (U y) ≤ C * normAmp y)
    (hP : ∀ y, AmpCore c y → AmpCore c (P y) ∧ normAmp (P y) ≤ normAmp y)
    (hC : 0 ≤ C) (w : Amp) (hw : AmpCore c w) :
    AmpCore c (amplitudeAdjoint U P w) ∧ normAmp (amplitudeAdjoint U P w) ≤ C * normAmp w := by
  obtain ⟨hI, hIn⟩ := ampCore_unit_smul Complex.norm_I hw
  obtain ⟨hP', hPn⟩ := hP _ hI
  obtain ⟨hU', hUn⟩ := hU _ hP'
  obtain ⟨hJ, hJn⟩ := ampCore_unit_smul (by rw [norm_neg, Complex.norm_I]) hU'
  refine ⟨hJ, ?_⟩
  rw [amplitudeAdjoint, hJn, ← hIn]
  exact hUn.trans (mul_le_mul_of_nonneg_left hPn hC)

theorem amplitudeAdjoint_pair (c : Constants) {T U P : Amp → Amp}
    (hs : ∀ v w, AmpCore c v → AmpCore c w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    (hp : ∀ v w, (pairAmp (toAmp c (P v)) (toAmp c w)).im =
      (pairAmp (toAmp c v) (toAmp c (P w))).im)
    (hP : ∀ y, AmpCore c y → AmpCore c (P y))
    (v w : Amp) (hv : AmpCore c v) (hw : AmpCore c w) :
    (pairAmp (toAmp c (P (T v))) (toAmp c w)).re =
      (pairAmp (toAmp c v) (toAmp c (amplitudeAdjoint U P w))).re := by
  have hI := (ampCore_unit_smul Complex.norm_I hw).1
  calc
    _ = (pairAmp (toAmp c (P (T v))) (toAmp c (Complex.I • w))).im := by
      rw [toAmp_complex_smul, pair_smul_right]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    _ = (pairAmp (toAmp c (T v)) (toAmp c (P (Complex.I • w)))).im := hp _ _
    _ = (pairAmp (toAmp c v) (toAmp c (U (P (Complex.I • w))))).im := hs _ _ hv (hP _ hI)
    _ = _ := by
      rw [amplitudeAdjoint, toAmp_complex_smul, pair_smul_right]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]

end QG.Scalar.Geometry
