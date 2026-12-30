import QG.Boson.LabelDensity

/-! Separation of physical amplitudes by the imaginary Schwartz label pairing. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Equality of the imaginary pairings against all real Schwartz labels
identifies two transverse Lebesgue L² amplitudes almost everywhere. -/
theorem newton_label_separation {κ : ℝ} (hκ : 0 < κ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ z : Label, (pairAmp f (amplitude κ z)).im = (pairAmp g (amplitude κ z)).im) :
    f =ᵐ[volume] g := by
  let d := f - g
  have hd : Amplitude d := amplitude_sub hf hg
  have hId : Amplitude (Complex.I • d) := amplitude_smul _ hd
  let labels : Set RealFrameAmbient := range (fun z : Label => ampLp (amplitude κ z))
  let skew (p : RealFrameAmbient) := (⟪ampLp d, p⟫_ℂ).im
  have hClosed : IsClosed {p | skew p = 0} :=
    isClosed_eq (Complex.continuous_im.comp (continuous_const.inner continuous_id)) continuous_const
  have hLabels : labels ⊆ {p | skew p = 0} := by
    rintro _ ⟨z, rfl⟩
    have hz := amplitude_valid hκ z
    change (⟪ampLp d, ampLp (amplitude κ z)⟫_ℂ).im = 0
    rw [show ampLp d = ampLp f - ampLp g from ampLp_sub hf hg, inner_sub_left,
      ampLp_inner hf hz, ampLp_inner hg hz, Complex.sub_im, h z, sub_self]
  have hClosure : ampLp (Complex.I • d) ∈ closure labels := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hz⟩ := label_dense hκ hId hε
    have hv := amplitude_valid hκ z
    refine ⟨ampLp (amplitude κ z), ⟨z, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hv hId, ampLp_norm (amplitude_sub hv hId)]
    exact hz
  have hSelf : (pairAmp d (Complex.I • d)).im = 0 := by
    rw [← ampLp_inner hd hId]
    exact closure_minimal hLabels hClosed hClosure
  have hNorm : normAmp d = 0 := by
    rw [pair_smul_right, pair_norm_sq hd, ← Complex.ofReal_pow] at hSelf
    have hSq : normAmp d ^ 2 = 0 := by
      simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.ofReal_re] using hSelf
    exact sq_eq_zero_iff.mp hSq
  have hZero : ampLp d = 0 := norm_eq_zero.mp ((ampLp_norm hd).trans hNorm)
  have hAE : d =ᵐ[volume] 0 := (frameRep_ampLp hd).symm.trans (hZero ▸ realFrame_rep_zero)
  filter_upwards [hAE] with k hk
  exact sub_eq_zero.mp hk

end QG.Scalar.Laboratory
