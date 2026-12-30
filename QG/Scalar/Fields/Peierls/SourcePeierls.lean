import QG.Scalar.Fields.Slices.Source
import QG.Canonical.BlackHoles.RegularFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Symplectic integration of the transported slice duals, with the
retarded boundary sign in the Peierls pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Fields

open ScalarModel Boson

/-- A bounded real pairing with a fixed physical amplitude. -/
def sourceSymplectic (c : Constants) (u : RealFrameAmbient) : RealFrameAmbient →L[ℝ] ℝ :=
  (2 * c.hbar) • (Complex.imCLM ∘L (innerSL ℂ u).restrictScalars ℝ)

theorem sourceSymplectic_apply (c : Constants) (u v : RealFrameAmbient) :
    sourceSymplectic c u v = 2 * c.hbar * (⟪u, v⟫_ℂ).im := rfl

theorem sourceSymplectic_skew (c : Constants) (u v : RealFrameAmbient) :
    sourceSymplectic c u v = -sourceSymplectic c v u := by
  rw [sourceSymplectic_apply,sourceSymplectic_apply, ← inner_conj_symm u v,
    Complex.conj_im,mul_neg]

/-- Pull a covector through the physical real-linear tangent. The adjoint
for the symplectic form is the actual inverse. -/
theorem transportedSlice_pair (R : Tangent) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    (pairAmp (R.direct u) v).im = (pairAmp u (R.inverse v)).im := by
  have hw := ((R.continuous.2.choose_spec) v hv).1
  have he : pairAmp (R.direct u) (R.direct (R.inverse v)) = pairAmp (R.direct u) v := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [(R.onto v hv).1] with k hk
    rw [hk]
  rw [← he]
  exact R.symplectic u (R.inverse v) hu hw

/-- The integrated slice source against a transported homogeneous
variation equals the symplectic pairing at the reference slice. -/
theorem transportedSlice_integral (c : Constants) (R : ℝ → Tangent)
    {u : Amp} (hu : Amplitude u) {v : ℝ → Amp} {a b : ℝ}
    (hv : ∀ t ∈ uIcc a b, Amplitude (v t))
    (hint : IntervalIntegrable (fun t => ampLp ((R t).inverse (v t))) volume a b) :
    (∫ t in a..b, 2 * c.hbar * (pairAmp ((R t).direct u) (v t)).im) =
      sourceSymplectic c (ampLp u) (∫ t in a..b, ampLp ((R t).inverse (v t))) := by
  rw [← (sourceSymplectic c (ampLp u)).intervalIntegral_comp_comm hint]
  apply intervalIntegral.integral_congr
  intro t ht
  change 2 * c.hbar * (pairAmp ((R t).direct u) (v t)).im =
    sourceSymplectic c (ampLp u) (ampLp ((R t).inverse (v t)))
  rw [transportedSlice_pair (R t) hu (hv t ht),sourceSymplectic_apply,
    ampLp_inner hu (((R t).continuous.2.choose_spec) (v t) (hv t ht)).1]

/-- Integrating the signed first-order action boundary identity replaces
the source time integral by minus the final symplectic flux. -/
theorem retarded_boundary_sign {a b : ℝ} {F B : ℝ → ℝ}
    (hB : ∀ t ∈ uIcc a b, HasDerivAt B (-F t) t)
    (hF : IntervalIntegrable F volume a b) (hstart : B a = 0) :
    (∫ t in a..b, F t) = -B b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hB hF.neg
  rw [intervalIntegral.integral_neg, hstart, sub_zero] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Insert the restored free data for the second causal variation and the
retarded flux identity against the first transported source. The sign is
for the causal difference retarded minus advanced and future integration. -/
theorem peierls_pair_of_boundary (c : Constants) {g : Metric4} {J K r a : Source}
    (V : RealFrameAmbient → Source) {U : Set RealFrameAmbient}
    {jIn kIn kFree : RealFrameAmbient}
    (hj : jIn ∈ U) (hk : kFree ∈ U)
    (hJ : ∀ u ∈ U, sourcePair g J (V u) = sourceSymplectic c u jIn)
    (hK : ∀ u ∈ U, sourcePair g K (V u) = sourceSymplectic c u kIn)
    (hflux : ∀ u ∈ U, sourcePair g K (V u) = -sourceSymplectic c u kFree)
    (hrestore : sourcePair g J (r - a) = sourcePair g J (V kFree)) :
    sourcePair g J (r - a) = 2 * c.hbar * (⟪jIn,kIn⟫_ℂ).im := by
  rw [hrestore,hJ kFree hk,sourceSymplectic_skew c kFree jIn,
    ← hflux jIn hj,hK jIn hj,sourceSymplectic_apply]

end QG.Scalar.Fields
