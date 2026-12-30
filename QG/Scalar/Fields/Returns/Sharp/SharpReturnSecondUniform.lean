import QG.Scalar.Fields.Returns.Sharp.SharpReturnPhysicalNonvacuum
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondShift

/-! The physical non-vacuum lower bound is uniform on each compact
set of positive durations, at fixed scale and strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

private theorem config_normAmp (q : realFrameSpace) : normAmp (configuration q) = ‖q‖ := by
  have h := config_isometry.dist_eq q 0
  rw [ampLp_congr (config_valid 0) zero_amplitude config_zero,ampLp_zero,
    dist_zero_right,dist_zero_right,ampLp_norm (config_valid q)] at h
  exact h

/-- A nonzero commuting kick gives a uniform physical second-kick
non-vacuum norm over a compact positive duration set and every off-band
incident unit row. The amplitude-continuity input is the annular free-flight
continuity estimate. -/
theorem sharpReturn_secondPhysical_nonvacuum_uniform
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0)
    (hgN : 0 < normAmp (amplitude c.hbar z))
    (hflight : Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z)))
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {V : Set Space3} (hV : MeasurableSet V) (hSym : ∀ k, -k ∈ V ↔ k ∈ V)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0)
    {I : Set ℝ} (hI : IsCompact I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∃ μ > (0 : ℝ), ∀ t ∈ I, ∀ v : x.H.E, ‖v‖ = 1 →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
      let u := x.J.symm (sharpReturnSecond w z L b t (x.J v))
      μ ≤ ‖u-(sharpOffBand S V).starProjection u‖ := by
  let g := amplitude c.hbar z
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  let d (t : ℝ) := shift (f t)
  let e (t : ℝ) := configuration ((Real.pi / ‖d t‖^2) • d t)
  let β (t : ℝ) := Real.exp (-(normAmp (e t))^2/2)
  have hg : Amplitude g := amplitude_valid c.quantum z
  have hf (t : ℝ) : Amplitude (f t) := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  have hdist (s t : ℝ) : normAmp (f s - f t) = |L*b| * normAmp (freeFlight s g - freeFlight t g) := by
    have hdiff : f s - f t = (-(L*b) : ℂ) • dilate L (freeFlight s g - freeFlight t g) := by
      funext k i
      simp only [f,dilate,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
      ring
    have hvalid := dilate_valid hL (amplitude_sub (freeFlight_valid s hg) (freeFlight_valid t hg))
    rw [hdiff,← ampLp_norm (amplitude_smul _ hvalid),ampLp_smul _ hvalid,norm_smul,
      norm_neg,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,ampLp_norm hvalid]
    simp only [normAmp,dilate_pair hL]
  have hdCont : Continuous d := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply shift_tendsto hf (hf t)
    apply (ampLp_tendsto hf (hf t)).mpr
    simp_rw [hdist]
    simpa only [mul_zero] using ((ampLp_tendsto (fun s => freeFlight_valid s hg)
      (freeFlight_valid t hg)).mp ((hflight.continuousAt (x := t)).tendsto)).const_mul |L*b|
  have hdNe (t : ℝ) (ht : t ∈ I) : d t ≠ 0 :=
    sharpReturn_second_shift_ne_zero z hz hgN hL hb (ne_of_gt (hpos ht))
  have hnCont : ContinuousOn (fun t => normAmp (e t)) I := by
    simp_rw [e,config_normAmp,norm_smul]
    exact (continuous_const.continuousOn.div (hdCont.norm.pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hdNe t ht)))).norm.mul hdCont.norm.continuousOn
  have hβCont : ContinuousOn β I := ((hnCont.pow 2).neg.div_const 2).rexp
  obtain ⟨t₀, ht₀, hmin⟩ := hI.exists_isMinOn hne hβCont
  refine ⟨2*β t₀/3,div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num),?_⟩
  intro t ht v hvN hv
  have hlow := (sharpReturn_secondPhysical_nonvacuum_of_shift_ne_zero A S B hx w z t hL b
    hV hSym hgV hvN hv (hdNe t ht)).2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmin ht) (by norm_num))
    (by norm_num)).trans hlow

end QG.Scalar.Fields
