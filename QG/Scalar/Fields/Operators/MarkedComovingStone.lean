import QG.Scalar.Fields.Operators.MarkedInstantaneous
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift

/-! The zero-centre and displaced physical Stone graphs in comoving coordinates. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private marked_field_mul marked_field_zero instantaneous_pair_toAmp
  from QG.Scalar.Fields.Operators.MarkedInstantaneous
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private displacement_stationary_deriv weightAmp_real_smul ampLp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {c : Constants}

/-- The fitted subtraction on the displaced cut state is exactly the zero-centre
graph. The identity uses the physical Weyl group and its maximal Stone graph
on the same registered realization. -/
theorem marked_physical_displaced_graph {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    {L : ℝ} (hL : 0 < L) {f y : Amp}
    (hf : Amplitude f) (hy : Amplitude (toAmp c y))
    {v z : x.H.E} (h : Graph (w.Φ (dilate L f)).operator v z) :
    let D := w.W (L • dilate L (toAmp c y))
    Graph (shifted (w.Φ (dilate L f)) (L * ell c f y)) (D v) (D z) := by
  let g : Amp := L • dilate L (toAmp c y)
  let p := dilate L f
  have hp : Amplitude p := dilate_valid hL hf
  have hg : Amplitude g := line_valid (dilate_valid hL hy) L
  have hScalar : 2 * (pairAmp g p).im = L * ell c f y := by
    change 2 * (pairAmp ((L : ℂ) • dilate L (toAmp c y)) (dilate L f)).im = _
    rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, dilate_pair hL]
    rw [ell, instantaneous_pair_toAmp]
    ring
  obtain h' := weyl_graph (W := w.W) (marked_field_mul w A S B hx)
    (marked_field_zero w A S B hx) (w.physical p hp) hp hg h
  rw [hScalar] at h'
  have hs := (shiftGraph (w.Φ p) (-(L * ell c f y)) _ _).mpr h'
  change Graph (shifted (w.Φ p) (L * ell c f y)) (w.W g v) (w.W g z)
  simpa only [map_add, map_real_smul (w.W g) (w.W g).continuous, neg_smul,
    add_assoc, add_neg_cancel, add_zero, shifted, sub_eq_add_neg] using hs


/-- In the cut frame the comoving Stone value is the ordinary field plus
the pulled-back quadratic Wick value. The exact cubic phase and quadratic
coherent drift have vanishing first derivative at the zero of the line. -/
theorem marked_comoving_stone {H : Hilbert} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    {v z a q : H.E}
    (hz : Graph ((S.fock c.hbar).energy.power 1) v z)
    (ha : Graph X.operator v a)
    (hq : Graph (((A.form (shift (dilate L f))).quadraticPart.pullback
      (dilationFrame hL)).stoneSpectrum S B).operator v q)
    (hDrift : Amplitude (weightAmp (labelWeight 1)
      (configuration ((dilationFrame hL).symm
        ((A.form (shift (dilate L f))).drift (-1 / c.hbar)))))) :
    Graph ((generators A S B (dilate L f)).1).operator
      (S.scaling L v) (S.scaling L (a + (-1 / c.hbar) • q)) := by
  let g := dilate L f
  let τ : ℝ := -1 / c.hbar
  let P := A.form (shift g)
  let Q := P.quadraticPart.pullback (dilationFrame hL)
  let d := (dilationFrame hL).symm (P.drift τ)
  let u (t : ℝ) := Q.action S B (τ*t) v
  let V (t : ℝ) := S.displacement (t • f)
  let D (t : ℝ) := S.displacement (t^2 • configuration d)
  let e (t : ℝ) := wave τ (t^3 * P.r)
  have hg : Amplitude g := dilate_valid hL hf
  have hd : Amplitude (configuration d) := config_valid d
  have hw (t : ℝ) : Amplitude (weightAmp (labelWeight 1) (t^2 • configuration d)) := by
    rw [weightAmp_real_smul]
    exact line_valid hDrift _
  have hSquare : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa [pow_two] using (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
  have hDw : HasDerivAt (fun t : ℝ => ampLp (weightAmp (labelWeight 1)
      (t^2 • configuration d))) 0 0 := by
    have h := hSquare.smul_const (ampLp (weightAmp (labelWeight 1) (configuration d)))
    refine (by simpa only [zero_smul] using h : HasDerivAt
      (fun t : ℝ => t^2 • ampLp (weightAmp (labelWeight 1) (configuration d))) 0 0).congr_of_eventuallyEq ?_
    filter_upwards with t
    rw [weightAmp_real_smul, ampLp_real_smul (show Amplitude
      (weightAmp (labelWeight 1) (configuration d)) from hDrift)]
  have hD : HasDerivAt (fun t => D t v) 0 0 :=
    displacement_stationary_deriv S c.quantum (fun t => line_valid hd (t^2)) hw
      (by simp) hDw hz
  have hScale : HasDerivAt (fun t : ℝ => τ*t) τ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul τ |>.congr_deriv (by ring)
  have hu : HasDerivAt u (τ • Complex.I • q) 0 :=
    ((Q.stone_action S B).2 v q |>.mpr hq).scomp_of_eq 0 hScale (mul_zero τ).symm
  have hu0 : u 0 = v := by simp only [u, mul_zero, Q.action_zero]
  have hD0 (p : H.E) : D 0 p = p := by simp [D, S.displacement_zero]
  have hV0 (p : H.E) : V 0 p = p := by simp [V, S.displacement_zero]
  have hDV : HasDerivAt (fun t => D t (u t)) (τ • Complex.I • q) 0 := by
    have h := moving_action_derivative D
      (fun p => (ordinary_continuous S hd p).continuousAt.comp hSquare.continuousAt)
      hu (by rw [hu0]; exact hD)
    simpa only [hD0, zero_add] using h
  have hVD : HasDerivAt (fun t => V t (D t (u t)))
      (Complex.I • (a + τ • q)) 0 := by
    have h := moving_action_derivative V (fun p => (ordinary_continuous S hf p).continuousAt)
      hDV (by rw [hu0, hD0]; exact (hX.2 v a).mpr ha)
    simpa only [hV0, smul_add, smul_comm Complex.I τ] using h
  have he : HasDerivAt e 0 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul P.r).ofReal_comp
    have h' := (h.const_mul (Complex.I * (τ : ℂ))).cexp
    convert h' using 1
    · funext t
      simp only [e, wave, Complex.ofReal_mul, Complex.ofReal_pow, Pi.pow_apply]
      ring_nf
    · simp
  have he0 : e 0 = 1 := by simp [e, wave]
  have hAll := he.smul hVD
  simp only [he0, one_smul, zero_smul, add_zero] at hAll
  have hLab := Cutoffs.fixedDerivative (unitaryOp (S.scaling L)) hAll
  have hEq (t : ℝ) :
      A.W S B (t • g) (S.scaling L v) =
        S.scaling L (e t • V t (D t (u t))) := by
    let Pₜ := A.form (shift (t • g))
    have hPhase : Pₜ.r = t^3 * P.r := by
      change (A.form (shift ((t : ℂ) • g))).r = _
      rw [shift_smul t hg]
      exact (A.moment_coeff t (shift g) (shift g) (shift g)).2.2
    have hMove : Pₜ.drift τ = dilationFrame hL (t^2 • d) := by
      rw [(show Pₜ.drift τ = t^2 • P.drift τ from A.wick_drift_smul hg t τ)]
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
    have hQuad : Pₜ.quadraticPart.action S B τ (S.scaling L v) = S.scaling L (u t) := by
      rw [(show Pₜ.quadraticPart.action S B τ (S.scaling L v) =
        P.quadraticPart.action S B (τ*t) (S.scaling L v) from
        A.wick_quadratic_smul S B hg t τ (S.scaling L v))]
      exact (S.scaling L).symm_apply_eq.mp
        (P.quadraticPart.action_pullback_dilation S B hL (τ*t) v)
    have hG : dilate L (t • f) = t • g := dilate_smul_amp L (t : ℂ) f
    rw [A.W_apply]
    change S.displacement (t • g) (Pₜ.action S B τ (S.scaling L v)) = _
    rw [Pₜ.action_split S B τ, hPhase, hMove, hQuad, map_smul, ← S.scaling_M hL,
      ← hG, ← S.scaling_displacement hL (line_valid hf t), map_smul]
    change _ = wave τ (t ^ 3 * P.r) • S.scaling L
      (S.displacement (t • f) (S.displacement (t^2 • configuration d) (u t)))
    have hDisp : S.displacement (configuration (t^2 • d)) =
        S.displacement (t^2 • configuration d) :=
      S.displacement_congr (config_valid _) (line_valid hd _) (config_smul _ _)
    simp only [Sectors.M, hDisp]
  apply ((generators_spec A S B hg).1.2 _ _).mp
  change HasDerivAt (fun t : ℝ => A.W S B (t • g) (S.scaling L v))
    (Complex.I • S.scaling L (a + τ • q)) 0
  change HasDerivAt (fun t => S.scaling L (e t • V t (D t (u t))))
    (S.scaling L (Complex.I • (a + τ • q))) 0 at hLab
  rw [map_smul] at hLab
  exact hLab.congr_of_eventuallyEq (Eventually.of_forall fun t => hEq t)

end QG.Scalar.Fields
