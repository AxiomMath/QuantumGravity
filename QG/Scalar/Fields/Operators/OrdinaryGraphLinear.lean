import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Real linear combinations of ordinary Stone columns on their common
maximal domain. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

variable {H : Hilbert} (S : Sectors H)

theorem ordinary_graph_real_smul {f : Amp} (a : ℝ) {X Y : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • (a • f))))
    {v y : H.E} (hy : Graph X.operator v y) :
    Graph Y.operator v (a • y) := by
  have hClock : HasDerivAt (fun t : ℝ => t*a) a 0 :=
    by simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const a
  have hx : HasDerivAt (fun t => S.displacement (t • f) v) (Complex.I • y) (0*a) :=
    by simpa only [zero_mul] using (hX.2 v y).mpr hy
  have hd := hx.scomp 0 hClock
  change HasDerivAt (fun t => S.displacement ((t*a) • f) v) (a • (Complex.I • y)) 0 at hd
  apply (hY.2 _ _).mp
  simpa only [mul_smul, smul_comm a Complex.I] using hd

theorem ordinary_graph_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {X Y Z : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • g)))
    (hZ : Stone Z (fun t => S.displacement (t • (f+g))))
    {v y z : H.E} (hy : Graph X.operator v y) (hz : Graph Y.operator v z) :
    Graph Z.operator v (y+z) := by
  let F (t : ℝ) := S.displacement (t • f)
  let G (t : ℝ) := S.displacement (t • g)
  let p (t : ℝ) := Complex.exp (Complex.I * ((t^2 * (pairAmp f g).im : ℝ) : ℂ))
  have hd := response_moving_clock_deriv F (fun u => (ordinary_continuous S hf u).continuousAt)
    ((hY.2 v z).mpr hz) (by
      change HasDerivAt (fun t => F t (G 0 v)) (Complex.I • y) 0
      simpa only [G, zero_smul, S.displacement_zero] using (hX.2 v y).mpr hy)
  have hdP : HasDerivAt p 0 0 := by
    simpa [p, pow_two] using
        ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (pairAmp f g).im).ofReal_comp.const_mul
          Complex.I).cexp
  have hP := hdP.smul hd
  have he (t : ℝ) : p t • F t (G t v) = S.displacement (t • (f+g)) v := by
    dsimp only [F,G]
    rw [S.displacement_mul (line_valid hf t) (line_valid hg t), smul_smul, smul_add]
    have hPair : (pairAmp (t • f) (t • g)).im = t^2 * (pairAmp f g).im := by
      change (pairAmp ((t : ℂ) • f) ((t : ℂ) • g)).im = _
      rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
        ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
    dsimp only [p]
    rw [ordinaryPhase, hPair, ← Complex.exp_add]
    rw [show Complex.I * ((t^2 * (pairAmp f g).im : ℝ) : ℂ) +
      -Complex.I * ((t^2 * (pairAmp f g).im : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  apply (hZ.2 _ _).mp
  change HasDerivAt (fun t => p t • F t (G t v)) _ 0 at hP
  have hdZ := hP.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)
  simpa only [p, zero_pow (by decide : 2 ≠ 0), zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, zero_smul, F, S.displacement_zero, add_zero, smul_add] using hdZ

end QG.Scalar.Fields
