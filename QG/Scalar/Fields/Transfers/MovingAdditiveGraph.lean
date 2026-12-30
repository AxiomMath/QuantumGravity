import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! Differentiation and exact graph translation of the diagonal
second-quantized multipliers used by the moving field frame. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem ampLp_norm_integral {f : Amp} (hf : Amplitude f) :
    ‖ampLp f‖ = Real.sqrt (∫ k : Space3, ∑ i, ‖f k i‖ ^ 2) := by
  rw [ampLp_norm hf, normAmp, pairAmp]
  change Real.sqrt (RCLike.re (∫ k : Space3, ∑ i, conj (f k i) * f k i)) = _
  rw [← integral_re (amplitude_integrable hf hf)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  change Complex.reCLM (∑ i, conj (f k i) * f k i) = ∑ i, ‖f k i‖ ^ 2
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rfl

private theorem phase_zero_label (w : Space3 → ℝ) (f : Amp) :
    sharpMomentumPhase w 0 f = f := by
  funext k
  rw [sharpMomentumPhase, waveZero, Pi.one_apply, one_smul]

/-- The diagonal one-particle group differentiates in Lebesgue L² on
the maximal first weighted amplitude graph. -/
theorem sharpMomentumPhase_hasDerivAt_zero {w : Space3 → ℝ} (hw : Measurable w)
    {f : Amp} (hf : Amplitude f) (hwf : Amplitude (weightAmp w f)) :
    HasDerivAt (fun t => ampLp (sharpMomentumPhase w t f))
      (ampLp (Complex.I • weightAmp w f)) 0 := by
  let Y := Complex.I • weightAmp w f
  let R (t : ℝ) := (t⁻¹ : ℂ) • (sharpMomentumPhase w t f - f) - Y
  have hY : Amplitude Y := amplitude_smul _ hwf
  have hR (t : ℝ) : Amplitude (R t) :=
    amplitude_sub (amplitude_smul _ (amplitude_sub (sharpMomentumPhase_valid hw t hf) hf)) hY
  have hRep (t : ℝ) (k : Space3) (i : Component) :
      R t k i = (quotientWave t (w k) - Complex.I * (w k : ℂ)) * f k i := by
    simp only [R, Y, sharpMomentumPhase, quotientWave, weightAmp,
      Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Complex.ofReal_inv]
    ring
  have hP (k : Space3) (i : Component) : Tendsto (fun t => R t k i)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simp_rw [hRep]
    simpa only [Pi.smul_apply, smul_eq_mul, freq, sub_self, zero_mul] using
      ((quotientLimit (w k)).sub_const (Complex.I * (w k : ℂ))).mul_const (f k i)
  have hPrice (t : ℝ) (k : Space3) (i : Component) :
      ‖R t k i‖ ≤ 2 * ‖weightAmp w f k i‖ := by
    rw [hRep, norm_mul]
    have h := (norm_sub_le (quotientWave t (w k)) (Complex.I * (w k : ℂ))).trans
      (add_le_add_left (quotientBound t (w k)) _)
    have h' : ‖quotientWave t (w k) - Complex.I * (w k : ℂ)‖ ≤ 2 * ‖(w k : ℂ)‖ := by
      simpa only [norm_mul, Complex.norm_I, one_mul, freq, two_mul] using h
    exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans_eq (by
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc])
  have hLimit : Tendsto (fun t => ∫ k : Space3, ∑ i, ‖R t k i‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    suffices Tendsto (fun t => ∫ k : Space3, ∑ i, ‖R t k i‖ ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ _ : Space3, (0 : ℝ))) by simpa only [integral_zero] using this
    apply tendsto_integral_filter_of_dominated_convergence
      (fun k : Space3 => ∑ i, 4 * ‖weightAmp w f k i‖ ^ 2)
    · exact Eventually.of_forall fun t => by
        convert (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
          (sqInt ((hR t).1 i)).aestronglyMeasurable) using 1
        funext k
        rw [Finset.sum_apply]
    · exact Eventually.of_forall fun t => ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (‖R t k i‖))]
        exact Finset.sum_le_sum fun i _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (hPrice t k i) 2).trans_eq (by ring)
    · exact integrable_finsetSum _ fun i _ => (sqInt (hwf.1 i)).const_mul 4
    · exact ae_of_all _ fun k => by
        simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun i _ => (hP k i).norm.pow 2
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hEq (t : ℝ) : ampLp (R t) =
      t⁻¹ • (ampLp (sharpMomentumPhase w t f) - ampLp f) - ampLp Y := by
    have hDiff := amplitude_sub (sharpMomentumPhase_valid hw t hf) hf
    dsimp only [R]
    rw [ampLp_sub (amplitude_smul _ hDiff) hY, ampLp_smul _ hDiff,
      ampLp_sub (sharpMomentumPhase_valid hw t hf) hf, ← Complex.ofReal_inv, Complex.coe_smul]
    rfl
  simp only [zero_add, phase_zero_label]
  change Tendsto (fun t => ‖t⁻¹ • (ampLp (sharpMomentumPhase w t f) - ampLp f) - ampLp Y‖)
    (𝓝[≠] (0 : ℝ)) (𝓝 0)
  simp only [← hEq]
  simpa only [Real.sqrt_zero] using hLimit.sqrt.congr (fun t => (ampLp_norm_integral (hR t)).symm)

variable {H : Hilbert}

/-- The additive shell multiplier on the displaced vector is the
undisplaced multiplier plus its ordinary velocity field and Weyl scalar.
Every graph is the maximal spectral graph. -/
theorem moving_phase_graph_displacement {h : ℝ} (hh : 0 < h)
    (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    {A : Spectrum H} {U : ℝ → Unitary H H} (hU : Stone A U)
    {f : Amp} (hf : Amplitude f)
    (hCov : ∀ t v, U t (S.displacement f v) =
      S.displacement (sharpMomentumPhase w t f) (U t v))
    (hf1 : Amplitude (weightAmp (labelWeight 1) f))
    (hwf : Amplitude (weightAmp w f))
    (hwf1 : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))))
    {v z e l : H.E}
    (hz : Graph ((S.fock h).energy.power 1) v z)
    (he : Graph A.operator v e)
    (hl : Graph X.operator v l) :
    Graph A.operator (S.displacement f v)
      (S.displacement f (e + l + (pairAmp f (weightAmp w f)).re • v)) := by
  let g := Complex.I • weightAmp w f
  let p (t : ℝ) := sharpMomentumPhase w t f
  have hp (t : ℝ) : Amplitude (p t) := sharpMomentumPhase_valid hw t hf
  have hpw (t : ℝ) :
      weightAmp (labelWeight 1) (p t) = sharpMomentumPhase w t (weightAmp (labelWeight 1) f) := by
    funext k i
    simp only [p, weightAmp, sharpMomentumPhase, Pi.smul_apply, smul_eq_mul]
    ring
  have hgw : weightAmp (labelWeight 1) g = Complex.I • weightAmp w (weightAmp (labelWeight 1) f) := by
    funext k i
    simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hDw : HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1) (p t)))
      (ampLp (weightAmp (labelWeight 1) g)) 0 := by
    simpa only [hpw, hgw] using sharpMomentumPhase_hasDerivAt_zero hw hf1 hwf1
  have hDer : HasDerivAt (fun t => S.displacement (p t) (U t v))
      (S.displacement f (Complex.I • e + Complex.I •
        (l + (pairAmp f g).im • v))) 0 := by
    have hu0 : U 0 v = v := by
      rw [hU.1]
      change A.bounded (wave 0) v = v
      rw [waveZero, boundedOne]
    have h :=
      marked_moving_displacement_derivative S hh hp
        (fun t => hpw t ▸ sharpMomentumPhase_valid hw t hf1)
        (amplitude_smul _ hwf) (hgw ▸ amplitude_smul _ hwf1)
        (sharpMomentumPhase_hasDerivAt_zero hw hf hwf)
        hDw ((hU.2 v e).mpr he) (by simpa only [hu0] using hz) hX (by simpa only [hu0] using hl)
    simpa only [hu0, p, phase_zero_label] using h
  have hIm : (pairAmp f g).im = (pairAmp f (weightAmp w f)).re := by
    rw [show g = Complex.I • weightAmp w f from rfl, pair_smul_right]
    simp [Complex.mul_im]
  apply (hU.2 _ _).mp
  convert hDer using 1
  · funext t
    exact hCov t v
  · rw [hIm, ← map_smul, ← smul_add, add_assoc]

theorem sharpAdditiveObservable_graph_displacement {h : ℝ} (hh : 0 < h)
    (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w) {f : Amp} (hf : Amplitude f)
    (hf1 : Amplitude (weightAmp (labelWeight 1) f))
    (hwf : Amplitude (weightAmp w f))
    (hwf1 : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))))
    {v z e l : H.E}
    (hz : Graph ((S.fock h).energy.power 1) v z)
    (he : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v e)
    (hl : Graph X.operator v l) :
    Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) (S.displacement f v)
      (S.displacement f (e + l + (pairAmp f (weightAmp w f)).re • v)) := by
  let A : Spectrum H := (sharpAdditiveObservable w hw).spectral S
  let U (t : ℝ) : Unitary H H := unitaryPhase A (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  exact moving_phase_graph_displacement hh S hw (stoneOfGroup A (U := U) fun _ _ => rfl) hf
    (fun t v => sharpAdditiveObservable_phase_covariance S hw t hf v) hf1 hwf hwf1 hX hz he hl

/-- The exact displacement of the ordinary Fock Hamiltonian on the full
first energy graph of the input. Both the linear Stone label and the
one-particle energy mean are in the original physical units. -/
theorem moving_free_graph_displacement {h : ℝ} (hh : 0 < h) (S : Sectors H)
    {f : Amp} (hf : Amplitude f)
    (hf1 : Amplitude (weightAmp (labelWeight 1) f))
    (hwf : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hwf1 : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) f)))
    {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => h * ‖k‖) f))))
    {v z e l : H.E} (hz : Graph ((S.fock h).energy.power 1) v z)
    (he : Graph (S.fock h).energy.operator v e) (hl : Graph X.operator v l) :
    Graph (S.fock h).energy.operator (S.displacement f v)
      (S.displacement f (e + l + (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re • v)) := by
  let U (t : ℝ) : Unitary H H := unitaryPhase (S.fock h).energy (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hPhase (t : ℝ) : forward h (-h * t) = wave t := by
    rw [waveForward hh]
    congr 1
    ring
  have hU : Stone (S.fock h).energy U := stoneOfGroup _ fun _ _ => rfl
  have hFlight (t : ℝ) (v : H.E) : U t v = (S.fock h).free (-h * t) v := by
    change (S.fock h).energy.bounded (wave t) v =
      (S.fock h).energy.bounded (forward h (-h * t)) v
    rw [hPhase]
  refine moving_phase_graph_displacement hh S (measurable_const.mul measurable_norm) hU hf
    (fun t v => ?_) hf1 hwf hwf1 hX hz he hl
  rw [hFlight, hFlight, S.free_displacement hh (-h * t) hf]
  congr 2
  funext k i
  change Complex.exp (-Complex.I * ((-h * t * ‖k‖ : ℝ) : ℂ)) * f k i =
    Complex.exp (Complex.I * ((t * (h * ‖k‖) : ℝ) : ℂ)) * f k i
  rw [show -Complex.I * ((-h * t * ‖k‖ : ℝ) : ℂ) =
    Complex.I * ((t * (h * ‖k‖) : ℝ) : ℂ) by push_cast; ring]

end QG.Scalar.Fields
