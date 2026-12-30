import QG.Scalar.Laboratory.Resets.PathResetCoordinateChart
import QG.Scalar.Fields.Operators.PlaneVacuum

/-! The normalized ordinary Weyl action of a finite white prefix. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel Boson Approximation Oscillator Fields

variable {n : ℕ}

private def whiteSqrt : ℝ := (Real.sqrt 2)⁻¹

private theorem whiteSqrt_sq : whiteSqrt ^ 2 = (2 : ℝ)⁻¹ := by
  rw [whiteSqrt, inv_pow, Real.sq_sqrt (by norm_num)]

/-- The finite real and imaginary coordinates use the variance-one white
law. In Lebesgue oscillator coordinates the position has a factor
`sqrt 2` and the momentum has the opposite sign. -/
def resetPlaneAmplitude (b : WhiteBasis) (z : PhaseSpace n) : Amp :=
  (-(whiteSqrt : ℂ)) • configuration (assemble b (WithLp.ofLp z.snd)) +
    (Complex.I * (whiteSqrt : ℂ)) • configuration (assemble b (WithLp.ofLp z.fst))

theorem resetPlaneAmplitude_valid (b : WhiteBasis) (z : PhaseSpace n) :
    Amplitude (resetPlaneAmplitude b z) :=
  amplitude_add (amplitude_smul _ (config_valid _)) (amplitude_smul _ (config_valid _))

private theorem resetPlaneAmplitude_zero (b : WhiteBasis) :
    resetPlaneAmplitude b (0 : PhaseSpace n) =ᵐ[volume] 0 := by
  have h : assemble b (0 : Fin n → ℝ) = 0 := by simp [Boson.assemble]
  unfold resetPlaneAmplitude
  change _ • configuration (assemble b (0 : Fin n → ℝ)) +
    _ • configuration (assemble b (0 : Fin n → ℝ)) =ᵐ[volume] _
  rw [h]
  simpa only [smul_zero, add_zero] using
    (config_zero.const_smul (-(whiteSqrt : ℂ))).add
      (config_zero.const_smul (Complex.I * (whiteSqrt : ℂ)))

private theorem resetPlaneAmplitude_add (b : WhiteBasis) (z w : PhaseSpace n) :
    resetPlaneAmplitude b (z + w) =ᵐ[volume] resetPlaneAmplitude b z + resetPlaneAmplitude b w := by
  let q := fun z : PhaseSpace n => WithLp.ofLp z.fst
  let p := fun z : PhaseSpace n => WithLp.ofLp z.snd
  change _ • configuration (assemble b (p z + p w)) +
    _ • configuration (assemble b (q z + q w)) =ᵐ[volume] _
  rw [assemble_add, assemble_add]
  refine ((config_add _ _).const_smul (-(whiteSqrt : ℂ)) |>.add
    ((config_add _ _).const_smul (Complex.I * (whiteSqrt : ℂ)))).trans ?_
  exact EventuallyEq.of_eq (by simp only [smul_add, resetPlaneAmplitude, q, p]; abel)

private theorem resetPlane_read_inner (b : WhiteBasis) (v w : Coord n) :
    ⟪assemble b (WithLp.ofLp v), assemble b (WithLp.ofLp w)⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [assemble_inner, readout_assemble, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The real part is the oscillator inner product divided by two. The
imaginary part is the exact normalized symplectic pairing divided by two. -/
theorem resetPlaneAmplitude_pair (b : WhiteBasis) (z w : PhaseSpace n) :
    pairAmp (resetPlaneAmplitude b z) (resetPlaneAmplitude b w) =
      (⟪z,w⟫_ℝ : ℂ) / 2 + Complex.I * (⟪quarter z,w⟫_ℝ : ℂ) / 2 := by
  unfold resetPlaneAmplitude
  rw [pair_add_left (amplitude_smul _ (config_valid _)) (amplitude_smul _ (config_valid _))
      (amplitude_add (amplitude_smul _ (config_valid _)) (amplitude_smul _ (config_valid _)))]
  simp only [pair_smul_left]
  rw [pair_add_right (amplitude_smul _ (config_valid _)) (amplitude_smul _ (config_valid _))
      (config_valid _), pair_add_right (amplitude_smul _ (config_valid _))
      (amplitude_smul _ (config_valid _)) (config_valid _)]
  simp only [pair_smul_right, config_pair, resetPlane_read_inner, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, WithLp.prod_inner_apply, Complex.ofReal_add]
  change _ = _ / 2 + Complex.I * (↑⟪-z.snd,w.fst⟫_ℝ + ↑⟪z.fst,w.snd⟫_ℝ) / 2
  rw [inner_neg_left, Complex.ofReal_neg]
  have h : (whiteSqrt : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [← Complex.ofReal_pow, whiteSqrt_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  conv_lhs => ring_nf
  rw [Complex.I_sq, h]
  unfold WithLp.fst WithLp.snd
  ring

private theorem resetPlane_l2_continuous (b : WhiteBasis) :
    Continuous (fun z : PhaseSpace n => ampLp (resetPlaneAmplitude b z)) := by
  have ha : Continuous (fun u : Coord n => assemble b (WithLp.ofLp u)) := by
    unfold Boson.assemble
    exact continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous.smul continuous_const
  have hq : Continuous (fun z : PhaseSpace n => ampLp (configuration (assemble b (WithLp.ofLp z.fst)))) := (config_isometry.continuous.comp ha).comp
    (WithLp.continuous_fst 2 (Coord n) (Coord n))
  have hp : Continuous (fun z : PhaseSpace n => ampLp (configuration (assemble b (WithLp.ofLp z.snd)))) := (config_isometry.continuous.comp ha).comp
    (WithLp.continuous_snd 2 (Coord n) (Coord n))
  simp only [resetPlaneAmplitude, ampLp_add (amplitude_smul _ (config_valid _))
    (amplitude_smul _ (config_valid _)), ampLp_smul _ (config_valid _)]
  exact (hp.const_smul (-(whiteSqrt : ℂ))).add (hq.const_smul (Complex.I * (whiteSqrt : ℂ)))

variable {H : Hilbert}

/-- The ordinary physical coherent displacement on the finite real prefix. -/
def resetOrdinaryPlane (S : Sectors H) (b : WhiteBasis) (n : ℕ) : PlaneAction H n where
  W z := S.displacement (resetPlaneAmplitude b z)
  zero v := by
    rw [S.displacement_congr (resetPlaneAmplitude_valid b _) zero_amplitude
      (resetPlaneAmplitude_zero b), S.displacement_zero]
  cont v := continuous_iff_continuousAt.mpr fun z =>
    S.displacement_tendsto (fun w => resetPlaneAmplitude_valid b w)
      (resetPlaneAmplitude_valid b z) (resetPlane_l2_continuous b |>.continuousAt) v
  mul z w v := by
    rw [S.displacement_mul (resetPlaneAmplitude_valid b z) (resetPlaneAmplitude_valid b w),
      S.displacement_congr (amplitude_add (resetPlaneAmplitude_valid b z) (resetPlaneAmplitude_valid b w))
        (resetPlaneAmplitude_valid b _) (resetPlaneAmplitude_add b z w).symm]
    congr 1
    simp [ordinaryPhase, resetPlaneAmplitude_pair, QG.phase, Complex.add_im, Complex.mul_im]
    congr 1
    ring

/-- The full ordinary vacuum restricts to the exact finite Gaussian vacuum
in this chart, retaining arbitrary outside Fock multiplicity. -/
theorem resetOrdinaryPlane_vacuum (S : Sectors H) (b : WhiteBasis) (z : PhaseSpace n) :
    ⟪S.vac, (resetOrdinaryPlane S b n).W z S.vac⟫_ℂ = (weightG 1 z : ℂ) := by
  change ⟪S.expVec 0, S.displacement (resetPlaneAmplitude b z) (S.expVec 0)⟫_ℂ = _
  rw [S.displacement_expect (resetPlaneAmplitude_valid b z), resetPlaneAmplitude_pair,
    quarter_diag, real_inner_self_eq_norm_sq, weightG_cast]
  congr 1
  norm_num [temp]
  ring

open private resetPrefixAssemble from QG.Scalar.Laboratory.Resets.PathResetCoordinateChart

/-- Convert white quadratures to the standard Lebesgue oscillator units
for the variance-one coordinate law. -/
def resetPlanePoint (b : WhiteBasis) (n : ℕ) (f : Amp) : PhaseSpace n :=
  WithLp.toLp 2 (whiteSqrt • WithLp.toLp 2 (readout b n (shift f)),
    (-Real.sqrt 2) • WithLp.toLp 2 (readout b n (resetMomentum f)))

/-- The chart recovers the original amplitude whenever the prefix contains
both white quadratures. Equality is in momentum Lebesgue measure. -/
theorem resetPlaneAmplitude_recovers (b : WhiteBasis) (n : ℕ) {f : Amp}
    (hf : Amplitude f)
    (hq : shift f ∈ Submodule.span ℝ (b '' Set.Iio n))
    (hp : resetMomentum f ∈ Submodule.span ℝ (b '' Set.Iio n)) :
    resetPlaneAmplitude b (resetPlanePoint b n f) =ᵐ[volume] f := by
  have hrestore (t : ℝ) {u : realFrameSpace}
      (hu : u ∈ Submodule.span ℝ (b '' Set.Iio n)) :
      assemble b (WithLp.ofLp (t • WithLp.toLp 2 (readout b n u) : Coord n)) = t • u := by
    change resetPrefixAssemble b n (t • WithLp.toLp 2 (readout b n u)) = _
    rw [map_smul]
    change t • project b n u = _
    rw [(resetWhiteSpan_project b le_rfl hu).1]
  have hi := reset_white_decomposition hf
  change _ • configuration (assemble b (WithLp.ofLp ((-Real.sqrt 2) •
    WithLp.toLp 2 (readout b n (resetMomentum f)) : Coord n))) +
    _ • configuration (assemble b (WithLp.ofLp (whiteSqrt •
      WithLp.toLp 2 (readout b n (shift f)) : Coord n))) =ᵐ[volume] f
  rw [hrestore _ hp, hrestore _ hq]
  refine (((config_smul _ _).const_smul (-(whiteSqrt : ℂ))).add
    ((config_smul _ _).const_smul (Complex.I * (whiteSqrt : ℂ)))).trans ?_
  have hs : (whiteSqrt : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [whiteSqrt, Complex.ofReal_inv, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : (whiteSqrt : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, whiteSqrt_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [Complex.ofReal_neg, smul_smul, neg_mul_neg, hs, one_smul,
    mul_assoc, ← pow_two, hsq]
  exact hi.symm

end QG.Scalar.Laboratory
