import QG.Scalar.Measurements.Area.Synthesis.WhiteLinear
import QG.Scalar.Measurements.Area.Synthesis.WhiteCoordinates

/-! The ordinary coherent column in the real white frame. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert} {h : ℝ}

private theorem memLp_pow_of_all {g : (ℕ → ℝ) → ℂ}
    (hg : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp g p Gaussian.law) (k : ℕ) :
    MemLp (fun x => g x ^ k) 2 Gaussian.law := by
  by_cases hk : k = 0
  · simpa [hk] using (memLp_const (μ := Gaussian.law) (p := 2) (1 : ℂ))
  have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  have hk₀ : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hinf : 2 * (k : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hkt
  apply (memLp_norm_iff ((hg 2 (by norm_num)).aestronglyMeasurable.pow k)).mp
  simpa only [Pi.pow_apply, norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast,
    ENNReal.mul_div_cancel_right hk₀ hkt] using
    (hg (2 * (k : ℝ≥0∞)) hinf).norm_rpow_div (k : ℝ≥0∞)

private theorem whiteLinear_complex_memLp (S : Sectors K) (b : WhiteBasis)
    (u : realFrameSpace) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun x => (whiteLinear b u x : ℂ)) p Gaussian.law :=
  Complex.ofRealCLM.comp_memLp' (whiteLinear_memLp S b u p hp)

private theorem gaussian_configuration_expVec_real (S : Sectors K) (b : WhiteBasis)
    (u : realFrameSpace) (t : ℝ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (S.expVec ((t : ℂ) • configuration u)) x =
      Complex.exp ((t : ℂ) * (-Complex.I * whiteLinear b u x) +
        (t : ℂ)^2 * (‖u‖ : ℂ)^2 / 2) := by
  let d : ℂ := (t : ℂ)^2 * (‖u‖ : ℂ)^2 / 2
  have hOp : S.expVec ((t : ℂ) • configuration u) = Complex.exp d • S.M (t • u) S.vac := by
    rw [← S.expVec_congr (config_valid (t • u)) (amplitude_smul _ (config_valid u)) (config_smul t u)]
    rw [Sectors.M, Sectors.vac, S.displacement_vac (config_valid _), smul_smul, ← Complex.exp_add]
    have hd : pairAmp (configuration (t • u)) (configuration (t • u)) / 2 = d := by
      rw [config_pair, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      rfl
    rw [neg_div, hd, add_neg_cancel, Complex.exp_zero, one_smul]
  rw [hOp, map_smul]
  filter_upwards [Lp.coeFn_smul (Complex.exp d) (S.gaussian b (S.M (t • u) S.vac)),
    gaussian_configuration_mul S b u t S.vac, S.gaussian_vac b] with x hSm hMul hVac
  rw [hSm, Pi.smul_apply, smul_eq_mul, hMul, hVac, Pi.one_apply, mul_one, ← Complex.exp_add]
  congr 1
  dsimp [d]
  ring

private theorem gaussian_configuration_expVec (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) (u : realFrameSpace) (z : ℂ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (S.expVec (z • configuration u)) x =
      Complex.exp (z * (-Complex.I * whiteLinear b u x) + z^2 * (‖u‖ : ℂ)^2 / 2) := by
  let g (x : ℕ → ℝ) := -Complex.I * (whiteLinear b u x : ℂ)
  have hMom := memLp_pow_of_all (g := g) fun p hp =>
    (whiteLinear_complex_memLp S b u p hp).const_mul (-Complex.I)
  have hReads (k : ℕ) :
      let z : ℂ := 1 / ((k : ℂ)+1)
      ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • configuration u)) x =
        Complex.exp (z * 1 * g x - (z * 1)^2 * (-(‖u‖ : ℂ)^2) / 2) := by
    dsimp only
    rw [hVec (amplitude_smul _ (config_valid u))]
    have he : (1 / ((k : ℂ)+1)) = ((1 / ((k : ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
    rw [he]
    simpa only [g, mul_one, mul_neg, neg_div, sub_neg_eq_add] using
      gaussian_configuration_expVec_real S b u (1 / ((k : ℝ)+1))
  have hAll := gaussian_expVec_of_white_generating F S b (config_valid u) 1
    (-(‖u‖ : ℂ)^2) g hMom hReads z
  rw [hVec (amplitude_smul _ (config_valid u))] at hAll
  simpa only [g, Complex.ofReal_one, mul_one, mul_neg, neg_div, sub_neg_eq_add] using hAll

private theorem gaussian_white_pair_expVec_real (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) (u v : realFrameSpace) (t : ℝ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b
      (S.expVec ((t : ℂ) • (configuration u + Complex.I • configuration v))) x =
      Complex.exp ((t : ℂ) * (-Complex.I * (whiteLinear b u x + Complex.I * whiteLinear b v x)) +
        (t : ℂ)^2 * ((‖u‖ : ℂ)^2 - (‖v‖ : ℂ)^2 + 2 * Complex.I * (⟪u,v⟫_ℝ : ℂ)) / 2) := by
  let a := configuration (t • u)
  let d := ((t : ℂ) * Complex.I) • configuration v
  let c : ℂ := (t : ℂ)^2 * (‖u‖ : ℂ)^2 / 2 + (t : ℂ)^2 * Complex.I * (⟪u,v⟫_ℝ : ℂ)
  have ha : Amplitude a := config_valid _
  have hd : Amplitude d := amplitude_smul _ (config_valid v)
  have hAmp : (t : ℂ) • (configuration u + Complex.I • configuration v) =ᵐ[volume] a + d := by
    rw [smul_add, smul_smul]
    exact (config_smul t u).symm.add EventuallyEq.rfl
  have hPair : pairAmp a a / 2 + pairAmp a d = c := by
    rw [realFrame_pair_congr (config_smul t u) (config_smul t u),
      realFrame_pair_congr (config_smul t u) (EventuallyEq.rfl : d =ᵐ[volume] d)]
    simp only [d, pair_smul_left, pair_smul_right, config_pair, real_inner_self_eq_norm_sq,
      Complex.conj_ofReal, c]
    push_cast
    ring
  have hOp : S.expVec ((t : ℂ) • (configuration u + Complex.I • configuration v)) =
      Complex.exp c • S.M (t • u) (S.expVec d) := by
    rw [S.expVec_congr (amplitude_smul _ (amplitude_add (config_valid u)
      (amplitude_smul _ (config_valid v)))) (amplitude_add ha hd) hAmp]
    change S.expVec (a+d) = Complex.exp c • S.displacement a (S.expVec d)
    rw [S.ordinary ha hd, smul_smul, shiftCoeff, ← Complex.exp_add, ← hPair]
    rw [show pairAmp a a / 2 + pairAmp a d + (-pairAmp a a / 2 - pairAmp a d) = 0 by ring]
    rw [Complex.exp_zero, one_smul]
  rw [hOp, map_smul]
  filter_upwards [Lp.coeFn_smul (Complex.exp c) (S.gaussian b (S.M (t • u) (S.expVec d))),
    gaussian_configuration_mul S b u t (S.expVec d),
    gaussian_configuration_expVec F S hVec b v ((t : ℂ) * Complex.I)] with x hSm hMul hImag
  rw [hSm, Pi.smul_apply, smul_eq_mul, hMul, hImag, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  dsimp only [c]
  linear_combination ((t : ℂ)^2 * (‖v‖ : ℂ)^2 / 2) * Complex.I_sq

/-- The normalized linear field whose ordinary powers supply the coherent
occupation columns. Both arguments of the real white process are the
actual scalar-rotated coordinates of the amplitude. -/
def whiteMonomialCoordinate (b : WhiteBasis) (f : Amp) (hf : Amplitude f) (r : ℝ)
    (x : ℕ → ℝ) : ℂ :=
  -Complex.I * (whiteLinear b (whiteReal f hf) x +
    Complex.I * whiteLinear b (whiteImag f hf) x) / (r : ℂ)

theorem whiteMonomialCoordinate_memLp (S : Sectors K) (b : WhiteBasis) {f : Amp}
    (hf : Amplitude f) (r : ℝ) (k : ℕ) :
    MemLp (fun x => whiteMonomialCoordinate b f hf r x ^ k) 2 Gaussian.law := by
  apply memLp_pow_of_all
  intro p hp
  have hu := whiteLinear_complex_memLp S b (whiteReal f hf) p hp
  have hv := whiteLinear_complex_memLp S b (whiteImag f hf) p hp
  change MemLp (fun x => -Complex.I * ((whiteLinear b (whiteReal f hf) x : ℂ) +
    Complex.I * whiteLinear b (whiteImag f hf) x) / (r : ℂ)) p Gaussian.law
  simpa only [Pi.add_apply, div_eq_mul_inv] using
    ((hu.add (hv.const_mul Complex.I)).const_mul (-Complex.I)).mul_const (r : ℂ)⁻¹

/-- On the actual Segal carrier, the ordinary exponential vector has
the coherent generating function for the two real white coordinates. -/
theorem gaussian_white_expVec_real (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec ((t : ℂ) • f)) x =
      Complex.exp ((t : ℂ) * r * whiteMonomialCoordinate b f hf r x -
        ((t : ℂ) * r)^2 * whiteCovariance (whiteReal f hf) (whiteImag f hf) r / 2) := by
  have hAmp : Amplitude (configuration (whiteReal f hf) +
      Complex.I • configuration (whiteImag f hf)) :=
    amplitude_add (config_valid _) (amplitude_smul _ (config_valid _))
  rw [hVec (amplitude_smul _ hf), S.expVec_congr (amplitude_smul _ hf) (amplitude_smul _ hAmp)
    ((whiteCoordinates_decompose hf).const_smul (t : ℂ))]
  filter_upwards [gaussian_white_pair_expVec_real F S hVec b (whiteReal f hf)
    (whiteImag f hf) t] with x hx
  rw [hx]
  congr 1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [whiteMonomialCoordinate, whiteCovariance]
  field_simp
  ring

private theorem gaussian_white_expVec_seq (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    let z : ℂ := 1 / ((k : ℂ)+1)
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • f)) x =
      Complex.exp (z * r * whiteMonomialCoordinate b f hf r x -
        (z * r)^2 * whiteCovariance (whiteReal f hf) (whiteImag f hf) r / 2) := by
  dsimp only
  have he : (1 / ((k : ℂ)+1)) = ((1 / ((k : ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
  rw [he]
  exact gaussian_white_expVec_real F S hVec b hf hr (1 / ((k : ℝ)+1))

/-- The concrete ordinary white generating function on the entire complex
line through an amplitude. -/
theorem gaussian_white_expVec (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • f)) x =
      Complex.exp (z * r * whiteMonomialCoordinate b f hf r x -
        (z * r)^2 * whiteCovariance (whiteReal f hf) (whiteImag f hf) r / 2) :=
  gaussian_expVec_of_white_generating F S b hf r _ _
    (whiteMonomialCoordinate_memLp S b hf r) (gaussian_white_expVec_seq F S hVec b hf hr) z

/-- Exact occupation readback with the original Fock number projection
and the concrete ordinary white coordinate. -/
theorem occupation_white_readback (F : Fock K h) (S : Sectors K)
    (hVec : ∀ {f}, Amplitude f → F.expVec f = S.expVec f)
    (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    S.gaussian b (F.number.P {(n : ℝ)} (F.expVec f)) =
      ∑ j ∈ Finset.range (n/2+1),
        wickOccupationCoefficient r (whiteCovariance (whiteReal f hf) (whiteImag f hf) r) n j •
          sqRep Gaussian.law (fun x => whiteMonomialCoordinate b f hf r x ^ (n-2*j)) :=
  occupation_white_readback_of_generating F S b hf r _ _
    (whiteMonomialCoordinate_memLp S b hf r) (gaussian_white_expVec_seq F S hVec b hf hr) n

end QG.Scalar.Measurements.Area.Synthesis
