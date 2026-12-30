import QG.Scalar.Geometry.Normalization.CalibrationMixture
import QG.Oscillator.StrongWeyl
import QG.Approximation.Symbols.Separable
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Add a positive finite classical covariance by a normal mixture of Weyl translates. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel Oscillator Approximation

variable {m : ℕ}

private abbrev half : ℝ := 1/2

private theorem weyl_symm_apply (q p : Coord m) (v : Osc m) :
    (weylCoord half q p).symm v = weylCoord half (-q) (-p) v := by
  apply (weylCoord half q p).symm_apply_eq.mpr
  rw [weylCoord_mul (show 0 < half by norm_num), add_neg_cancel, add_neg_cancel,
    weylCoord_zero, inner_neg_right, inner_neg_right, real_inner_comm q p, sub_self]
  simp [phase]

private theorem shifted_characteristic (a b q p : Coord m) (v : Osc m) :
    ⟪weylCoord half a b v, weylCoord half q p (weylCoord half a b v)⟫_ℂ =
      Complex.exp (2 * Complex.I * (⟪a,p⟫_ℝ - ⟪b,q⟫_ℝ : ℝ)) *
        ⟪v,weylCoord half q p v⟫_ℂ := by
  have hhalf : 0 < half := by norm_num
  rw [← (weylCoord half a b).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    weyl_symm_apply, weylCoord_mul hhalf q p a b, map_smul, weylCoord_mul hhalf,
    inner_smul_right, inner_smul_right, ← mul_assoc]
  rw [show -a + (q + a) = q by abel, show -b + (p + b) = p by abel]
  congr 1
  rw [phase, phase, ← Complex.exp_add]
  congr 1
  rw [inner_neg_left, inner_neg_left, inner_add_right, inner_add_right,
    real_inner_comm q b, real_inner_comm p a, real_inner_comm b a]
  push_cast
  norm_num
  ring

private abbrev Coordinates (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

private def noisePosition (u : Coordinates m) : Coord m :=
  WithLp.toLp 2 fun i => u (.inr i) / 2

private def noiseMomentum (u : Coordinates m) : Coord m :=
  WithLp.toLp 2 fun i => -u (.inl i) / 2

/-- The ordered real position and momentum label of a finite Weyl displacement. -/
def oscillatorPhaseLabel (q p : Coord m) : Coordinates m :=
  WithLp.toLp 2 (Sum.elim (fun i => q i) (fun i => p i))

private theorem oscillatorPhaseLabel_pair (u : Coordinates m) (q p : Coord m) :
    2 * (⟪noisePosition u,p⟫_ℝ - ⟪noiseMomentum u,q⟫_ℝ) = ⟪u,oscillatorPhaseLabel q p⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, oscillatorPhaseLabel, noisePosition,
    noiseMomentum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem noiseColumn_continuous (v : Osc m) :
    Continuous (fun u : Coordinates m => weylCoord half (noisePosition u) (noiseMomentum u) v) := by
  have hp : Continuous (noisePosition (m := m)) := by
    unfold noisePosition
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
    exact continuous_pi fun i => (PiLp.continuous_apply (p := 2) (β := fun _ : Fin m ⊕ Fin m => ℝ) (Sum.inr i)).div_const 2
  have hm : Continuous (noiseMomentum (m := m)) := by
    unfold noiseMomentum
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
    exact continuous_pi fun i => (PiLp.continuous_apply (p := 2) (β := fun _ : Fin m ⊕ Fin m => ℝ) (Sum.inl i)).neg.div_const 2
  let args : Coordinates m → (Coord m × Coord m) × Osc m :=
    fun u => ((noisePosition u, noiseMomentum u), v)
  have hargs : Continuous args := (hp.prodMk hm).prodMk continuous_const
  have hc := (continuous_weylCoord (n := m) half).comp hargs
  exact hc

/-- Independent classical Gaussian fluctuations add their covariance to
the input oscillator characteristic. The mixture is a normal density
on that same oscillator space, including singular classical covariance. -/
theorem exists_gaussianNoiseState (v : Osc m) (hv : ‖v‖ = 1)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hM : M.PosSemidef) :
    ∃ ρ : State (oscillatorSpace m), ∀ q p : Coord m,
      ρ.read (unitaryOp (weylCoord half q p)) =
        ⟪v,weylCoord half q p v⟫_ℂ *
          Complex.exp (-(oscillatorPhaseLabel q p ⬝ᵥ M *ᵥ oscillatorPhaseLabel q p : ℝ) / 2) := by
  let : MeasurableSpace (oscillatorSpace m).E := borel (oscillatorSpace m).E
  let : BorelSpace (oscillatorSpace m).E := ⟨rfl⟩
  let μ := multivariateGaussian (0 : Coordinates m) M
  let w (u : Coordinates m) : Osc m :=
    weylCoord half (noisePosition u) (noiseMomentum u) v
  have hw : Continuous w := noiseColumn_continuous v
  have hwM : Measurable (β := (oscillatorSpace m).E) w := by
    exact (show Continuous (Y := (oscillatorSpace m).E) w from hw).measurable
  have hn (u : Coordinates m) : ‖w u‖ = 1 :=
    ((weylCoord half (noisePosition u) (noiseMomentum u)).norm_map v).trans hv
  obtain ⟨ρ,hρ⟩ := exists_probabilityMixture (H := oscillatorSpace m) μ w hwM hn
  refine ⟨ρ, fun q p => ?_⟩
  have hc (u : Coordinates m) : ⟪w u, weylCoord half q p (w u)⟫_ℂ =
      Complex.exp ((⟪u,oscillatorPhaseLabel q p⟫_ℝ : ℂ) * Complex.I) * ⟪v,weylCoord half q p v⟫_ℂ := by
    dsimp only [w]
    rw [shifted_characteristic, ← oscillatorPhaseLabel_pair]
    push_cast
    congr 2
    ring
  rw [hρ]
  change ∫ u, ⟪w u,weylCoord half q p (w u)⟫_ℂ ∂μ = _
  simp_rw [hc]
  rw [integral_mul_const]
  change charFun μ (oscillatorPhaseLabel q p) * _ = _
  rw [charFun_multivariateGaussian hM]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [mul_comm]
  ring_nf

end QG.Scalar.Geometry.PriorGaussian
