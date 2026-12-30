import QG.Scalar.Geometry.Normalization.PriorGaussianMoments
import QG.Boson.Joint
import QG.Boson.Motion
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Joint white-coordinate laws of the physically dilated finite prior. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {p : Prior} {n k : ℕ} {S : Tangent}

private theorem dilate_one_eq (f : Amp) : dilate 1 f = f := by
  funext q i
  simp [dilate]

private theorem dilate_dilate_inv {L : ℝ} (hL : 0 < L) (f : Amp) :
    dilate L (dilate L⁻¹ f) = f := by
  rw [dilate_compose hL (inv_pos.mpr hL), mul_inv_cancel₀ hL.ne', dilate_one_eq]

private def whiteDual (D : Difference p n S) (L : ℝ) (b : WhiteBasis) (i : Fin D.size) :
    Fin k → ℝ :=
  fun j => -readout b k (shift (dilate L (D.dir i))) j

/-- The actual finite white covariance, including the full vacuum
contribution, at any positive dilation of the signed prior. -/
def whiteCovariance (D : Difference p n S) (L : ℝ) (b : WhiteBasis) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  1 + ∑ i, D.weight i • vecMulVec (whiteDual D L b i) (whiteDual D L b i)

/-- Subtracting the vacuum coordinate covariance leaves the finite
signed rank-one sum on the actual projected shifts. -/
theorem whiteCovariance_sub_entry (D : Difference p n S) (L : ℝ) (b : WhiteBasis)
    (i j : Fin k) :
    whiteCovariance D L b k i j - (if i = j then 1 else 0) =
      ∑ l, D.weight l * (readout b k (shift (dilate L (D.dir l))) i *
        readout b k (shift (dilate L (D.dir l))) j) := by
  classical
  rw [whiteCovariance, Matrix.add_apply, Matrix.one_apply, add_sub_cancel_left, Matrix.sum_apply]
  simp [whiteDual, vecMulVec_apply, Matrix.smul_apply]

private theorem whiteDual_dot (D : Difference p n S) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (i : Fin D.size) (z : Fin k → ℝ) :
    whiteDual D L b i ⬝ᵥ z = signal (D.dir i) (dilate L⁻¹ (configuration (assemble b z))) := by
  have hf := dilate_valid hL (D.regular i).1
  unfold signal
  rw [← dilate_pair hL, dilate_dilate_inv hL, ← pair_conj (configuration _) (dilate L (D.dir i)),
    Complex.conj_im]
  rw [dotProduct]
  calc
    _ = -(∑ j, z j * readout b k (shift (dilate L (D.dir i))) j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [whiteDual]; ring
    _ = _ := by rw [← assemble_inner, shift_inner _ hf]; ring

theorem whiteCovariance_value (D : Difference p n S) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (z : Fin k → ℝ) :
    gaussian p n S (dilate L⁻¹ (configuration (assemble b z))) =
      z ⬝ᵥ whiteCovariance D L b k *ᵥ z := by
  let f := dilate L⁻¹ (configuration (assemble b z))
  have hf : Amplitude f := dilate_valid (inv_pos.mpr hL) (config_valid _)
  have hnorm : normAmp f ^ 2 = z ⬝ᵥ z := by
    apply Complex.ofReal_injective
    push_cast
    rw [← pair_norm_sq hf, ← dilate_pair hL f f]
    change pairAmp (dilate L (dilate L⁻¹ _)) (dilate L (dilate L⁻¹ _)) = _
    rw [dilate_dilate_inv hL, config_pair, assemble_square, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hD := D.square f hf
  change gaussian p n S f - normAmp f ^ 2 = _ at hD
  rw [hnorm] at hD
  have hs (i : Fin D.size) : signal (D.dir i) f = whiteDual D L b i ⬝ᵥ z :=
    (whiteDual_dot D hL b i z).symm
  simp_rw [hs] at hD
  change gaussian p n S f = _
  calc
    _ = z ⬝ᵥ z + ∑ i, D.weight i * (whiteDual D L b i ⬝ᵥ z) ^ 2 := by linarith
    _ = _ := by
      rw [whiteCovariance, add_mulVec, one_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [dotProduct_comm z, pow_two]

theorem whiteCovariance_posSemidef (D : Difference p n S) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (k : ℕ) : (whiteCovariance D L b k).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [whiteCovariance, transpose_add, transpose_one, transpose_sum, transpose_smul,
      transpose_vecMulVec]
  · intro z
    rw [show star z = z from rfl, ← whiteCovariance_value D hL b z]
    unfold gaussian
    positivity

private theorem multivariateGauss_integral {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef)
    (z : Fin k → ℝ) :
    (∫ y, gaussChar z y ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ))) =
      Complex.exp (-(z ⬝ᵥ Q *ᵥ z : ℝ) / 2) := by
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) :=
    (show Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) from
      PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
  rw [integral_map hm.aemeasurable (gaussBB z).1.aestronglyMeasurable]
  let a : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (-z)
  have h (x : EuclideanSpace ℝ (Fin k)) :
      gaussChar z x.ofLp = Complex.exp ((⟪x,a⟫_ℝ : ℂ) * Complex.I) := by
    rw [gaussChar, PiLp.inner_apply]
    congr 1
    simp only [RCLike.inner_apply', RCLike.conj_to_real]
    have hsum : (∑ i, x i * a i) = -(∑ i, z i * x i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        change x i * (-z i) = -(z i * x i)
        ring
    rw [hsum]
    push_cast
    ring
  simp_rw [h]
  change charFun (multivariateGaussian 0 Q) a = _
  rw [charFun_multivariateGaussian hQ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  change Complex.exp (-(↑((-z) ⬝ᵥ Q *ᵥ (-z)) / 2)) = _
  rw [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, neg_div]

/-- Every finite set of the actual white coordinates has the exact
centered multivariate law of the dilated prior. The same normal state
appears in its joint spectral resolution for all finite sets. -/
theorem white_prior_law {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (k : ℕ)
    (hρ : ∀ f, Amplitude f →
      ρ.read (unitaryOp (F.displacement (dilate L f))) =
        Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    QG.Witness.stateLaw ρ (F.joint b k) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (whiteCovariance D L b k)).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) := by
  apply gaussDetermines k
  intro z
  rw [← QG.Witness.readSpectral _ _ (gaussBB z),
    multivariateGauss_integral (whiteCovariance_posSemidef D hL b k)]
  let f := dilate L⁻¹ (configuration (assemble b z))
  have hpvm : (F.joint b k).bounded (gaussChar z) = unitaryOp (F.displacement (dilate L f)) := by
    ext v
    exact (F.joint_M b k z v).trans (by
      change F.displacement (configuration (assemble b z)) v = F.displacement (dilate L f) v
      rw [show dilate L f = configuration (assemble b z) from dilate_dilate_inv hL _])
  rw [hpvm, hρ f (dilate_valid (inv_pos.mpr hL) (config_valid _)),
    show gaussian p n S f = _ from whiteCovariance_value D hL b z]
  push_cast
  rw [neg_div]

end QG.Scalar.Geometry.PriorGaussian
