import QG.Scalar.Geometry.Normalization.PriorGaussianCarrier
import QG.Scalar.Geometry.Normalization.PriorGaussianKernel
import QG.Scalar.Geometry.Normalization.PriorGaussianUncertainty

/-! The prescribed covariance matrix on the physical finite carrier. -/

noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration DifferenceProof

abbrev PhaseIndex (m : ℕ) := Fin m ⊕ Fin m

abbrev PhaseLabel (m : ℕ) := PhaseIndex m → ℝ

variable {p : Prior} {n m : ℕ} {S : Tangent}

def complexLabel (z : PhaseLabel m) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => ⟨z (.inl i), z (.inr i)⟩

@[simp] theorem complexLabel_apply_re (z : PhaseLabel m) (i : Fin m) :
    (complexLabel z i).re = z (.inl i) := rfl

@[simp] theorem complexLabel_apply_im (z : PhaseLabel m) (i : Fin m) :
    (complexLabel z i).im = z (.inr i) := rfl

theorem complexLabel_sub (z t : PhaseLabel m) :
    complexLabel (z-t) = complexLabel z - complexLabel t := by
  ext i; rfl

def realLabel (z : EuclideanSpace ℂ (Fin m)) : PhaseLabel m :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

@[simp] theorem complexLabel_realLabel (z : EuclideanSpace ℂ (Fin m)) :
    complexLabel (realLabel z) = z := by ext i; rfl

theorem complexLabel_inner_im (z t : PhaseLabel m) :
    (⟪complexLabel z, complexLabel t⟫_ℂ).im =
      z ⬝ᵥ positionMomentumJ *ᵥ t := by
  rw [PiLp.inner_apply, Complex.im_sum]
  simp only [RCLike.inner_apply', Complex.mul_im, Complex.conj_re,
    Complex.conj_im, complexLabel_apply_re, complexLabel_apply_im]
  rw [show t = Sum.elim (fun i => t (.inl i)) (fun i => t (.inr i)) from (Sum.elim_comp_inl_inr t).symm,
    positionMomentumJ, fromBlocks_mulVec, zero_mulVec, one_mulVec, neg_mulVec, one_mulVec,
    zero_mulVec, zero_add, add_zero, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  ring

theorem complexLabel_norm_sq (z : PhaseLabel m) :
    ‖complexLabel z‖ ^ 2 = z ⬝ᵥ z := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply]
  change (∑ i, ⟪complexLabel z i, complexLabel z i⟫_ℂ).re = _
  rw [Complex.re_sum, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply', Complex.mul_re, Complex.conj_re,
    Complex.conj_im, complexLabel_apply_re, complexLabel_apply_im]
  ring

variable (D : Difference p n S) (b : OrthonormalBasis (Fin m) ℂ (carrier D))

/-- Each coordinate has its actual amplitude representative in the smooth
finite span of the signed covariance directions. -/
def ampLabel (z : PhaseLabel m) : Amp :=
  (carrier_regular_rep D (b.repr.symm (complexLabel z)).property).choose

theorem ampLabel_regular (z : PhaseLabel m) : ampLabel D b z ∈ regularDirections :=
  (carrier_regular_rep D (b.repr.symm (complexLabel z)).property).choose_spec.1

theorem ampLabel_valid (z : PhaseLabel m) : Amplitude (ampLabel D b z) :=
  (mem_regular.mp (ampLabel_regular D b z)).1

theorem ampLp_ampLabel (z : PhaseLabel m) :
    ampLp (ampLabel D b z) = (b.repr.symm (complexLabel z) : RealFrameAmbient) :=
  (carrier_regular_rep D (b.repr.symm (complexLabel z)).property).choose_spec.2

theorem ampLabel_inner (z t : PhaseLabel m) :
    pairAmp (ampLabel D b z) (ampLabel D b t) = ⟪complexLabel z,complexLabel t⟫_ℂ := by
  rw [← ampLp_inner (ampLabel_valid D b z) (ampLabel_valid D b t), ampLp_ampLabel,
    ampLp_ampLabel]
  exact b.repr.symm.inner_map_map _ _

theorem ampLabel_continuous : Continuous (fun z => ampLp (ampLabel D b z)) := by
  simp_rw [ampLp_ampLabel]
  apply continuous_subtype_val.comp
  apply b.repr.symm.continuous.comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℂ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun z : PhaseLabel m => Complex.equivRealProdCLM.symm (z (.inl i), z (.inr i)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply (Sum.inl i : PhaseIndex m)).prodMk (continuous_apply (Sum.inr i : PhaseIndex m)))

private def directionDual (i : Fin D.size) : PhaseLabel m :=
  let w := realLabel (b.repr ⟨ampLp (D.dir i), Submodule.subset_span ⟨i,rfl⟩⟩)
  fun j => 2 * (w ᵥ* positionMomentumJ) j

private theorem directionDual_dot (i : Fin D.size) (z : PhaseLabel m) :
    directionDual D b i ⬝ᵥ z = signal (D.dir i) (ampLabel D b z) := by
  unfold directionDual signal
  rw [show (fun j => 2 * _) = (2 : ℝ) • (_ ᵥ* positionMomentumJ) by rfl,
    smul_dotProduct, ← dotProduct_mulVec, ← complexLabel_inner_im,
    complexLabel_realLabel, ← ampLp_inner (D.regular i).1 (ampLabel_valid D b z),
    ampLp_ampLabel]
  have hb := b.repr.inner_map_map
    ⟨ampLp (D.dir i), Submodule.subset_span ⟨i,rfl⟩⟩ (b.repr.symm (complexLabel z))
  rw [b.repr.apply_symm_apply] at hb
  rw [hb, smul_eq_mul]
  rfl


def finiteCovariance : Matrix (PhaseIndex m) (PhaseIndex m) ℝ :=
  1 + ∑ i, D.weight i • vecMulVec (directionDual D b i) (directionDual D b i)

theorem finiteCovariance_transpose : (finiteCovariance D b)ᵀ = finiteCovariance D b := by
  simp only [finiteCovariance, transpose_add, transpose_one, transpose_sum, transpose_smul,
    transpose_vecMulVec]

/-- This covariance evaluates the prescribed prior, including its signed
part, on each physical amplitude of the carrier. -/
theorem finiteCovariance_value {f : Amp} (hf : Amplitude f) (z : PhaseLabel m)
    (hz : ampLp f = ampLp (ampLabel D b z)) :
    gaussian p n S f = z ⬝ᵥ finiteCovariance D b *ᵥ z := by
  have hnorm : normAmp f ^ 2 = z ⬝ᵥ z := by
    rw [← ampLp_norm hf, hz, ampLp_ampLabel]
    change ‖b.repr.symm (complexLabel z)‖ ^ 2 = _
    rw [b.repr.symm.norm_map, complexLabel_norm_sq]
  have hs (i : Fin D.size) : signal (D.dir i) f = signal (D.dir i) (ampLabel D b z) := by
    rw [signal, signal, ← ampLp_inner (D.regular i).1 hf, hz,
      ampLp_inner (D.regular i).1 (ampLabel_valid D b z)]
  have hD := D.square f hf
  simp_rw [hs, ← directionDual_dot] at hD
  rw [hnorm] at hD
  calc
    _ = z ⬝ᵥ z + ∑ i, D.weight i * (directionDual D b i ⬝ᵥ z)^2 := by linarith
    _ = _ := by
      rw [finiteCovariance, add_mulVec, one_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change D.weight i * _ = D.weight i * ((directionDual D b i ⬝ᵥ z) * (z ⬝ᵥ directionDual D b i))
      rw [dotProduct_comm z, pow_two]

private theorem ampLabel_difference (z t : PhaseLabel m) :
    ampLp (ampLabel D b z - ampLabel D b t) = ampLp (ampLabel D b (z - t)) := by
  rw [ampLp_sub (ampLabel_valid D b z) (ampLabel_valid D b t), ampLp_ampLabel, ampLp_ampLabel,
    ampLp_ampLabel, complexLabel_sub, map_sub]
  rfl

/-- The actual finite covariance on a stage satisfies the quantum
uncertainty inequality in the same orthonormal carrier coordinates. -/
theorem finiteCovariance_uncertainty {H : Hilbert} (F : Sectors H) :
    (complexify (finiteCovariance D b) + Complex.I • complexify positionMomentumJ).PosSemidef := by
  apply positionMomentum_uncertainty_of_weylKernel (finiteCovariance_transpose D b)
  intro z
  convert characteristic_positive p n S F (fun i => ampLabel D b (z i))
    (fun i => ampLabel_valid D b (z i)) using 1
  ext i j
  simp only [gaussianWeylKernel, Matrix.of_apply, gaussianWeylExponent, ampLabel_inner,
    complexLabel_inner_im, finiteCovariance_value D b
      (amplitude_sub (ampLabel_valid D b (z j)) (ampLabel_valid D b (z i))) (z j-z i)
      (ampLabel_difference D b (z j) (z i))]

end QG.Scalar.Geometry.PriorGaussian
