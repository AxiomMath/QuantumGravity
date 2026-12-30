import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarMoments
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-! Physical amplitude bounds from the scalar and inverse fourth-order TT potentials. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped BigOperators Classical SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingCauchyInverse (sliceOfPotentials)
open PressureFillingDifferentialTT (reconstruct reconstruct_fourier)
open PressureFillingWeylPhaseVolume (scalarTTProjection)
open QG.Boson.TensorTests (screenCoordinate)
open private projection_norm_le from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-- The scalar momentum term uses the inverse radial weight after taking the
square of the physical amplitude. -/
def collarScalarMomentumMomentDensity (m : ℕ) (p : Test) (k : Space3) : ℝ :=
  ‖k‖ ^ m * ‖k‖⁻¹ * ‖transformSchwartz p k‖ ^ 2

/-- The scalar momentum moment under physical Lebesgue measure. -/
def collarScalarMomentumMoment (m : ℕ) (p : Test) : ℝ :=
  ∫ k, collarScalarMomentumMomentDensity m p k

private theorem collarScalarMomentumMomentDensity_succ (m : ℕ) (p : Test) :
    collarScalarMomentumMomentDensity (m + 1) p =ᵐ[volume] collarFourierMomentDensity m p := by
  have hNonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hNonzero] with k hk
  unfold collarScalarMomentumMomentDensity collarFourierMomentDensity
  rw [pow_succ, mul_assoc (‖k‖ ^ m), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), mul_one]

/-- A positive radial moment cancels the inverse half-weight squared,
leaving the preceding ordinary Fourier moment. -/
theorem collarScalarMomentumMoment_succ (m : ℕ) (p : Test) :
    collarScalarMomentumMoment (m + 1) p = collarFourierMoment m p :=
  integral_congr_ae (collarScalarMomentumMomentDensity_succ m p)

theorem integrable_collarScalarMomentumMomentDensity (m : ℕ) (p : Test) :
    Integrable (collarScalarMomentumMomentDensity m p) volume := by
  cases m with
  | zero =>
    let f := transformSchwartz p
    have hMem : MemLp (fun k => (momentumWeight k : ℂ) * f k) 2 volume :=
      (Lp.memLp (momentumToLp f)).ae_eq (momentumToLp_coe f)
    apply (hMem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr
    refine ae_of_all _ fun k => ?_
    simp only [collarScalarMomentumMomentDensity, pow_zero, one_mul, norm_mul, mul_pow,
      Complex.norm_real, momentumWeight, positionWeight, Real.norm_of_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (norm_nonneg _), f]
  | succ m =>
    exact (integrable_collarFourierMomentDensity m p).congr (collarScalarMomentumMomentDensity_succ m p).symm

private def collarPotentialFibre (q : Test) (Q : TensorTest) (k : Space3) : Fibre :=
  Sum.elim (fun ij : Axis × Axis => (‖k‖ ^ 4 : ℝ) * transformSchwartz (Q ij.1 ij.2) k)
    (fun _ => transformSchwartz q k)

private theorem fourierSlice_eq_projection {k : Space3} (hk : k ≠ 0) (q : Test) (Q : TensorTest) :
    WithLp.toLp 2 (fourierSlice (sliceOfPotentials q Q) k) =
      (scalarTTProjection k).toEuclideanLin (WithLp.toLp 2 (collarPotentialFibre q Q k)) := by
  ext i
  change fourierSlice (sliceOfPotentials q Q) k i = ∑ j, scalarTTProjection k i j * collarPotentialFibre q Q k j
  rcases i with ⟨i,j⟩ | ⟨⟩
  · rw [fourierSlice_component]
    change transformSchwartz ((reconstruct Q).val i j) k = _
    rw [reconstruct_fourier Q hk i j]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, collarPotentialFibre,
      Sum.elim_inl, Sum.elim_inr, show scalarTTProjection k (.inl (i,j)) (.inr ()) = 0 by
        simp [scalarTTProjection, screenCoordinate], zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [fourierSlice_component]
    change transformSchwartz q k = _
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, collarPotentialFibre,
      Sum.elim_inr, scalarTTProjection, screenCoordinate, zero_mul, Finset.sum_const_zero, one_mul, zero_add]

private theorem collarPotentialFibre_norm_sq (q : Test) (Q : TensorTest) (k : Space3) :
    ‖(WithLp.toLp 2 (collarPotentialFibre q Q k) : EuclideanSpace ℂ Component)‖ ^ (2 : ℕ) =
      ‖transformSchwartz q k‖ ^ 2 + ‖k‖ ^ 8 * ∑ i : Axis, ∑ j : Axis, ‖transformSchwartz (Q i j) k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, collarPotentialFibre,
    Sum.elim_inl, Sum.elim_inr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) 4), mul_pow, ← pow_mul, Nat.reduceMul]
  simp_rw [← Finset.mul_sum]
  ring

private theorem norm_add_sq_bound (u v : EuclideanSpace ℂ Component) :
    ‖u + v‖ ^ (2 : ℕ) ≤ 2 * (‖u‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ)) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])

private theorem fieldScale_norm_sq {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ‖fieldScale ℏ‖ ^ (2 : ℕ) = (2 * ℏ)⁻¹ := by
  rw [fieldScale, norm_inv, inv_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

private theorem physicalAmplitude_norm_sq {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : Test) (Q P : TensorTest)
    {k : Space3} (hk : k ≠ 0) :
    (∑ i : Component, ‖amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) k i‖ ^ 2) ≤
      (2 / (2 * ℏ)) *
        (‖k‖ * ‖(WithLp.toLp 2 (collarPotentialFibre q Q k) : EuclideanSpace ℂ Component)‖ ^ 2 +
          ‖k‖⁻¹ * ‖(WithLp.toLp 2 (collarPotentialFibre p P k) : EuclideanSpace ℂ Component)‖ ^ 2) := by
  let U : EuclideanSpace ℂ Component := WithLp.toLp 2 (fourierSlice (sliceOfPotentials q Q) k)
  let V : EuclideanSpace ℂ Component := WithLp.toLp 2 (fourierSlice (sliceOfPotentials p P) k)
  let A : EuclideanSpace ℂ Component := WithLp.toLp 2 (collarPotentialFibre q Q k)
  let B : EuclideanSpace ℂ Component := WithLp.toLp 2 (collarPotentialFibre p P k)
  have hU : ‖U‖ ≤ ‖A‖ := by simpa only [U, A, fourierSlice_eq_projection hk] using projection_norm_le hk A
  have hV : ‖V‖ ≤ ‖B‖ := by simpa only [V, B, fourierSlice_eq_projection hk] using projection_norm_le hk B
  have hAmp : WithLp.toLp 2 (amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) k) =
      fieldScale ℏ • ((positionWeight k : ℂ) • U + Complex.I • ((momentumWeight k : ℂ) • V)) := by
    rw [amplitude_eq_weighted hℏ]
    rfl
  have hPosition : ‖(positionWeight k : ℂ)‖ ^ (2 : ℕ) = ‖k‖ := by
    rw [positionWeight, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hMomentum : ‖(momentumWeight k : ℂ)‖ ^ (2 : ℕ) = ‖k‖⁻¹ := by
    rw [momentumWeight, Complex.ofReal_inv, norm_inv, inv_pow, hPosition]
  calc
    _ = ‖(WithLp.toLp 2 (amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) k) :
        EuclideanSpace ℂ Component)‖ ^ (2 : ℕ) := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (2 * (2 * ℏ)⁻¹) * (‖k‖ * ‖U‖ ^ 2 + ‖k‖⁻¹ * ‖V‖ ^ 2) := by
      rw [hAmp, norm_smul, mul_pow, fieldScale_norm_sq hℏ]
      have hTwo := norm_add_sq_bound ((positionWeight k : ℂ) • U) (Complex.I • ((momentumWeight k : ℂ) • V))
      simp only [norm_smul, Complex.norm_I, one_mul, mul_pow, hPosition, hMomentum] at hTwo
      exact (mul_le_mul_of_nonneg_left hTwo
        (inv_nonneg.mpr (show 0 ≤ 2 * ℏ by positivity))).trans_eq (by ring)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      change _ ≤ (2 * (2 * ℏ)⁻¹) * (‖k‖ * ‖A‖ ^ 2 + ‖k‖⁻¹ * ‖B‖ ^ 2)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU 2) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2) (inv_nonneg.mpr (norm_nonneg _))))
        (by positivity)

private def collarAmplitudeMomentMajorant (m : ℕ) (q p : Test) (Q P : TensorTest) (k : Space3) : ℝ :=
  collarFourierMomentDensity (m + 1) q k + collarScalarMomentumMomentDensity m p k +
    ∑ i : Axis, ∑ j : Axis,
      (collarFourierMomentDensity (m + 9) (Q i j) k + collarFourierMomentDensity (m + 7) (P i j) k)

private theorem collarAmplitudeMomentMajorant_integrable (m : ℕ) (q p : Test) (Q P : TensorTest) :
    Integrable (collarAmplitudeMomentMajorant m q p Q P) volume := by
  unfold collarAmplitudeMomentMajorant
  exact ((integrable_collarFourierMomentDensity _ q).add (integrable_collarScalarMomentumMomentDensity m p)).add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_collarFourierMomentDensity _ (Q i j)).add (integrable_collarFourierMomentDensity _ (P i j)))

private theorem collarAmplitudeMomentMajorant_pointwise (m : ℕ) (q p : Test) (Q P : TensorTest)
    {k : Space3} (hk : k ≠ 0) :
    ‖k‖ ^ m *
      (‖k‖ * ‖(WithLp.toLp 2 (collarPotentialFibre q Q k) : EuclideanSpace ℂ Component)‖ ^ 2 +
        ‖k‖⁻¹ * ‖(WithLp.toLp 2 (collarPotentialFibre p P k) : EuclideanSpace ℂ Component)‖ ^ 2) =
      collarAmplitudeMomentMajorant m q p Q P k := by
  rw [collarPotentialFibre_norm_sq, collarPotentialFibre_norm_sq]
  simp only [collarAmplitudeMomentMajorant, collarFourierMomentDensity, collarScalarMomentumMomentDensity]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pow_add, pow_add, pow_add]
  have hInv : ‖k‖⁻¹ * ‖k‖ ^ (8 : ℕ) = ‖k‖ ^ (7 : ℕ) := by
    rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ, mul_comm (‖k‖ ^ (7 : ℕ)), ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk), one_mul]
  simp only [mul_add]
  rw [← mul_assoc (‖k‖⁻¹) (‖k‖ ^ (8 : ℕ)), hInv]
  ring

private theorem physicalAmplitude_moment_pointwise {ℏ : ℝ} (hℏ : 0 < ℏ) (m : ℕ)
    (q p : Test) (Q P : TensorTest) (k : Space3) :
    (∑ i : Component, ‖k‖ ^ m * ‖amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) k i‖ ^ 2) ≤
      (2 / (2 * ℏ)) * collarAmplitudeMomentMajorant m q p Q P k := by
  by_cases hk : k = 0
  · subst k
    have hZero (i : Component) : amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) 0 i = 0 := by
      simp [amplitude]
    have hSum : (∑ i : Component, ‖(0 : Space3)‖ ^ m *
        ‖amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) 0 i‖ ^ 2) = 0 := by
      simp [hZero]
    rw [hSum]
    unfold collarAmplitudeMomentMajorant collarScalarMomentumMomentDensity collarFourierMomentDensity
    positivity
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (physicalAmplitude_norm_sq hℏ q p Q P hk) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [mul_left_comm, collarAmplitudeMomentMajorant_pointwise m q p Q P hk]

/-- The physical amplitude of arbitrary real scalar and TT potentials has
integrable component moment densities. The squared norm estimate retains
the Cauchy normalization `2 / (2 * ℏ)` and the exact fourth-order TT weights. -/
theorem collarCauchyAmplitude_fourierMoment_le {ℏ : ℝ} (hℏ : 0 < ℏ) (m : ℕ)
    (q p : Test) (Q P : TensorTest) :
    let z := (sliceOfPotentials q Q, sliceOfPotentials p P)
    (∀ i : Component, Integrable (fun k => ‖k‖ ^ m * ‖amplitude ℏ z k i‖ ^ 2) volume) ∧
      (∑ i : Component, ∫ k, ‖k‖ ^ m * ‖amplitude ℏ z k i‖ ^ 2) ≤
        (2 / (2 * ℏ)) * (collarFourierMoment (m + 1) q + collarScalarMomentumMoment m p +
          ∑ i : Axis, ∑ j : Axis,
            (collarFourierMoment (m + 9) (Q i j) + collarFourierMoment (m + 7) (P i j))) := by
  intro z
  let density (i : Component) (k : Space3) := ‖k‖ ^ m * ‖amplitude ℏ z k i‖ ^ (2 : ℕ)
  have hMajor := collarAmplitudeMomentMajorant_integrable m q p Q P
  have hDom := physicalAmplitude_moment_pointwise hℏ m q p Q P
  have hInt (i : Component) : Integrable (density i) volume := by
    have hMeas := ((amplitude_valid hℏ z).1 i).aestronglyMeasurable.norm.pow (2 : ℕ)
    refine (hMajor.const_mul (2 / (2 * ℏ))).mono'
      ((continuous_norm.pow m).aestronglyMeasurable.mul hMeas) ?_
    refine ae_of_all _ fun k => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ density i k by dsimp [density]; positivity)]
    exact (Finset.single_le_sum (fun j _ => show 0 ≤ density j k by dsimp [density]; positivity)
      (Finset.mem_univ i)).trans (hDom k)
  refine ⟨hInt, ?_⟩
  change (∑ i, ∫ k, density i k) ≤ _
  rw [← integral_finsetSum _ fun i _ => hInt i]
  refine (integral_mono (integrable_finsetSum _ fun i _ => hInt i) (hMajor.const_mul _) hDom).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  let tensor (i j : Axis) (k : Space3) :=
    collarFourierMomentDensity (m + 9) (Q i j) k + collarFourierMomentDensity (m + 7) (P i j) k
  have hTensor (i j : Axis) : Integrable (tensor i j) volume :=
    (integrable_collarFourierMomentDensity _ (Q i j)).add (integrable_collarFourierMomentDensity _ (P i j))
  have hRow (i : Axis) : Integrable (fun k => ∑ j, tensor i j k) volume :=
    integrable_finsetSum _ fun j _ => hTensor i j
  have hPos := integrable_collarFourierMomentDensity (m + 1) q
  have hMom := integrable_collarScalarMomentumMomentDensity m p
  calc
    _ = (∫ k, collarFourierMomentDensity (m + 1) q k + collarScalarMomentumMomentDensity m p k) +
        (∫ k, ∑ i : Axis, ∑ j : Axis, tensor i j k) :=
      integral_add (hPos.add hMom) (integrable_finsetSum _ fun i _ => hRow i)
    _ = _ := by
      rw [integral_add hPos hMom, integral_finsetSum _ fun i _ => hRow i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hTensor i j]
      exact Finset.sum_congr rfl fun j _ => integral_add
        (integrable_collarFourierMomentDensity _ (Q i j)) (integrable_collarFourierMomentDensity _ (P i j))

end QG.Scalar.Binding
