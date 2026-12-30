import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeCanonical

/-! The finite-dimensional bounded-test quadratic form in the actual state reads. -/

noncomputable section
open InnerProductSpace MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

variable {H : Hilbert} {r s : State H}

/-- The quadratic test against two states at the compact-interval parameter.
It uses only bounded operator reads. -/
def operatorTest (r s : State H) (Z : Op H) (x : ℝ) : ℝ :=
  (1 - x) * (2 * (r.read Z - s.read Z).re -
    x * (r.read (Z * Z.adjoint)).re - (1 - x) * (s.read (Z.adjoint * Z)).re)

def coefficient (F : FullFrame r) (G : FullFrame s) (i : F.index) (j : G.index) : ℂ :=
  ((F.weight i - G.weight j : ℝ) : ℂ) * ⟪F.basis i,G.basis j⟫_ℂ

theorem conj_coefficient (F : FullFrame r) (G : FullFrame s) (i : F.index) (j : G.index) :
    conj (coefficient F G i j) =
      ((F.weight i - G.weight j : ℝ) : ℂ) * ⟪G.basis j,F.basis i⟫_ℂ := by
  rw [coefficient, map_mul, Complex.conj_ofReal, inner_conj_symm]

theorem coefficient_sq (F : FullFrame r) (G : FullFrame s) (i : F.index) (j : G.index) :
    ‖coefficient F G i j‖ ^ 2 = (F.weight i - G.weight j)^2 * overlap F G i j := by
  simp only [coefficient, overlap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, norm_inner_symm (F.basis i) (G.basis j)]

private theorem basis_sum_repr {ι : Type} [Fintype ι] (b : HilbertBasis ι ℂ H.E) (x : H.E) :
    (∑ j, ⟪b j,x⟫_ℂ • b j) = x := by
  simpa only [HilbertBasis.coe_toOrthonormalBasis] using b.toOrthonormalBasis.sum_repr' x

private theorem inner_expand_in {ι : Type} [Fintype ι] (b : HilbertBasis ι ℂ H.E)
    (Z : Op H) (x y : H.E) :
    ⟪x, Z y⟫_ℂ = ∑ j, ⟪b j,y⟫_ℂ * ⟪x,Z (b j)⟫_ℂ := by
  conv_lhs => rw [← basis_sum_repr b y]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]

private theorem inner_expand_out {ι : Type} [Fintype ι] (b : HilbertBasis ι ℂ H.E)
    (x y : H.E) :
    ⟪x,y⟫_ℂ = ∑ j, ⟪x,b j⟫_ℂ * ⟪b j,y⟫_ℂ := by
  conv_lhs => rw [← basis_sum_repr b y]
  simp only [inner_sum, inner_smul_right, mul_comm]

private theorem read_matrix (F : FullFrame r) (G : FullFrame s) [Fintype F.index] [Fintype G.index]
    (Z : Op H) :
    r.read Z - s.read Z =
      ∑ i, ∑ j, conj (coefficient F G i j) * ⟪F.basis i,Z (G.basis j)⟫_ℂ := by
  rw [← (F.read_spectral Z).tsum_eq, ← (G.read_spectral Z).tsum_eq]
  simp only [tsum_fintype]
  simp_rw [inner_expand_in G.basis Z (F.basis _) (F.basis _),
    inner_expand_out F.basis (G.basis _) (Z (G.basis _)), Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G.index)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [conj_coefficient, Complex.ofReal_sub]
  ring

private theorem read_square_left (F : FullFrame r) (G : FullFrame s)
    [Fintype F.index] [Fintype G.index] (Z : Op H) :
    (r.read (Z * Z.adjoint)).re =
      ∑ i, ∑ j, F.weight i * ‖⟪F.basis i,Z (G.basis j)⟫_ℂ‖ ^ 2 := by
  rw [← (F.read_spectral (Z * Z.adjoint)).tsum_eq]
  simp only [tsum_fintype, Complex.re_sum, Complex.re_ofReal_mul, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (basisSquares G.basis (Z.adjoint (F.basis i))).tsum_eq]
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm (G.basis j)]

private theorem read_square_right (F : FullFrame r) (G : FullFrame s)
    [Fintype F.index] [Fintype G.index] (Z : Op H) :
    (s.read (Z.adjoint * Z)).re =
      ∑ i, ∑ j, G.weight j * ‖⟪F.basis i,Z (G.basis j)⟫_ℂ‖ ^ 2 := by
  rw [← (G.read_spectral (Z.adjoint * Z)).tsum_eq]
  simp only [tsum_fintype, Complex.re_sum, Complex.re_ofReal_mul, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (basisSquares F.basis (Z (G.basis j))).tsum_eq]
  simp only [tsum_fintype, Finset.mul_sum]

/-- In finite complete frames the test is precisely the sum of the scalar
quadratic forms. The test retains its state-read formulation. -/
theorem operatorTest_eq_quadratic (F : FullFrame r) (G : FullFrame s)
    [Fintype F.index] [Fintype G.index] (Z : Op H) (x : ℝ) :
    operatorTest r s Z x =
      testValue Finset.univ Finset.univ F.weight G.weight (coefficient F G)
        (fun i j => ⟪F.basis i,Z (G.basis j)⟫_ℂ) x 0 := by
  simp only [operatorTest, testValue, quadraticForm, denominator, add_zero,
    read_matrix F G, read_square_left F G, read_square_right F G, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem coefficient_bound (F : FullFrame r) (G : FullFrame s)
    (i : F.index) (j : G.index) (z : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) * quadraticForm (coefficient F G i j) z (denominator (F.weight i) (G.weight j) x) ≤
      overlap F G i j * scalarKernel (F.weight i) (G.weight j) x := by
  let p := F.weight i
  let q := G.weight j
  by_cases h : p = 0 ∧ q = 0
  · simp [coefficient, scalarKernel, quadraticForm, denominator, show F.weight i = 0 from h.1,
      show G.weight j = 0 from h.2]
  · have hd := denominator_pos (F.weight_nonneg i) (G.weight_nonneg j) hx (not_and_or.mp h)
    refine (mul_le_mul_of_nonneg_left (quadratic_bound _ _ hd)
      (sub_nonneg.mpr hx.2.le)).trans_eq ?_
    rw [coefficient_sq, scalarKernel]
    ring

private theorem finite_operator_pointwise (F : FullFrame r) (G : FullFrame s)
    [Fintype F.index] [Fintype G.index] (Z : Op H) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    operatorTest r s Z x ≤ ∑ i, ∑ j, overlap F G i j * scalarKernel (F.weight i) (G.weight j) x := by
  rw [operatorTest_eq_quadratic F G, testValue]
  simp only [add_zero]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => coefficient_bound F G i j _ hx

private theorem finite_operator_bound_frames (F : FullFrame r) (G : FullFrame s)
    [Fintype F.index] [Fintype G.index] (Z : ℝ → Op H) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest r s (Z x) x)) ≤ diagonalRelative r s := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let v (i : F.index) (j : G.index) (x : ℝ) := ENNReal.ofReal (overlap F G i j) *
    ENNReal.ofReal (scalarKernel (F.weight i) (G.weight j) x)
  have hm (i : F.index) (j : G.index) : Measurable (v i j) := by
    unfold v scalarKernel denominator
    fun_prop
  calc
    _ ≤ ∫⁻ x, ∑ i, ∑ j, v i j x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have hnon (i : F.index) (j : G.index) :
          0 ≤ overlap F G i j * scalarKernel (F.weight i) (G.weight j) x :=
        mul_nonneg (overlap_nonneg F G i j)
          (scalarKernel_nonneg (F.weight_nonneg i) (G.weight_nonneg j) ⟨hx.1.le,hx.2.le⟩)
      simp only [v, ← ENNReal.ofReal_mul (overlap_nonneg F G _ _),
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnon _ j),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnon i j))]
      exact ENNReal.ofReal_le_ofReal (finite_operator_pointwise F G _ hx)
    _ = ∑ i, ∑ j, spectralTerm (F.weight i) (G.weight j) (overlap F G i j) := by
      rw [lintegral_finsetSum Finset.univ (f := fun i x => ∑ j, v i j x)
        (fun i _ => Finset.measurable_sum _ (fun j _ => hm i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum Finset.univ (fun j _ => hm i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold v
      rw [lintegral_const_mul _ (by unfold scalarKernel denominator; fun_prop)]
      exact congrArg (ENNReal.ofReal (overlap F G i j) * ·)
        (scalar_integral (F.weight_nonneg i) (G.weight_nonneg j))
    _ = diagonalRelative r s := by
      rw [diagonalRelative_complete F G,
        ENNReal.tsum_prod (f := fun i j => spectralTerm (F.weight i) (G.weight j) (overlap F G i j))]
      simp only [tsum_fintype]

/-- Any parameterized bounded operator test of the displayed form is bounded
by the canonical relative entropy of the actual finite-dimensional state pair. -/
theorem finite_operator_integral_le_relative [FiniteDimensional ℂ H.E] (ρ σ : State H)
    (Z : ℝ → Op H) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤ relative ρ σ := by
  obtain ⟨r,hr⟩ := finiteDiagonalizes ρ
  obtain ⟨s,hs⟩ := finiteDiagonalizes σ
  let F := canonicalFrame (⟨r,hr⟩ : {r // Diagonalizes ρ r})
  let G := canonicalFrame (⟨s,hs⟩ : {s // Diagonalizes σ s})
  let : Finite F.index := F.basis.orthonormal.linearIndependent.finite
  let : Finite G.index := G.basis.orthonormal.linearIndependent.finite
  let : Fintype F.index := Fintype.ofFinite _
  let : Fintype G.index := Fintype.ofFinite _
  have hread (B : Op H) (x : ℝ) : operatorTest ρ σ B x = operatorTest r s B x := by
    unfold operatorTest
    rw [hr.1 B, hs.1 B, hr.1 (B * B.adjoint), hs.1 (B.adjoint * B)]
  simp only [hread]
  refine (finite_operator_bound_frames F G Z).trans ?_
  exact le_iSup_of_le (⟨r,hr⟩ : {r // Diagonalizes ρ r})
    (le_iSup (fun y : {s // Diagonalizes σ s} => diagonalRelative r y.val) ⟨s,hs⟩)

end QG.Scalar.Laboratory.RelativeVariational
