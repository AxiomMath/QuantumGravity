import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeOperator

/-! Finite-rank variational tests in the original complete spectral frames. -/

noncomputable section
open InnerProductSpace MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

variable {H : Hilbert} {r s : State H}

def finiteRankTest (F : FullFrame r) (G : FullFrame s) (I : Finset F.index) (J : Finset G.index)
    (z : F.index → G.index → ℂ) : Op H :=
  ∑ i ∈ I, ∑ j ∈ J, z i j • outer (F.basis i) (G.basis j)

private theorem rankOne_read_left (F : FullFrame r) (i : F.index) (v : H.E) :
    r.read (outer (F.basis i) v) = (F.weight i : ℂ) * ⟪v,F.basis i⟫_ℂ := by
  rw [← (F.read_spectral _).tsum_eq, tsum_eq_single i]
  · simp only [outer, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
      F.basis.orthonormal.1, one_pow, RCLike.ofReal_one, mul_one]
  · intro j hj
    rw [outer, rankOne_apply, inner_smul_right,
      orthonormal_iff_ite.mp F.basis.orthonormal, ite_eq_right hj, mul_zero, mul_zero]

private theorem rankOne_read_right (G : FullFrame s) (j : G.index) (v : H.E) :
    s.read (outer v (G.basis j)) = (G.weight j : ℂ) * ⟪G.basis j,v⟫_ℂ := by
  rw [← (G.read_spectral _).tsum_eq, tsum_eq_single j]
  · simp only [outer, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
      G.basis.orthonormal.1, one_pow, RCLike.ofReal_one, one_mul]
  · intro k hk
    rw [outer, rankOne_apply, inner_smul_right,
      orthonormal_iff_ite.mp G.basis.orthonormal, ite_eq_right hk.symm, zero_mul, mul_zero]

private theorem finiteRank_read_diff (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) :
    r.read (finiteRankTest F G I J z) - s.read (finiteRankTest F G I J z) =
      ∑ i ∈ I, ∑ j ∈ J, conj (coefficient F G i j) * z i j := by
  change readFunctional r _ - readFunctional s _ = _
  simp only [finiteRankTest, map_sum, map_smul, ← Finset.sum_sub_distrib, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change z i j * r.read (outer (F.basis i) (G.basis j)) -
    z i j * s.read (outer (F.basis i) (G.basis j)) = _
  rw [rankOne_read_left, rankOne_read_right]
  rw [conj_coefficient, Complex.ofReal_sub]
  ring

private theorem finiteRank_apply (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) (j : G.index) :
    finiteRankTest F G I J z (G.basis j) =
      if j ∈ J then ∑ i ∈ I, z i j • F.basis i else 0 := by
  simp only [finiteRankTest, sum_apply, smul_apply, outer, rankOne_apply,
    orthonormal_iff_ite.mp G.basis.orthonormal]
  by_cases hj : j ∈ J
  · rw [ite_eq_left hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro k _ hk
      simp [hk]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => by
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [hkj]

private theorem finiteRank_adjoint (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) :
    (finiteRankTest F G I J z).adjoint =
      finiteRankTest G F J I (fun j i => conj (z i j)) := by
  change star (finiteRankTest F G I J z) = _
  simp only [finiteRankTest, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint,
    outer, adjoint_rankOne]
  exact Finset.sum_comm

private theorem norm_finset_columns {ι : Type} (b : HilbertBasis ι ℂ H.E)
    (S : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i • b i‖ ^ 2 = ∑ i ∈ S, ‖z i‖ ^ 2 := by
  rw [← (basisSquares b (∑ i ∈ S, z i • b i)).tsum_eq]
  rw [tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun i hi => by rw [b.orthonormal.inner_right_sum _ hi]
  · intro i hi
    have hz : ⟪b i, ∑ j ∈ S, z j • b j⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => by
        have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
        rw [inner_smul_right, b.orthonormal.2 hij, mul_zero]
    simp [hz]

private theorem finiteRank_square_right (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) :
    (s.read ((finiteRankTest F G I J z).adjoint * finiteRankTest F G I J z)).re =
      ∑ i ∈ I, ∑ j ∈ J, G.weight j * ‖z i j‖ ^ 2 := by
  let Z := finiteRankTest F G I J z
  change (s.read (Z.adjoint * Z)).re = _
  rw [← (G.read_spectral _).tsum_eq, tsum_eq_sum (s := J), Finset.sum_comm (s := I)]
  · simp only [Complex.re_sum, Complex.re_ofReal_mul, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show Z = finiteRankTest F G I J z from rfl,
      finiteRank_apply F G I J z j, ite_eq_left hj, norm_finset_columns, Finset.mul_sum]
  · intro j hj
    simp only [mul_apply_eq_comp, show Z = finiteRankTest F G I J z from rfl,
      finiteRank_apply F G I J z j, ite_eq_right hj, map_zero, inner_zero_right, mul_zero]

private theorem finiteRank_square_left (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) :
    (r.read (finiteRankTest F G I J z * (finiteRankTest F G I J z).adjoint)).re =
      ∑ i ∈ I, ∑ j ∈ J, F.weight i * ‖z i j‖ ^ 2 := by
  have h := finiteRank_square_right G F J I (fun j i => conj (z i j))
  rw [finiteRank_adjoint,
    show finiteRankTest F G I J (fun i j => conj (conj (z i j))) = finiteRankTest F G I J z
      by simp] at h
  rw [Finset.sum_comm (s := J)] at h
  simpa only [Complex.norm_conj, finiteRank_adjoint F G I J z] using h

/-- The finite-rank test has the same quadratic evaluation on the original
states, with arbitrary dimensions on the original carrier. -/
theorem finiteRank_eq_quadratic (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (z : F.index → G.index → ℂ) (x : ℝ) :
    operatorTest r s (finiteRankTest F G I J z) x =
      testValue I J F.weight G.weight (coefficient F G) z x 0 := by
  simp only [operatorTest, testValue, quadraticForm, denominator, add_zero,
    finiteRank_read_diff, finiteRank_square_left, finiteRank_square_right, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The finite-rank maximizing test for a regularized rectangular spectral head. -/
def optimalTest (F : FullFrame r) (G : FullFrame s) (I : Finset F.index)
    (J : Finset G.index) (n : ℕ) (x : ℝ) : Op H :=
  finiteRankTest F G I J fun i j =>
    bestCoefficient (coefficient F G i j) (denominator (F.weight i) (G.weight j) x + regularization n)

theorem optimalTest_continuousOn (F : FullFrame r) (G : FullFrame s) (I : Finset F.index)
    (J : Finset G.index) (n : ℕ) :
    ContinuousOn (optimalTest F G I J n) (Icc (0 : ℝ) 1) := by
  unfold optimalTest finiteRankTest
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  change ContinuousOn (fun x : ℝ => bestCoefficient (coefficient F G i j)
    (denominator (F.weight i) (G.weight j) x + regularization n) •
    outer (F.basis i) (G.basis j)) _
  unfold bestCoefficient
  have hInv : ContinuousOn (fun x : ℝ =>
      (denominator (F.weight i) (G.weight j) x + regularization n)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by unfold denominator; fun_prop) (fun x hx =>
    (add_pos_of_nonneg_of_pos (denominator_nonneg (F.weight_nonneg i) (G.weight_nonneg j) hx)
      (regularization_pos n)).ne')
  have hc : ContinuousOn (fun _ : ℝ => coefficient F G i j) (Icc (0 : ℝ) 1) := continuousOn_const
  have ho : ContinuousOn (fun _ : ℝ => outer (F.basis i) (G.basis j)) (Icc (0 : ℝ) 1) :=
    continuousOn_const
  exact (hInv.smul hc).smul ho

private theorem spectralValue_le_optimalTest (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    spectralValue I J F.weight G.weight (coefficient F G) x (regularization n) ≤
      operatorTest r s (optimalTest F G I J n x) x := by
  rw [← finite_test_attains I J F.weight G.weight _ (fun i _ => F.weight_nonneg i)
    (fun j _ => G.weight_nonneg j) hx (regularization_pos n), optimalTest,
    finiteRank_eq_quadratic F G]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    unfold quadraticForm
    rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.2)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (regularization_pos n).le) (sq_nonneg _)) _

/-- Each finite spectral integral is bounded by a bounded-operator test
evaluated on the same original pair of states. -/
theorem finite_spectral_le_optimalTest (F : FullFrame r) (G : FullFrame s)
    (S : Finset (F.index × G.index)) (n : ℕ) :
    finiteRegularizedIntegral S (fun k => F.weight k.1) (fun k => G.weight k.2)
      (fun k => overlap F G k.1 k.2) n ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (operatorTest r s (optimalTest F G (S.image Prod.fst) (S.image Prod.snd) n x) x) := by
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have hsubset : S ⊆ I.product J := by
    intro k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk, Finset.mem_image_of_mem _ hk⟩
  unfold finiteRegularizedIntegral
  refine lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx => ?_)
  let w (k : F.index × G.index) :=
    ENNReal.ofReal (overlap F G k.1 k.2) *
      ENNReal.ofReal (regularizedKernel (F.weight k.1) (G.weight k.2) x (regularization n))
  have he (i : F.index) (j : G.index) : w (i,j) =
      ENNReal.ofReal ((1 - x) * (‖coefficient F G i j‖ ^ 2 /
        (denominator (F.weight i) (G.weight j) x + regularization n))) := by
    dsimp only [w, Prod.fst, Prod.snd]
    rw [← ENNReal.ofReal_mul (overlap_nonneg F G i j), coefficient_sq, regularizedKernel]
    congr 1
    ring
  have hnon (i : F.index) (j : G.index) :
      0 ≤ (1 - x) * (‖coefficient F G i j‖ ^ 2 /
        (denominator (F.weight i) (G.weight j) x + regularization n)) :=
    mul_nonneg (sub_nonneg.mpr hx.2.le) (div_nonneg (sq_nonneg _)
      (add_nonneg (denominator_nonneg (F.weight_nonneg i) (G.weight_nonneg j) ⟨hx.1.le,hx.2.le⟩)
        (regularization_pos n).le))
  calc
    _ = ∑ k ∈ S, w k := rfl
    _ ≤ ∑ k ∈ I.product J, w k := Finset.sum_le_sum_of_subset hsubset
    _ = ENNReal.ofReal (spectralValue I J F.weight G.weight (coefficient F G) x (regularization n)) := by
      refine (Finset.sum_product (s := I) (t := J) (f := w)).trans ?_
      rw [spectralValue]
      simp_rw [he,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnon _ j),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnon i j))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (spectralValue_le_optimalTest F G I J n ⟨hx.1.le,hx.2.le⟩)

/-- It suffices to control the finite-rank maximizing tests to bound the
original canonical relative entropy, including each strict finite threshold. -/
theorem relative_le_of_optimal_tests (ρ σ : State H) (C : ℝ≥0∞)
    (h : ∀ (r : {r // Diagonalizes ρ r}) (s : {s // Diagonalizes σ s}),
      let F := canonicalFrame r
      let G := canonicalFrame s
      ∀ (I : Finset F.index) (J : Finset G.index) (n : ℕ),
        (∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (operatorTest ρ σ (optimalTest F G I J n x) x)) ≤ C) :
    relative ρ σ ≤ C := by
  rw [relative_finite_regularized]
  refine iSup_le fun r => iSup_le fun s => iSup_le fun S => iSup_le fun n => ?_
  refine (finite_spectral_le_optimalTest (canonicalFrame r) (canonicalFrame s) S n).trans ?_
  have hsame (Z : Op H) (x : ℝ) : operatorTest r.val s.val Z x = operatorTest ρ σ Z x := by
    unfold operatorTest
    rw [← r.property.1 Z, ← s.property.1 Z, ← r.property.1 (Z * Z.adjoint),
      ← s.property.1 (Z.adjoint * Z)]
  simp only [hsame]
  exact h r s _ _ _

end QG.Scalar.Laboratory.RelativeVariational
