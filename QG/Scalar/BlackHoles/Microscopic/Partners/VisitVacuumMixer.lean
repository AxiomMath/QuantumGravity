import QG.Scalar.BlackHoles.Microscopic.Partners.VisitObservability
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! A decaying reciprocal vacuum block at any fixed level with at
least one radiating coordinate. -/

noncomputable section

open Function Matrix QG.ScalarModel
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic

private def basisReflectVector {n : ℕ} (a : Fin n) (i : Fin n) : ℂ :=
  if i = a then (n : ℂ) + 1 else 1

private def basisReflectNorm (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 + n - 1

private theorem basisReflectNorm_pos {n : ℕ} (a : Fin n) : 0 < basisReflectNorm n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt)
  unfold basisReflectNorm
  nlinarith

private def basisReflect {n : ℕ} (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  1 - ((2 / basisReflectNorm n : ℝ) : ℂ) • vecMulVec (basisReflectVector a) (basisReflectVector a)

private theorem basisReflect_dot {n : ℕ} (a : Fin n) :
    basisReflectVector a ⬝ᵥ basisReflectVector a = (basisReflectNorm n : ℂ) := by
  have hv (i : Fin n) : basisReflectVector a i * basisReflectVector a i =
      1 + if i = a then ((n : ℂ) + 1) ^ 2 - 1 else 0 := by
    by_cases h : i = a <;> simp [basisReflectVector, h, pow_two]
  unfold dotProduct
  simp_rw [hv]
  simp [Finset.sum_add_distrib, basisReflectNorm, Complex.ofReal_sub, Complex.ofReal_add]
  ring

private theorem basisReflect_transpose {n : ℕ} (a : Fin n) :
    (basisReflect a)ᵀ = basisReflect a := by
  rw [basisReflect, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

private theorem basisReflect_star {n : ℕ} (a : Fin n) :
    (basisReflect a)ᴴ = basisReflect a := by
  unfold basisReflect
  ext i j
  simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul,
    Complex.star_def, Complex.conj_ofReal, vecMulVec_apply]
  have h (k : Fin n) : conj (basisReflectVector a k) = basisReflectVector a k := by
    by_cases hk : k = a <;> simp [basisReflectVector, hk]
  rw [show conj ((1 : Matrix (Fin n) (Fin n) ℂ) j i) = (1 : Matrix (Fin n) (Fin n) ℂ) i j by
    by_cases hij : i = j
    · subst j
      simp
    · simp only [one_apply_ne hij, one_apply_ne (Ne.symm hij), map_zero], h, h]
  ring

private theorem basisReflect_square {n : ℕ} (a : Fin n) : basisReflect a * basisReflect a = 1 := by
  let R := vecMulVec (basisReflectVector a) (basisReflectVector a)
  let c : ℂ := ((2 / basisReflectNorm n : ℝ) : ℂ)
  have hRR : R * R = (basisReflectNorm n : ℂ) • R := by
    rw [show R = vecMulVec (basisReflectVector a) (basisReflectVector a) from rfl,
      vecMulVec_mul_vecMulVec, basisReflect_dot]
    ext i j
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (1 - c • R) * (1 - c • R) = 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hRR,
    smul_smul]
  have hc : c * (c * (basisReflectNorm n : ℂ)) = c + c := by
    have hn : (basisReflectNorm n : ℂ) ≠ 0 := by exact_mod_cast (basisReflectNorm_pos a).ne'
    dsimp only [c]
    push_cast
    field_simp
    ring
  rw [hc, add_smul]
  abel

private theorem basisReflect_row {n : ℕ} (a i : Fin n) : basisReflect a a i ≠ 0 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt)
  have hC := basisReflectNorm_pos a
  have ha : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  by_cases hi : i = a
  · subst i
    simp only [basisReflect, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, vecMulVec_apply,
      basisReflectVector]
    have h : (1 : ℝ) - (2 / basisReflectNorm n) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) < 0 := by
      apply sub_neg.mpr
      rw [div_mul_eq_mul_div, lt_div_iff₀ hC, one_mul]
      unfold basisReflectNorm
      nlinarith
    exact_mod_cast h.ne
  · rw [basisReflect, Matrix.sub_apply, one_apply_ne (Ne.symm hi), Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, basisReflectVector, ite_eq_left rfl, basisReflectVector, ite_eq_right hi,
      mul_one, zero_sub, neg_ne_zero]
    exact mul_ne_zero (by exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 2) hC).ne') ha

private def mixerArgument {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / (n + 1)

private theorem mixerArgument_bounds {n : ℕ} (i : Fin n) : mixerArgument i ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨by unfold mixerArgument; positivity, ?_⟩
  rw [mixerArgument, div_lt_one (by positivity)]
  exact_mod_cast i.isLt.trans (Nat.lt_succ_self n)

private theorem doubledPhase_injective (n : ℕ) :
    Injective (fun i : Fin n => QG.ScalarModel.cis (mixerArgument i) * QG.ScalarModel.cis (mixerArgument i)) := by
  intro i j h
  have hp (i : Fin n) : cis (mixerArgument i) * cis (mixerArgument i) =
      Complex.exp (Complex.I * (2 * (mixerArgument i : ℂ))) := by
    rw [cis, ← Complex.exp_add]
    congr 1
    ring
  dsimp only at h
  rw [hp, hp] at h
  have hi := mixerArgument_bounds i
  have hj := mixerArgument_bounds j
  have hb (k : Fin n) : (Complex.I * (2 * (mixerArgument k : ℂ))).im = 2 * mixerArgument k := by
    simp [Complex.mul_im, Complex.mul_re]
  have h' := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x := Complex.I * (2 * (mixerArgument i : ℂ))) (y := Complex.I * (2 * (mixerArgument j : ℂ)))
    (by rw [hb]; linarith [hi.1, Real.pi_gt_three])
    (by rw [hb]; linarith [hi.2, Real.pi_gt_three])
    (by rw [hb]; linarith [hj.1, Real.pi_gt_three])
    (by rw [hb]; linarith [hj.2, Real.pi_gt_three]) h
  have he := congrArg Complex.im h'
  rw [hb, hb] at he
  have hf : mixerArgument i = mixerArgument j := by linarith
  apply Fin.ext
  exact_mod_cast (div_left_inj' (by positivity : (n : ℝ) + 1 ≠ 0)).mp hf

/-- At every finite positive level and any chosen reporting axis, there
is an explicit unitary whose reciprocal return sees that axis on every
eigenvector. This also supplies the default outside the finite menu. -/
theorem exists_observation_det {n : ℕ} (a : Fin n) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ (visitObservation (U * Uᵀ) a).det ≠ 0 := by
  let O := basisReflect a
  let p (i : Fin n) := QG.ScalarModel.cis (mixerArgument i)
  let P := Matrix.diagonal p
  have hO : Oᵀ * O = 1 := by rw [show Oᵀ = O from basisReflect_transpose a]; exact basisReflect_square a
  have hOu : O ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, show Oᴴ = O from basisReflect_star a]
    exact basisReflect_square a
  have hp (i : Fin n) : conj (p i) * p i = 1 := by
    rw [Complex.conj_mul', QG.Scalar.Barriers.norm_cis]
    norm_num
  have hPu : P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, show P = diagonal p from rfl, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    change diagonal (fun i => conj (p i) * p i) = 1
    rw [show (fun i => conj (p i) * p i) = fun _ => 1 from funext hp]
    exact Matrix.diagonal_one
  refine ⟨O * P, mul_mem hOu hPu, ?_⟩
  have h : (O * P) * (O * P)ᵀ = O * Matrix.diagonal (fun i => p i * p i) * Oᵀ := by
    rw [transpose_mul, show Pᵀ = P from diagonal_transpose _, mul_assoc O P,
      ← mul_assoc P, show P * P = Matrix.diagonal (fun i => p i * p i) from diagonal_mul_diagonal _ _,
      ← mul_assoc]
  rw [h]
  exact visitObservation_basis_det O hO a (basisReflect_row a) _ (doubledPhase_injective n)

/-- An explicit observing mixer, also available outside the finite test menu. -/
theorem exists_observingMixer {n : ℕ} (a : Fin n) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ observesEigenvectors (U * Uᵀ) a := by
  obtain ⟨U, hU, ho⟩ := exists_observation_det a
  exact ⟨U, hU, observesEigenvectors_of_det ho⟩

end QG.Scalar.Microscopic
