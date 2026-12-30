import QG.Canonical.Scattering

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

def fiveIn (d η : ℝ) : Shell 2 := fun i => (fiveShape d η (.inl i)).2

def fiveOut (d η : ℝ) : Shell 3 := fun j => -(fiveShape d η (.inr j)).2

private theorem fiveIn_eq (d η : ℝ) : fiveIn d η = ![d • axis 2, (-d) • axis 2] := rfl

private theorem fiveOut_eq (d η : ℝ) :
    fiveOut d η = ![(d * η) • axis 1,
      d • (Real.sqrt (1 - η) • axis 0 - (η / 2) • axis 1),
      d • ((-Real.sqrt (1 - η)) • axis 0 - (η / 2) • axis 1)] := by
  funext i
  simp [fiveOut, fiveShape, signedLegs, nullVec]

theorem fiveShape_signed (d η : ℝ) : signedLegs (fiveIn d η) (fiveOut d η) = fiveShape d η := by
  rw [fiveIn_eq, fiveOut_eq]
  rfl

private theorem axis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  simp [axis]

private theorem inner_space3 (p q : Space3) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private theorem recoil_norm {η x : ℝ} (hη : η < 1) (hx : x ^ 2 = 1 - η) :
    ‖x • axis 0 - (η / 2) • axis 1‖ = 1 - η / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
  rw [← real_inner_self_eq_norm_sq, inner_space3]
  norm_num [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis_apply]
  nlinarith only [hx]

private theorem fiveIn_norm (d η : ℝ) (hd : 0 < d) (i : Fin 2) : ‖fiveIn d η i‖ = d := by
  fin_cases i <;> simp [fiveIn_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hd, axis_norm]

private theorem fiveOut_norm (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin 3) : ‖fiveOut d η i‖ = ![d * η, d * (1 - η / 2), d * (1 - η / 2)] i := by
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hη.2.le)
  have hroot_neg : (-Real.sqrt (1 - η)) ^ 2 = 1 - η := by rw [neg_sq, hroot]
  have hnorm_neg := recoil_norm hη.2 hroot_neg
  rw [neg_smul] at hnorm_neg
  have hη₀ := hη.1
  fin_cases i <;> simp [fiveOut_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
    abs_of_pos hη₀, axis_norm, recoil_norm hη.2 hroot, hnorm_neg]

theorem fiveIn_total (d η : ℝ) (hd : 0 < d) : total (fiveIn d η) = (2 * d, 0) := by
  apply Prod.ext
  · simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec, fiveIn_norm d η hd]
    ring
  · simp [total, Fin.sum_univ_two, nullVec, fiveIn_eq, neg_smul]

theorem fiveOut_total (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    total (fiveOut d η) = (2 * d, 0) := by
  apply Prod.ext
  · simp [total, Fin.sum_univ_three, nullVec, fiveOut_norm d η hd hη]
    ring
  · simp [total, Fin.sum_univ_three, nullVec, fiveOut_eq]
    module

private theorem rest_mass_pos (d : ℝ) (hd : 0 < d) : 0 < invariantMass (2 * d, 0) := by
  unfold invariantMass
  apply Real.sqrt_pos.mpr
  simp [minkowski]
  positivity

theorem fiveIn_shell (d η : ℝ) (hd : 0 < d) : massShell (fiveIn d η) := by
  refine ⟨fun i => norm_pos_iff.mp (by simpa only [fiveIn_norm d η hd] using hd), ?_⟩
  rw [fiveIn_total d η hd]
  exact rest_mass_pos d hd

theorem fiveOut_shell (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    massShell (fiveOut d η) := by
  refine ⟨fun i => norm_pos_iff.mp ?_, ?_⟩
  · rw [fiveOut_norm d η hd hη]
    have hη₀ := hη.1
    have hrecoil : 0 < 1 - η / 2 := by linarith [hη.2]
    fin_cases i <;> simp [mul_pos hd hη₀, mul_pos hd hrecoil]
  · rw [fiveOut_total d η hd hη]
    exact rest_mass_pos d hd

private theorem fiveShape_scale (d η : ℝ) (hd : 0 ≤ d) : fiveShape d η = d • fiveShape 1 η := by
  have hp : fiveIn d η = d • fiveIn 1 η := by
    funext i
    fin_cases i <;> simp [fiveIn_eq, neg_smul]
  have hq : fiveOut d η = d • fiveOut 1 η := by
    funext i
    fin_cases i <;> simp [fiveOut_eq, mul_smul]
  have hnull (k : Space3) : nullVec (d • k) = d • nullVec k := by
    simp only [nullVec, Prod.smul_mk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, smul_eq_mul]
  rw [← fiveShape_signed d η, ← fiveShape_signed 1 η, hp, hq]
  funext i
  cases i <;> simp [signedLegs, hnull, smul_neg]

private theorem fiveShape_pairs_unit (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (i j : PairIndex 2 3) (hij : i ≠ j) : squareMass (fiveShape 1 η) {i, j} ≠ 0 := by
  have hη₀ := hη.1
  have hη₁ := hη.2
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hη₁.le)
  rw [squareMass, Finset.sum_insert (by simpa using hij), Finset.sum_singleton, ← fiveShape_signed]
  simp only [minkowski, inner_space3, Prod.fst_add, Prod.snd_add]
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
      Prod.fst_neg, Prod.snd_neg, fiveIn_norm _ _ zero_lt_one, fiveOut_norm _ _ zero_lt_one hη]
    fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals
    norm_num [fiveIn_eq, fiveOut_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, axis_apply]
  all_goals
    intro hz
    nlinarith only [hz, hroot, hη₀, hη₁]

/-- No two distinct signed legs of the recoil shape have a null sum. -/
theorem fiveShape_pairs (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (i j : PairIndex 2 3) (hij : i ≠ j) : squareMass (fiveShape d η) {i, j} ≠ 0 := by
  have hscale (x : Four) : minkowski (d • x) (d • x) = d ^ 2 * minkowski x x := by
    simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [fiveShape_scale d η hd.le]
  simp only [squareMass, Pi.smul_apply, ← Finset.smul_sum, hscale]
  exact mul_ne_zero (pow_ne_zero _ hd.ne') (fiveShape_pairs_unit η hη i j hij)

end QG.Scalar.Scattering
