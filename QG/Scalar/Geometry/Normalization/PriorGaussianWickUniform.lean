import QG.Scalar.Geometry.Normalization.PriorGaussianWickSquare

/-! Uniform Wick second moments on the same signed Gaussian preparation. -/

noncomputable section

open Matrix MeasureTheory
open scoped InnerProductSpace

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {p : Prior} {n : ℕ} {S : Tangent}

private theorem project_norm_le (b : WhiteBasis) (k : ℕ) (v : realFrameSpace) :
    ‖project b k v‖ ≤ ‖v‖ := by
  have hi : ⟪project b k v, v⟫_ℝ = ‖project b k v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [project, assemble_inner, readout_assemble]
  have h := real_inner_le_norm (project b k v) v
  rw [hi, pow_two] at h
  by_cases hv : project b k v = 0
  · rw [hv, norm_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hv)

/-- A bound on the covariance operator common to every white prefix. -/
def whiteCovarianceBound (D : Difference p n S) (L : ℝ) : ℝ :=
  1 + ∑ i, |D.weight i| * ‖shift (dilate L (D.dir i))‖ ^ 2

theorem whiteCovarianceBound_nonneg (D : Difference p n S) (L : ℝ) :
    0 ≤ whiteCovarianceBound D L := by
  unfold whiteCovarianceBound
  positivity

theorem whiteCovariance_quadratic_le (D : Difference p n S) (L : ℝ)
    (b : WhiteBasis) {k : ℕ} (z : Fin k → ℝ) :
    z ⬝ᵥ whiteCovariance D L b k *ᵥ z ≤ whiteCovarianceBound D L * ∑ i, z i ^ 2 := by
  let v := fun i => shift (dilate L (D.dir i))
  have he : z ⬝ᵥ whiteCovariance D L b k *ᵥ z =
      ‖assemble b z‖ ^ 2 + ∑ i, D.weight i * ⟪assemble b z, v i⟫_ℝ ^ 2 := by
    classical
    unfold whiteCovariance
    rw [add_mulVec, one_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum,
      ← real_inner_self_eq_norm_sq, assemble_square]
    congr 1
    · simp [dotProduct, pow_two]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, assemble_inner, pow_two]
    change D.weight i * (((fun j => -readout b k (v i) j) ⬝ᵥ z) *
      (z ⬝ᵥ (fun j => -readout b k (v i) j))) = _
    have hn : (z ⬝ᵥ (fun j => -readout b k (v i) j)) =
        -(∑ j, z j * readout b k (v i) j) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [dotProduct_comm (fun j => -readout b k (v i) j) z, hn]
    ring
  rw [he, ← assemble_square b z, real_inner_self_eq_norm_sq, whiteCovarianceBound,
    add_mul, one_mul, Finset.sum_mul]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ |D.weight i| * ⟪assemble b z, v i⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ _ := by
      change _ ≤ |D.weight i| * ‖v i‖ ^ 2 * ‖assemble b z‖ ^ 2
      rw [mul_assoc, mul_comm (‖v i‖ ^ 2), ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← sq_abs ⟪assemble b z, v i⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

private theorem wickCovariance_trace (D : Difference p n S) (L : ℝ)
    (b : WhiteBasis) (k : ℕ) (P : WickForm) :
    let B : Matrix (Fin k) (Fin k) ℝ := fun i j => P.matrix b i.val j.val
    (B * whiteCovariance D L b k).trace - B.trace =
      ∑ l, D.weight l *
        P.B (project b k (shift (dilate L (D.dir l)))) (project b k (shift (dilate L (D.dir l)))) := by
  classical
  intro B
  rw [← trace_sub, ← mul_sub_one B]
  change (∑ i : Fin k, ∑ j : Fin k, B i j *
    (whiteCovariance D L b k j i - if j = i then 1 else 0)) = _
  simp_rw [whiteCovariance_sub_entry, project, P.bilinear_assemble, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change P.matrix b i.val j.val * (D.weight l * (_ * _)) =
    D.weight l * (P.matrix b i.val j.val * (_ * _))
  ring

private theorem wickGaussian_scalar_le (D : Difference p n S) (L : ℝ)
    (b : WhiteBasis) (k : ℕ) (P : WickForm) :
    |P.r + ∑ l, D.weight l *
      P.B (project b k (shift (dilate L (D.dir l)))) (project b k (shift (dilate L (D.dir l))))| ≤
      |P.r| + ‖P.B‖ * (whiteCovarianceBound D L - 1) := by
  let v := fun i => shift (dilate L (D.dir i))
  apply (abs_add_le _ _).trans
  gcongr
  rw [whiteCovarianceBound, add_sub_cancel_left, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul, mul_left_comm]
  gcongr
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖P.B‖ * ‖project b k (v l)‖ * ‖project b k (v l)‖ :=
      (P.B (project b k (v l))).le_of_opNorm_le (P.B.le_opNorm _) _
    _ ≤ _ := by
      rw [pow_two, ← mul_assoc]
      gcongr <;> exact project_norm_le b k (v l)

private theorem wickPrefix_matrix_le (P : WickForm) (b : WhiteBasis) (k : ℕ) :
    (∑ i : Fin k, ∑ j : Fin k, P.matrix b i.val j.val ^ 2) ≤
      ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 := by
  have he : (∑ i : Fin k, ∑ j : Fin k, P.matrix b i.val j.val ^ 2) =
      ∑ ij ∈ (Finset.range k) ×ˢ (Finset.range k), P.matrix b ij.1 ij.2 ^ 2 := by
    rw [Finset.sum_product]
    calc
      _ = ∑ i : Fin k, ∑ j ∈ Finset.range k, P.matrix b i.val j ^ 2 :=
        Finset.sum_congr rfl fun i _ =>
          Fin.sum_univ_eq_sum_range (fun j => P.matrix b i.val j ^ 2) k
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun i => ∑ j ∈ Finset.range k, P.matrix b i j ^ 2) k
  rw [he]
  exact (P.hs b).sum_le_tsum _ fun _ _ => sq_nonneg _

private theorem wickPrefix_linear_le (P : WickForm) (b : WhiteBasis) (k : ℕ) :
    (∑ i : Fin k, P.linear b i.val ^ 2) ≤ ‖P.L‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => P.linear b i ^ 2) k]
  exact ((linear_square P.L b).1.sum_le_tsum _ fun _ _ => sq_nonneg _).trans
    (linear_square P.L b).2

/-- All Wick polynomials on the actual prior's spectral prefixes have
a common second-moment bound. The quadratic cost is Hilbert–Schmidt;
the shift in the mean costs only the signed finite covariance directions. -/
theorem white_prior_wickSquare_bound {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (P : WickForm) (k : ℕ) :
    (∫ x, P.poly b k x ^ 2 ∂QG.Witness.stateLaw ρ (F.joint b k)) ≤
      2 * (whiteCovarianceBound D L) ^ 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) +
      whiteCovarianceBound D L * ‖P.L‖ ^ 2 +
      (|P.r| + ‖P.B‖ * (whiteCovarianceBound D L - 1)) ^ 2 := by
  let Q := whiteCovariance D L b k
  let B : Matrix (Fin k) (Fin k) ℝ := fun i j => P.matrix b i.val j.val
  let C := whiteCovarianceBound D L
  have hB : Bᵀ = B := Matrix.ext fun i j => P.symm (b j.val) (b i.val)
  rw [white_prior_law F D ρ hL b k hρ]
  change (∫ x, wickPoly B (fun i => P.linear b i.val) P.r x ^ 2 ∂_) ≤ _
  apply (gaussian_wickSquare_bound Q B (whiteCovariance_posSemidef D hL b k)
    hB _ P.r C (whiteCovarianceBound_nonneg D L) (whiteCovariance_quadratic_le D L b)).trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (wickPrefix_matrix_le P b k)
    (by positivity)) (mul_le_mul_of_nonneg_left (wickPrefix_linear_le P b k)
      (whiteCovarianceBound_nonneg D L))) ?_
  rw [add_sub_assoc, wickCovariance_trace D L b k P]
  rw [← sq_abs (P.r + _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (wickGaussian_scalar_le D L b k P) _

end QG.Scalar.Geometry.PriorGaussian
