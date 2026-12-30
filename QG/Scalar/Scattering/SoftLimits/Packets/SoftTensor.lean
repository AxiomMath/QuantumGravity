import QG.Scalar.Fields.Returns.Laws.RareSymbol
import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.PhaseSpace.Rest

/-! The apparent soft collinear pole is canceled by the transverse projection. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (transverse project_rank_one inner_transverse real_inner_sum)

private theorem norm_matrix_sq (A : Mat3) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem norm_transverse_sq (l x : Space3) (hl : ‖l‖ = 1) :
    ‖transverse l x‖ ^ 2 = ‖x‖ ^ 2 - ⟪l, x⟫_ℝ ^ 2 := by
  rw [transverse, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    real_inner_comm x l, hl]
  simp only [one_pow, div_one, mul_one, sq_abs]
  ring

private theorem project_transverse_apply (l x : Space3) (hl : ‖l‖ = 1) (i : Axis) :
    ∑ j, Project l i j * transverse l x j = transverse l x i := by
  let y := transverse l x
  have hn : l ≠ 0 := by intro h; simp [h] at hl
  have horth : ∑ j, l j * y j = 0 := by
    rw [← real_inner_sum]
    exact inner_transverse l x hn
  have h (j : Axis) : Project l i j * y j = y j * kr i j - l i * (l j * y j) := by
    simp only [Project, Matrix.of_apply, hl, one_pow, div_one]
    ring
  change ∑ j, Project l i j * y j = y i
  simp_rw [h, Finset.sum_sub_distrib, sum_mul_kr, ← Finset.mul_sum, horth, mul_zero, sub_zero]

/-- The Frobenius norm of the TT projection of a rank-one tensor has the
exact squared value `‖x⊥‖⁴/2` in the two-dimensional transverse space. -/
theorem tt_rank_one_norm_sq (l x : Space3) (hl : ‖l‖ = 1) :
    ‖TTproject l (Matrix.of fun i j => x i * x j)‖ ^ 2 = ‖transverse l x‖ ^ 4 / 2 := by
  let y := transverse l x
  let s := ‖y‖ ^ 2
  have hn : l ≠ 0 := by intro h; simp [h] at hl
  have hy : (∑ i : Axis, (y i) ^ 2) = s := (EuclideanSpace.real_norm_sq_eq y).symm
  have hP : ∑ i : Axis, ∑ j : Axis, (Project l i j) ^ 2 = 2 := by
    calc
      _ = ∑ i : Axis, ∑ j : Axis, Project l i j * Project l j i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [project_symm l j i, pow_two]
      _ = ∑ i : Axis, Project l i i := Finset.sum_congr rfl fun i _ => project_idempotent hn i i
      _ = 2 := project_trace hn
  have hY : ∑ i : Axis, ∑ j : Axis, (y i)^2 * (y j)^2 = s ^ 2 := by
    simp_rw [← Finset.mul_sum, hy, ← Finset.sum_mul, hy, pow_two]
  have hYP : ∑ i : Axis, ∑ j : Axis, y i * (Project l i j * y j) = s := by
    simp_rw [← Finset.mul_sum]
    have hyP (i : Axis) : ∑ j, Project l i j * y j = y i := project_transverse_apply l x hl i
    simp_rw [hyP]
    exact (Finset.sum_congr rfl fun i _ => (pow_two (y i)).symm).trans hy
  rw [norm_matrix_sq]
  simp_rw [project_rank_one l x hn]
  change (∑ i : Axis, ∑ j : Axis, (y i * y j - s / 2 * Project l i j) ^ 2) = _
  have hterm (i j : Axis) :
      (y i * y j - s / 2 * Project l i j)^2 =
        (y i)^2 * (y j)^2 - s * (y i * (Project l i j * y j)) + (s/2)^2 * (Project l i j)^2 := by
    ring
  calc
    _ = (∑ i : Axis, ∑ j : Axis, (y i)^2 * (y j)^2) -
        s * (∑ i : Axis, ∑ j : Axis, y i * (Project l i j * y j)) +
        (s / 2)^2 * (∑ i : Axis, ∑ j : Axis, (Project l i j)^2) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := ?_
  rw [hY, hYP, hP]
  dsimp [s, y]
  ring

/-- The canonical soft tensor has a uniform collinear bound, including the
totalized zero denominator, for every future null momentum and unit direction. -/
theorem norm_Tsoft_le (p : Four) (hp : p.1 = ‖p.2‖) (l : Space3) (hl : ‖l‖ = 1) :
    ‖Tsoft p l‖ ≤ 2 * p.1 := by
  let b := ⟪p.2, l⟫_ℝ
  let q := TTproject l (Matrix.of fun i j => p.2 i * p.2 j)
  have he : 0 ≤ p.1 := hp ▸ norm_nonneg _
  have hb : b ≤ p.1 := by simpa only [b, hp, hl, mul_one] using real_inner_le_norm p.2 l
  have hq : ‖q‖ ≤ ‖transverse l p.2‖ ^ 2 := by
    have hnorm : ‖q‖ ^ 2 = ‖transverse l p.2‖ ^ 4 / 2 := tt_rank_one_norm_sq l p.2 hl
    exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (by nlinarith)
  have ht : ‖transverse l p.2‖ ^ 2 ≤ 2 * p.1 * (p.1 - b) := by
    rw [norm_transverse_sq l p.2 hl, ← hp, real_inner_comm p.2 l]
    dsimp only [b]
    nlinarith [sq_nonneg (p.1 - ⟪p.2, l⟫_ℝ)]
  change ‖(p.1 - b)⁻¹ • q‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hb)),
    ← div_eq_inv_mul]
  exact div_le_of_le_mul₀ (sub_nonneg.mpr hb) (by positivity) (hq.trans ht)

end QG.Scalar.Scattering
