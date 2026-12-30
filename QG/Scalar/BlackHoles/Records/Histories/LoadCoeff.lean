import QG.Canonical.BlackHoles.Driven
import QG.Scalar.BlackHoles.Records.Memory.Subadditive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Inner products and offset variation of the loading coefficients. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.Witness
open QG.ScalarModel.BH.Driven (Mesh D massLevel)
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {field : Field x} {J : ℝ} {F : Barrier}
  {f : Factors x} {B : QG.Canonical.BH.System field f J F} {i : Bool} {R : ℝ}
  {d : Mesh} {s₀ : ℕ} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
  (L : Load A i h d s₀ ε δ)

private def loadBasis : OrthonormalBasis (Fin L.old × Fin L.rem) ℂ L.H.E :=
  productBasis L.split (EuclideanSpace.basisFun (Fin L.old) ℂ)
    (EuclideanSpace.basisFun (Fin L.rem) ℂ)

private def loadOffset (j : Fin L.rem) : ℝ := L.cell j - massLevel d R s₀

private def loadRow (v : Letters.E) (a : Fin L.old) (ρ : ℝ) : (Dits L.rem).E :=
  ∑ j : Fin L.rem,
    (cis (ρ * loadOffset L j) * ⟪loadBasis L (a, j), L.ψ v⟫_ℂ) • ket j

private theorem load_phaseAt_ket (ρ : ℝ) (j : Fin L.rem) :
    L.phaseAt ρ (ket j) = cis (ρ * loadOffset L j) • ket j := by
  have hdiag (l : Fin L.rem) : (diag l) (ket j) = if l = j then ket l else 0 := by
    rw [diag, mu_ket l l j]
    split <;> simp_all
  simp only [Load.phaseAt, sum_apply, smul_apply, hdiag, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, loadOffset]

private theorem load_coeff_eq_inner (v : Letters.E) (a : Fin L.old)
    (r : Fin (D d R s₀)) (ρ : ℝ) :
    L.coeff v a r ρ = ⟪ket r, L.W (loadRow L v a ρ)⟫_ℂ := by
  simp only [Load.coeff, loadRow, loadBasis, productBasis_apply, map_sum, map_smul, inner_sum,
    inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [load_phaseAt_ket L ρ j, map_smul, inner_smul_right]
  simp only [ket]
  ring

private theorem loadRow_coord (v : Letters.E) (a : Fin L.old) (ρ : ℝ) (j : Fin L.rem) :
    ⟪ket j, loadRow L v a ρ⟫_ℂ =
      cis (ρ * loadOffset L j) * ⟪loadBasis L (a, j), L.ψ v⟫_ℂ := by
  have hket (l : Fin L.rem) : ⟪ket j, ket l⟫_ℂ = if j = l then 1 else 0 := by
    rw [ket_inner j l]
    split <;> simp_all
  simp only [loadRow, inner_sum, inner_smul_right, hket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem load_ket_pair {ι : Type} [Fintype ι] (v w : (Register ι).E) :
    (∑ j : ι, ⟪ket j, v⟫_ℂ * conj ⟪ket j, w⟫_ℂ) = ⟪w, v⟫_ℂ := by
  simpa only [ket, inner_conj_symm, mul_comm] using
    (EuclideanSpace.basisFun ι ℂ).sum_inner_mul_inner w v

private theorem load_norm_cis (y : ℝ) : ‖cis y‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal y

private theorem load_cis_pair (y : ℝ) : cis y * conj (cis y) = 1 := by
  rw [Complex.mul_conj', load_norm_cis, Complex.ofReal_one, one_pow]

/-- Tracing the loaded grid preserves every matrix entry on the old
register, including entries between different old labels. -/
theorem load_coeff_old_pair (v w : Letters.E) (l m : Fin L.old) (ρ : ℝ) :
    (∑ r : Fin (D d R s₀), L.coeff v l r ρ * conj (L.coeff w m r ρ)) =
      ∑ j : Fin L.rem, ⟪L.split.pair (ket l) (ket j), L.ψ v⟫_ℂ *
        conj ⟪L.split.pair (ket m) (ket j), L.ψ w⟫_ℂ := by
  simp only [load_coeff_eq_inner, load_ket_pair, L.W.inner_map_map]
  rw [← load_ket_pair (loadRow L v l ρ) (loadRow L w m ρ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [loadRow_coord L v l ρ j, loadRow_coord L w m ρ j, map_mul]
  have hcheck (a : Fin L.old) : loadBasis L (a, j) = L.split.pair (ket a) (ket j) :=
    productBasis_apply _ _ _ _
  rw [← hcheck l, ← hcheck m]
  linear_combination
    (⟪loadBasis L (l, j), L.ψ v⟫_ℂ * conj ⟪loadBasis L (m, j), L.ψ w⟫_ℂ) *
      load_cis_pair (ρ * loadOffset L j)

/-- At each offset, the loading coefficients preserve the incoming inner product. -/
theorem load_coeff_pair (v w : Letters.E) (ρ : ℝ) :
    (∑ a : Fin L.old, ∑ r : Fin (D d R s₀),
      L.coeff v a r ρ * conj (L.coeff w a r ρ)) = ⟪w, v⟫_ℂ := by
  have hb (a : Fin L.old) (j : Fin L.rem) :
      loadBasis L (a, j) = L.split.pair (ket a) (ket j) := productBasis_apply _ _ _ _
  simp only [load_coeff_old_pair, ← hb]
  simpa only [Fintype.sum_prod_type, inner_conj_symm, mul_comm, L.ψ.inner_map_map] using
    (loadBasis L).sum_inner_mul_inner (L.ψ w) (L.ψ v)

private theorem load_cis_sub_le (p q : ℝ) : ‖cis p - cis q‖ ≤ ‖p - q‖ := by
  have hphase : cis (p - q) * cis q = cis p := by
    rw [cis, cis, cis, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  calc
    _ = ‖(cis (p - q) - 1) * cis q‖ := by rw [sub_mul, one_mul, hphase]
    _ = ‖cis (p - q) - 1‖ := by rw [norm_mul, load_norm_cis, mul_one]
    _ ≤ _ := Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem load_width_marginal (v : Letters.E) (j : Fin L.rem) :
    (∑ a : Fin L.old, ‖⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2) =
      (ev (L.ψ v) (L.split.right.pull (diag j))).re := by
  let e := loadBasis L
  let y := L.ψ v
  let T := L.split.right.pull (diag j)
  have hT (p : Fin L.old × Fin L.rem) :
      T (e p) = if j = p.2 then e p else 0 := by
    simp only [T, e, loadBasis, productBasis_apply, L.split.second]
    change L.split.pair (ket p.1) ((diag j) (ket p.2)) =
      if j = p.2 then L.split.pair (ket p.1) (ket p.2) else 0
    rw [diag, mu_ket j j p.2]
    split_ifs with hp
    · rw [hp]
    · change pairWith (swapLegs L.split) (ket p.1) 0 = 0
      exact map_zero _
  have hy : ⟪y, T y⟫_ℂ =
      ∑ p : Fin L.old × Fin L.rem,
        if j = p.2 then ⟪e p, y⟫_ℂ * ⟪y, e p⟫_ℂ else 0 := by
    nth_rw 2 [← e.sum_repr' y]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hT, apply_ite,
      inner_zero_right, mul_zero]
  change _ = Complex.re ⟪y, T y⟫_ℂ
  rw [hy, Fintype.sum_prod_type, Complex.re_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ‖⟪e (a, j), y⟫_ℂ‖ ^ 2 = RCLike.re (⟪e (a, j), y⟫_ℂ * ⟪y, e (a, j)⟫_ℂ)
  rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm y (e (a, j)), pow_two]

/-- The loading widths bound the squared coefficient displacement between two offsets. -/
theorem load_coeff_shift (v : Letters.E) (hv : ‖v‖ = 1) (ρ σ : ℝ) :
    (∑ a : Fin L.old, ∑ r : Fin (D d R s₀),
      ‖L.coeff v a r ρ - L.coeff v a r σ‖ ^ 2) ≤ (ρ - σ) ^ 2 * R ^ (2 * ε) := by
  have hrow (a : Fin L.old) :
      (∑ r : Fin (D d R s₀), ‖L.coeff v a r ρ - L.coeff v a r σ‖ ^ 2) =
        ∑ j : Fin L.rem,
          ‖(cis (ρ * loadOffset L j) - cis (σ * loadOffset L j)) *
            ⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2 := by
    simp_rw [load_coeff_eq_inner, ← inner_sub_right, ← map_sub]
    change (∑ r : Fin (D d R s₀), ‖⟪EuclideanSpace.basisFun _ ℂ r,
      L.W (loadRow L v a ρ - loadRow L v a σ)⟫_ℂ‖ ^ 2) = _
    rw [OrthonormalBasis.sum_sq_norm_inner_right, L.W.norm_map,
      ← (EuclideanSpace.basisFun (Fin L.rem) ℂ).sum_sq_norm_inner_right]
    change (∑ j : Fin L.rem, ‖⟪ket j, loadRow L v a ρ - loadRow L v a σ⟫_ℂ‖ ^ 2) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right, loadRow_coord L v a ρ j, loadRow_coord L v a σ j, sub_mul]
  have hpoint (a : Fin L.old) (j : Fin L.rem) :
      ‖(cis (ρ * loadOffset L j) - cis (σ * loadOffset L j)) *
        ⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2 ≤
        (ρ - σ) ^ 2 * (loadOffset L j) ^ 2 * ‖⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2 := by
    have hc := load_cis_sub_le (ρ * loadOffset L j) (σ * loadOffset L j)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hc
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [mul_pow, sq_abs, sq_abs] at hsquare
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  calc
    _ ≤ ∑ a : Fin L.old, ∑ j : Fin L.rem,
        (ρ - σ) ^ 2 * (loadOffset L j) ^ 2 * ‖⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2 := by
      simp only [hrow]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hpoint a j
    _ = (ρ - σ) ^ 2 * ∑ j : Fin L.rem, (loadOffset L j) ^ 2 *
        (ev (L.ψ v) (L.split.right.pull (diag j))).re := by
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, load_width_marginal]
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.widths.2 v hv) (sq_nonneg _)


private theorem load_cis_symmetric_le (u : ℝ) : ‖cis u + cis (-u) - 2‖ ≤ u ^ 2 := by
  have hconj : cis (-u) = conj (cis u) := by
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  have hprod : cis u + conj (cis u) - 2 = -(cis u - 1) * conj (cis u - 1) := by
    rw [map_sub, map_one, neg_mul, sub_mul, mul_sub, load_cis_pair]
    ring
  rw [hconj, hprod, norm_mul, norm_neg, Complex.norm_conj, ← pow_two]
  have h := load_cis_sub_le u 0
  rw [sub_zero, show cis 0 = 1 by simp [cis], Real.norm_eq_abs] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq_abs _)

/-- The squared symmetric displacement of the loading coefficients is
controlled by the fourth centered moment of the actual incident level. -/
theorem load_coeff_symmetric_shift (v : Letters.E) (ρ : ℝ) :
    (∑ a : Fin L.old, ∑ r : Fin (D d R s₀),
      ‖L.coeff v a r ρ + L.coeff v a r (-ρ) - 2 * L.coeff v a r 0‖ ^ 2) ≤
      ρ ^ 4 * ∑ j : Fin L.rem, (L.cell j - massLevel d R s₀) ^ 4 *
        (ev (L.ψ v) (L.split.right.pull (diag j))).re := by
  let m (j : Fin L.rem) := cis (ρ * loadOffset L j) + cis (-(ρ * loadOffset L j)) - 2
  have hrow (a : Fin L.old) :
      (∑ r : Fin (D d R s₀),
        ‖L.coeff v a r ρ + L.coeff v a r (-ρ) - 2 * L.coeff v a r 0‖ ^ 2) =
      ∑ j : Fin L.rem, ‖m j * ⟪loadBasis L (a, j), L.ψ v⟫_ℂ‖ ^ 2 := by
    let y := loadRow L v a ρ + loadRow L v a (-ρ) - (2 : ℂ) • loadRow L v a 0
    have he (r : Fin (D d R s₀)) :
        L.coeff v a r ρ + L.coeff v a r (-ρ) - 2 * L.coeff v a r 0 =
          ⟪ket r, L.W y⟫_ℂ := by
      simp only [y, map_sub, map_add, map_smul, inner_sub_right, inner_add_right,
        inner_smul_right, load_coeff_eq_inner]
    simp only [he]
    change (∑ r : Fin (D d R s₀), ‖⟪EuclideanSpace.basisFun _ ℂ r,L.W y⟫_ℂ‖ ^ 2) = _
    rw [OrthonormalBasis.sum_sq_norm_inner_right, L.W.norm_map,
      ← (EuclideanSpace.basisFun (Fin L.rem) ℂ).sum_sq_norm_inner_right]
    change (∑ j : Fin L.rem, ‖⟪ket j,y⟫_ℂ‖ ^ 2) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [y, inner_sub_right, inner_add_right, inner_smul_right, m, sub_mul, add_mul]
    rw [loadRow_coord L v a ρ j, loadRow_coord L v a (-ρ) j, loadRow_coord L v a 0 j]
    simp only [neg_mul, zero_mul, show cis 0 = 1 by simp [cis], one_mul]
  calc
    _ ≤ ∑ a : Fin L.old, ∑ j : Fin L.rem,
        ρ ^ 4 * (loadOffset L j) ^ 4 * ‖⟪loadBasis L (a, j),L.ψ v⟫_ℂ‖ ^ 2 := by
      simp only [hrow]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, mul_pow]
      have hj := pow_le_pow_left₀ (norm_nonneg _) (load_cis_symmetric_le (ρ * loadOffset L j)) 2
      have hj' := mul_le_mul_of_nonneg_right hj (sq_nonneg ‖⟪loadBasis L (a, j),L.ψ v⟫_ℂ‖)
      refine hj'.trans_eq ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, load_width_marginal, loadOffset]

end QG.Scalar.Records
