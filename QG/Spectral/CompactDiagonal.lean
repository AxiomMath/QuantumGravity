import QG.Spectral.Perturbation
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.Cofinite

/-! Compact diagonal maps and shifted inverses on maximal diagonal graphs. -/

noncomputable section

open Filter
open scoped Topology lp InnerProductSpace BigOperators

namespace QG.Spectral
open ScalarModel

variable {H : Hilbert} {ι : Type*}

private theorem repr_norm_le {b : HilbertBasis ι ℂ H.E} {u v : H.E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖b.repr u i‖ ≤ C * ‖b.repr v i‖) :
    ‖u‖ ≤ C * ‖v‖ := by
  have hm : ‖b.repr u‖ ≤ ‖(C : ℂ) • b.repr v‖ := by
    refine lp.norm_mono (by norm_num) fun i => ?_
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hC] using h i
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC,
    LinearIsometryEquiv.norm_map] using hm

private def diagonalLinear (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : H.E →ₗ[ℂ] H.E := by
  let f (x : H.E) : ℓ²(ι, ℂ) :=
    ⟨fun i => d i * b.repr x i, (lp.memℓp ((C : ℂ) • b.repr x)).mono' (fun i => by
      rw [norm_mul, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _))⟩
  let L : H.E →ₗ[ℂ] ℓ²(ι, ℂ) :=
    { toFun := f
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        simp only [f, lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        simp only [f, lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  exact b.repr.symm.toLinearEquiv.toLinearMap.comp L

private theorem diagonalLinear_repr (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) (x : H.E) (i : ι) :
    b.repr (diagonalLinear b d hC hd x) i = d i * b.repr x i := by
  change b.repr (b.repr.symm _) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- A bounded diagonal multiplier in Hilbert-basis coordinates. -/
def boundedDiagonal (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : Op H :=
  (diagonalLinear b d hC hd).mkContinuous C fun x =>
    repr_norm_le (b := b) hC fun i => by
      rw [diagonalLinear_repr, norm_mul]
      exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)

theorem boundedDiagonal_repr (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) (x : H.E) (i : ι) :
    b.repr (boundedDiagonal b d hC hd x) i = d i * b.repr x i :=
  diagonalLinear_repr b d hC hd x i

private def diagonalTruncation (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ) (s : Finset ι) : Op H :=
  ∑ j ∈ s, d j • InnerProductSpace.rankOne ℂ (b j) (b j)

open scoped Classical in
private theorem diagonalTruncation_repr (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ)
    (s : Finset ι) (x : H.E) (i : ι) :
    b.repr (diagonalTruncation b d s x) i = if i ∈ s then d i * b.repr x i else 0 := by
  classical
  rw [diagonalTruncation, sum_apply, map_sum]
  simp only [lp.coeFn_sum, Finset.sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, ← b.repr_apply_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private theorem diagonalTruncation_compact (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ)
    (s : Finset ι) : IsCompactOperator (diagonalTruncation b d s) := by
  change diagonalTruncation b d s ∈ compactOperator (RingHom.id ℂ) H.E H.E
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  change IsCompactOperator (InnerProductSpace.rankOne ℂ (b i) (b i))
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b i))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (b i))

private theorem finite_exception {d : ι → ℂ} (hd : Tendsto d cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : {i | ¬ ‖d i‖ < ε}.Finite := by
  apply eventually_cofinite.mp
  simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hd ε hε

/-- A diagonal sequence tending to zero along the cofinite filter gives a compact operator. -/
theorem exists_compactDiagonal (b : HilbertBasis ι ℂ H.E) (d : ι → ℂ)
    (hd : Tendsto d cofinite (𝓝 0)) :
    ∃ R : Op H, IsCompactOperator R ∧ ∀ x i, b.repr (R x) i = d i * b.repr x i := by
  classical
  have hs := finite_exception hd zero_lt_one
  obtain ⟨C, hC⟩ := ((hs.image (fun i => ‖d i‖)).insert 1).bddAbove
  have h1 : 1 ≤ C := hC (Set.mem_insert _ _)
  have hbound (i : ι) : ‖d i‖ ≤ C := by
    by_cases hi : ‖d i‖ < 1
    · exact hi.le.trans h1
    · exact hC (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
  let R := boundedDiagonal b d (zero_le_one.trans h1) hbound
  have hrepr (x : H.E) (i : ι) : b.repr (R x) i = d i * b.repr x i :=
    boundedDiagonal_repr b d _ hbound x i
  refine ⟨R, isCompactOperator_of_tendsto (l := atTop) (F := diagonalTruncation b d) ?_
    (Eventually.of_forall (diagonalTruncation_compact b d)), hrepr⟩
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let s := (finite_exception hd (half_pos hε)).toFinset
  refine ⟨s, fun t hst => ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  apply repr_norm_le (b := b) (half_pos hε).le
  intro i
  change ‖b.repr (diagonalTruncation b d t x - R x) i‖ ≤ ε / 2 * ‖b.repr x i‖
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, diagonalTruncation_repr, hrepr]
  by_cases hi : i ∈ t
  · simp only [hi, ite_true, sub_self, norm_zero]
    positivity
  · have hd' : ‖d i‖ < ε / 2 := by
      by_contra hn
      exact hi (hst ((Set.Finite.mem_toFinset _).mpr hn))
    simp only [hi, ite_false, zero_sub, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right hd'.le (norm_nonneg _)

variable {T : PartialOp H} {eigenvalue : ι → ℝ} {z : ℂ}

private theorem diagonalInverse_tendsto (heigen : Tendsto eigenvalue cofinite atTop) :
    Tendsto (fun i => ((eigenvalue i : ℂ) - z)⁻¹) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  have hnorm : Tendsto (fun i => ‖(eigenvalue i : ℂ) - z‖) cofinite atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [heigen.eventually_ge_atTop (M + ‖z‖)] with i hi
    have he : eigenvalue i ≤ ‖(eigenvalue i : ℂ) - z‖ + ‖z‖ := calc
      eigenvalue i ≤ ‖(eigenvalue i : ℂ)‖ := by rw [Complex.norm_real]; exact Real.le_norm_self _
      _ ≤ _ := norm_le_norm_sub_add _ _
    linarith
  exact hnorm.inv_tendsto_atTop

/-- The maximal diagonal graph has a compact inverse at each shift that avoids the diagonal. -/
theorem compact_resolvent_diagonal (b : HilbertBasis ι ℂ H.E)
    (hg : ∀ v w, Graph T v w ↔ ∀ i, b.repr w i = (eigenvalue i : ℂ) * b.repr v i)
    (heigen : Tendsto eigenvalue cofinite atTop) (hz : ∀ i, (eigenvalue i : ℂ) - z ≠ 0) :
    ∃ R : Op H, IsCompactOperator R ∧ InverseAt T z R := by
  obtain ⟨R, hc, hr⟩ := exists_compactDiagonal b (fun i => ((eigenvalue i : ℂ) - z)⁻¹)
    (diagonalInverse_tendsto heigen)
  refine ⟨R, hc, ?_⟩
  intro v w
  have he (i : ι) :
      b.repr (R (w - z • v)) i = ((eigenvalue i : ℂ) - z)⁻¹ * (b.repr w i - z * b.repr v i) := by
    rw [hr]
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  constructor
  · intro hv
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [he, (hg _ _).mp hv i, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (hz i), one_mul]
  · intro hv
    apply (hg _ _).mpr
    intro i
    have hh := congrArg (fun x => b.repr x i) hv
    rw [he] at hh
    have hh' := congrArg (((eigenvalue i : ℂ) - z) * ·) hh
    dsimp only at hh'
    rw [← mul_assoc, mul_inv_cancel₀ (hz i), one_mul, sub_mul] at hh'
    linear_combination hh'

/-- Coordinates of a shifted inverse follow from the forward graph equation. -/
theorem inverseAt_diagonal_repr (b : HilbertBasis ι ℂ H.E)
    (hg : ∀ v w, Graph T v w ↔ ∀ i, b.repr w i = (eigenvalue i : ℂ) * b.repr v i)
    (hz : ∀ i, (eigenvalue i : ℂ) - z ≠ 0) {R : Op H} (hR : InverseAt T z R) (x : H.E) (i : ι) :
    b.repr (R x) i = ((eigenvalue i : ℂ) - z)⁻¹ * b.repr x i := by
  have he := (hg _ _).mp (hR.graph x) i
  simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at he
  apply (eq_inv_mul_iff_mul_eq₀ (hz i)).mpr
  rw [sub_mul]
  linear_combination -he

/-- For a nonnegative diagonal, the inverse of `T + c` and its composition with `T`
have norms bounded by `1 / c` and `1`, respectively. -/
theorem compact_resolvent_diagonal_nonneg (b : HilbertBasis ι ℂ H.E)
    (hg : ∀ v w, Graph T v w ↔ ∀ i, b.repr w i = (eigenvalue i : ℂ) * b.repr v i)
    (heigen : Tendsto eigenvalue cofinite atTop) (hpos : ∀ i, 0 ≤ eigenvalue i) {c : ℝ} (hc : 0 < c) :
    ∃ R : Op H, IsCompactOperator R ∧ InverseAt T (-(c : ℂ)) R ∧ ‖R‖ ≤ 1 / c ∧
      ∀ x : H.E, ‖x + (-(c : ℂ)) • R x‖ ≤ ‖x‖ := by
  have hp (i : ι) : 0 < eigenvalue i + c := add_pos_of_nonneg_of_pos (hpos i) hc
  have hn (i : ι) : ‖(eigenvalue i : ℂ) - (-(c : ℂ))‖ = eigenvalue i + c := by
    rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (hp i).le]
  have hz (i : ι) : (eigenvalue i : ℂ) - (-(c : ℂ)) ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hp i)
  obtain ⟨R, hcomp, hR⟩ := compact_resolvent_diagonal b hg heigen hz
  refine ⟨R, hcomp, hR, R.opNorm_le_bound (by positivity) fun x => ?_, fun x => ?_⟩
  · apply repr_norm_le (b := b) (by positivity)
    intro i
    rw [inverseAt_diagonal_repr b hg hz hR, norm_mul, norm_inv, hn, one_div]
    gcongr
    exact le_add_of_nonneg_left (hpos i)
  · have he : ‖x + (-(c : ℂ)) • R x‖ ≤ 1 * ‖x‖ := by
      apply repr_norm_le (b := b) zero_le_one
      intro i
      rw [(hg _ _).mp (hR.graph x) i, inverseAt_diagonal_repr b hg hz hR, norm_mul, norm_mul,
        norm_inv, hn, Complex.norm_real, Real.norm_of_nonneg (hpos i), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← div_eq_mul_inv, div_le_one (hp i)]
      exact le_add_of_nonneg_right hc.le
    simpa only [one_mul] using he

end QG.Spectral
