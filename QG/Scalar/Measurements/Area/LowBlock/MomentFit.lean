import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Finite-dimensional moment fits and compression of real rotation averages. -/

noncomputable section

open Set
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

private theorem exists_fin_convex_combination {α E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A : Set α} {F : α → E} {y : E}
    (hy : y ∈ convexHull ℝ (F '' A)) :
    ∃ n ≤ Module.finrank ℝ E + 1, ∃ (a : Fin n → α) (w : Fin n → ℝ),
      (∀ i, a i ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • F (a i) = y := by
  classical
  obtain ⟨ι, _, z, w, hz, hAffine, hpos, hsum, hy⟩ := eq_pos_convex_span_of_mem_convexHull hy
  choose a ha hza using fun i => hz (mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  have hdim := hAffine.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  refine ⟨Fintype.card ι, hdim, a ∘ e, w ∘ e,
    fun i => ha (e i), fun i => (hpos (e i)).le, ?_, ?_⟩
  · exact (Equiv.sum_comp e w).trans hsum
  · have h := Equiv.sum_comp e (fun i => w i • z i)
    simpa only [Function.comp_apply, hza] using h.trans hy

private theorem ball_subset_convexHull_of_support {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {d : ℝ} (hd : 0 < d) (hA : A.Nonempty)
    (hSupport : ∀ q : E, ‖q‖ = 1 → ∃ z ∈ A, d ≤ ⟪q,z⟫_ℝ) :
    Metric.ball (0 : E) d ⊆ convexHull ℝ A := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let C := convexHull ℝ A
  have hC : Convex ℝ C := convex_convexHull _ _
  have hclosed : Metric.closedBall (0 : E) d ⊆ closure C := by
    intro y hy
    by_contra hn
    obtain ⟨f, u, hsep, hu⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hn
    let q₀ := (InnerProductSpace.toDual ℝ E).symm f
    have hF (x : E) : f x = ⟪q₀,x⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
    have hf₀ : f ≠ 0 := by
      intro hf
      obtain ⟨z, hz⟩ := hA
      have hlt := (hsep z (subset_closure (subset_convexHull ℝ A hz))).trans hu
      simp [hf] at hlt
    have hq₀ : q₀ ≠ 0 := by
      intro hq
      exact hf₀ ((InnerProductSpace.toDual ℝ E).symm.injective (by simpa [q₀] using hq))
    let q := ‖q₀‖⁻¹ • q₀
    have hnorm : ‖q‖ = 1 := by
      rw [show q = ‖q₀‖⁻¹ • q₀ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq₀)]
    obtain ⟨z, hz, hdz⟩ := hSupport q hnorm
    have hlt : f z < f y := (hsep z (subset_closure (subset_convexHull ℝ A hz))).trans hu
    have hlt' : ⟪q,z⟫_ℝ < ⟪q,y⟫_ℝ := by
      simp only [q, real_inner_smul_left, ← hF]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr (norm_pos_iff.mpr hq₀))
    have hle : ⟪q,y⟫_ℝ ≤ d := by
      simpa only [hnorm, one_mul] using (real_inner_le_norm q y).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (norm_nonneg q))
    exact (not_lt_of_ge (hle.trans hdz)) hlt'
  have hball : Metric.ball (0 : E) d ⊆ closure C :=
    Metric.ball_subset_closedBall.trans hclosed
  have hspan : affineSpan ℝ A = ⊤ := by
    have hsub : C ⊆ affineSpan ℝ A := convexHull_min (subset_affineSpan ℝ A) (AffineSubspace.convex _)
    have hclosure := closure_minimal hsub (AffineSubspace.closed_of_finiteDimensional (affineSpan ℝ A))
    have htop := Metric.isOpen_ball.affineSpan_eq_top (Metric.nonempty_ball.mpr hd :
      (Metric.ball (0 : E) d).Nonempty)
    have h := affineSpan_mono ℝ (hball.trans hclosure)
    rw [htop, AffineSubspace.affineSpan_coe] at h
    exact top_unique h
  have hint : (interior C).Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have hball' := interior_maximal hball Metric.isOpen_ball
  rw [hC.interior_closure_eq_interior_of_nonempty_interior hint] at hball'
  exact hball'.trans interior_subset

/-- Every moment vector is a real sum of admissible pair outputs. The
weaker factor two allows arbitrary input spaces and admissible sets. -/
theorem exists_moment_fit {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set α) (F : α → E) (y : E) {d : ℝ} (hd : 0 < d)
    (hSupport : ∀ q : E, ‖q‖ = 1 → ∃ a ∈ A, d ≤ ⟪q,F a⟫_ℝ) :
    ∃ n ≤ Module.finrank ℝ E + 1, ∃ (a : Fin n → α) (w : Fin n → ℝ),
      (∀ i, a i ∈ A) ∧ ∑ i, w i • F (a i) = y ∧ ∑ i, |w i| ≤ 2*‖y‖/d := by
  classical
  by_cases hy : y = 0
  · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, (fun i => i.elim0), by simp [hy], by simp [hy]⟩
  let m := 2 * ‖y‖ / d
  have hm : 0 < m := by dsimp only [m]; positivity
  let x := m⁻¹ • y
  have hx : x ∈ Metric.ball (0 : E) d := by
    rw [mem_ball_zero_iff, show x = m⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm), ← div_eq_inv_mul, div_lt_iff₀ hm]
    have he : d * m = 2 * ‖y‖ := by dsimp only [m]; field_simp
    rw [he]
    exact lt_two_mul_self (norm_pos_iff.mpr hy)
  have hUnit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  obtain ⟨a₀, ha₀, _⟩ := hSupport _ hUnit
  have hxs := ball_subset_convexHull_of_support hd ⟨F a₀, mem_image_of_mem _ ha₀⟩ (fun q hq => by
    obtain ⟨a, ha, hval⟩ := hSupport q hq
    exact ⟨F a, mem_image_of_mem _ ha, hval⟩) hx
  obtain ⟨n, hn, a, w, ha, hw, hsum, hfit⟩ := exists_fin_convex_combination hxs
  refine ⟨n, hn, a, fun i => m * w i, ha, ?_, ?_⟩
  · simp_rw [mul_smul, ← Finset.smul_sum, hfit, show x = m⁻¹ • y from rfl, smul_smul,
      mul_inv_cancel₀ hm.ne', one_smul]
  · simp_rw [abs_of_nonneg (mul_nonneg hm.le (hw _))]
    rw [← Finset.mul_sum, hsum, mul_one]

/-- A supplied finite rotation average with signs absorbed in the admissible
inputs can be compressed in real tensor coordinates before linear evaluation. -/
theorem compress_rotation_average {α K E G : Type*} [Fintype K]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup G] [Module ℝ G]
    (A : Set α) (tensor : α → E) (eval : E →ₗ[ℝ] G)
    (a : K → α) (w : K → ℝ) (z : G) (price : ℝ)
    (ha : ∀ i, a i ∈ A) (hw : ∀ i, 0 ≤ w i) (hp : ∑ i, w i = price)
    (hz : ∑ i, w i • eval (tensor (a i)) = z) :
    ∃ n ≤ Module.finrank ℝ E + 1, ∃ (a' : Fin n → α) (w' : Fin n → ℝ),
      (∀ i, a' i ∈ A) ∧ ∑ i, w' i • eval (tensor (a' i)) = z ∧ ∑ i, |w' i| = price := by
  classical
  have hp₀ : 0 ≤ price := hp ▸ Finset.sum_nonneg (fun i _ => hw i)
  by_cases hzero : price = 0
  · have hsum : ∑ i, w i = 0 := hp.trans hzero
    have hzeroW (i : K) : w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hsum i (Finset.mem_univ i)
    have hz₀ : z = 0 := by simpa only [hzeroW, zero_smul, Finset.sum_const_zero] using hz.symm
    exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, (fun i => i.elim0), by simp [hz₀], by simp [hzero]⟩
  have hpPos := lt_of_le_of_ne hp₀ (Ne.symm hzero)
  let x := ∑ i, (price⁻¹ * w i) • tensor (a i)
  have hx : x ∈ convexHull ℝ (tensor '' A) := by
    refine (convex_convexHull _ _).sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr hp₀) (hw i)) ?_
      (fun i _ => subset_convexHull ℝ _ (mem_image_of_mem _ (ha i)))
    rw [← Finset.mul_sum, hp, inv_mul_cancel₀ hzero]
  obtain ⟨n, hn, a', w', ha', hw', hsum, heq⟩ := exists_fin_convex_combination hx
  refine ⟨n, hn, a', fun i => price * w' i, ha', ?_, ?_⟩
  · simp_rw [mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum, heq]
    rw [← map_smul]
    simp_rw [x, Finset.smul_sum, smul_smul, ← mul_assoc, mul_inv_cancel₀ hzero, one_mul, map_sum, map_smul]
    exact hz
  · simp_rw [abs_of_nonneg (mul_nonneg hpPos.le (hw' _))]
    rw [← Finset.mul_sum, hsum, mul_one]

end QG.Scalar.Measurements.Area.LowBlock
