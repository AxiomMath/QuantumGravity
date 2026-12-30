import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Smooth invariant cutoffs on the actual regular hard shape charts. -/

noncomputable section

open Set Filter QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace QG.Scalar.Binding.PressureHardShapeCutoff

open MovingHardQuotient

/-- Labelled Gram coordinates separate orthogonal hard shapes. -/
def gram {n : ℕ} (y : Shell n) : Fin n × Fin n → ℝ :=
  fun ij => ⟪y ij.1, y ij.2⟫_ℝ

theorem gram_smooth (n : ℕ) : ContDiff ℝ ∞ (gram (n := n)) := by
  apply contDiff_pi.2
  intro ij
  exact (contDiff_apply ℝ Space3 ij.1).inner ℝ (contDiff_apply ℝ Space3 ij.2)

theorem gram_rotation {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Shell n) :
    gram (R ∘ y) = gram y := by
  funext ij
  exact R.inner_map_map _ _

private theorem regular_spans {n : ℕ} (hn : 4 ≤ n) {y : Shell n}
    (hy : y ∈ MovingHardGeometry.regular n) : Submodule.span ℝ (range y) = ⊤ := by
  let e : Fin 4 ↪ Fin n := Fin.castLEEmb hn
  have hAff := hy.2 e e.injective
  have hFull : vectorSpan ℝ (range (y ∘ e)) = (⊤ : Submodule ℝ Space3) :=
    hAff.vectorSpan_eq_of_le_of_card_eq_finrank_add_one le_top
      (by simp [finrank_euclideanSpace])
  have hle : vectorSpan ℝ (range (y ∘ e)) ≤ Submodule.span ℝ (range y) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_range_self (0 : Fin 4)), Submodule.span_le]
    intro v hv
    obtain ⟨z, ⟨i, rfl⟩, rfl⟩ := hv
    exact Submodule.sub_mem _ (Submodule.subset_span (mem_range_self (e i)))
      (Submodule.subset_span (mem_range_self (e 0)))
  exact top_le_iff.mp (hFull ▸ hle)

private theorem norm_combination_eq {n : ℕ} {y z : Shell n} (h : gram y = gram z) (a : Fin n → ℝ) :
    ‖Fintype.linearCombination ℝ y a‖ = ‖Fintype.linearCombination ℝ z a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, Fintype.linearCombination_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show ⟪y j, y i⟫_ℝ = ⟪z j, z i⟫_ℝ from congrFun h (j, i)]

theorem gram_eq_isometry {n : ℕ} (hn : 4 ≤ n) {y z : Shell n}
    (hy : y ∈ MovingHardGeometry.regular n) (h : gram y = gram z) :
    ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, z = R ∘ y := by
  let A := Fintype.linearCombination ℝ y
  let B := Fintype.linearCombination ℝ z
  have hA : A.range = ⊤ := by rw [Fintype.range_linearCombination, regular_spans hn hy]
  obtain ⟨S, hS⟩ := A.exists_rightInverse_of_surjective hA
  have hSA (v : Space3) : A (S v) = v := by
    exact DFunLike.congr_fun hS v
  have hNorm (a : Fin n → ℝ) : ‖A a‖ = ‖B a‖ := norm_combination_eq h a
  let T : Space3 →ₗᵢ[ℝ] Space3 := ⟨B.comp S, fun v => (hNorm (S v)).symm.trans (congrArg norm (hSA v))⟩
  have hT : Function.Surjective T := LinearMap.surjective_of_injective T.injective
  refine ⟨LinearIsometryEquiv.ofSurjective T hT, ?_⟩
  funext i
  change z i = B (S (y i))
  have ha : A (S (y i) - Pi.single i 1) = 0 := by
    rw [map_sub, hSA, Fintype.linearCombination_apply_single, one_smul, sub_self]
  have hb : B (S (y i) - Pi.single i 1) = 0 := by
    apply norm_eq_zero.mp
    rw [← hNorm, ha, norm_zero]
  rw [map_sub, Fintype.linearCombination_apply_single, one_smul] at hb
  exact (sub_eq_zero.mp hb).symm

private theorem normalizedShape_compact (n : ℕ) : IsCompact (normalizedShapeSpace n) := by
  apply (isCompact_closedBall (0 : Shell n) 1).of_isClosed_subset (normalizedShapeSpace_closed n)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)).trans_eq hy.2

private def gramDistance {n : ℕ} (y z : Shell n) : ℝ :=
  ∑ ij : Fin n × Fin n, (gram z ij - gram y ij) ^ 2

private theorem gramDistance_zero {n : ℕ} {y z : Shell n} (h : gramDistance y z = 0) :
    gram y = gram z := by
  funext ij
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    sq_nonneg (gram z k - gram y k))).mp h ij (Finset.mem_univ _)
  nlinarith

private theorem gramDistance_smooth {n : ℕ} (y : Shell n) : ContDiff ℝ ∞ (gramDistance y) := by
  apply ContDiff.sum
  intro i _
  exact (((contDiff_apply ℝ ℝ i).comp (gram_smooth n)).sub contDiff_const).pow 2

private theorem gramDistance_nonneg {n : ℕ} (y z : Shell n) : 0 ≤ gramDistance y z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A nonnegative globally smooth invariant cutoff is one near a chosen
regular shape and has normalized support inside its physical band. -/
theorem exists_band_cutoff {n : ℕ} (hn : 4 ≤ n) (F : Bands n) (q : ℕ)
    {y : Shell n} (hy : y ∈ F.sets q) :
    ∃ χ : Shell n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (R ∘ z) = χ z) ∧
      (∀ z ∈ normalizedShapeSpace n, z ∉ F.sets q → χ z = 0) ∧
      ∀ᶠ z in 𝓝 y, χ z = 1 := by
  obtain ⟨U, hU, hEq⟩ := F.relativeOpen q
  let K := normalizedShapeSpace n ∩ Uᶜ
  have hK : IsCompact K := (normalizedShape_compact n).inter_right hU.isClosed_compl
  have hDZ {z : Shell n} (hz : z ∈ K) : 0 < gramDistance y z := by
    by_contra! h
    have he := gramDistance_zero (le_antisymm h (gramDistance_nonneg y z))
    obtain ⟨R, hr⟩ := gram_eq_isometry hn (F.subset q hy).2.2 he
    have hR := (F.invariant q R (Equiv.refl _) y).mpr hy
    have hzF : z ∈ F.sets q := by simpa [hr, Function.comp_def] using hR
    exact hz.2 (hEq.subset hzF).2
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K, δ ≤ gramDistance y z := by
    rcases Set.eq_empty_or_nonempty K with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h (gramDistance_smooth y).continuous.continuousOn
      exact ⟨gramDistance y z, hDZ hz, fun w hw => hmin hw⟩
  let χ (z : Shell n) := Real.smoothTransition (2 * (1 - gramDistance y z / δ))
  refine ⟨χ, Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((gramDistance_smooth y).div_const δ))),
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro R z
    simp only [χ, gramDistance, gram_rotation]
  · intro z hz hzF
    apply Real.smoothTransition.zero_of_nonpos
    have hzK : z ∈ K := ⟨hz, fun h => hzF (hEq.symm.subset ⟨hz, h⟩)⟩
    have h : 1 ≤ gramDistance y z / δ := (le_div_iff₀ hδ).mpr (by simpa using hδK z hzK)
    linarith
  · have hy0 : gramDistance y y = 0 := by simp [gramDistance]
    have hnear := (gramDistance_smooth y).continuous.continuousAt.eventually_lt continuousAt_const
      (show gramDistance y y < δ / 2 by rw [hy0]; exact half_pos hδ)
    filter_upwards [hnear] with z hz
    apply Real.smoothTransition.one_of_one_le
    have hh := (div_lt_iff₀ hδ).mpr (show gramDistance y z < (1 / 2 : ℝ) * δ by linarith)
    linarith

/-- A single fixed smooth band cutoff equals one on a neighborhood of the
entire compact packing patch. -/
theorem exists_compact_band_cutoff {n : ℕ} (hn : 4 ≤ n) (F : Bands n) (q : ℕ)
    {K : Set (Shell n)} (hK : IsCompact K) (hKF : K ⊆ F.sets q) :
    ∃ χ : Shell n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (R ∘ z) = χ z) ∧
      (∀ z ∈ normalizedShapeSpace n, z ∉ F.sets q → χ z = 0) ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, χ z = 1 := by
  choose χ hχ hχI hχR hχZ hχNear using
    fun y : K => exists_band_cutoff hn F q (hKF y.property)
  let U (y : K) := interior {z : Shell n | χ y z = 1}
  have hCov : K ⊆ ⋃ y, U y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hχNear ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hCov
  let ψ (z : Shell n) := 1 - ∏ y ∈ s, (1 - χ y z)
  refine ⟨ψ, contDiff_const.sub (contDiff_prod (fun y _ => contDiff_const.sub (hχ y))),
    ?_, ?_, ?_, ?_⟩
  · intro z
    have hFactors (y : K) : 0 ≤ 1 - χ y z ∧ 1 - χ y z ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := hχI y z
      constructor <;> linarith
    have hProd₀ : 0 ≤ ∏ y ∈ s, (1 - χ y z) :=
      Finset.prod_nonneg fun y _ => (hFactors y).1
    have hProd₁ : ∏ y ∈ s, (1 - χ y z) ≤ 1 :=
      Finset.prod_le_one₀ (fun y _ => (hFactors y).1) (fun y _ => (hFactors y).2)
    exact ⟨sub_nonneg.mpr hProd₁, sub_le_self _ hProd₀⟩
  · intro R z
    simp only [ψ, hχR]
  · intro z hz hzF
    simp [ψ, fun y => hχZ y z hz hzF]
  · intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨haS, hay⟩ := mem_iUnion.mp ha
    filter_upwards [isOpen_interior.mem_nhds hay] with z hz
    have hEq : z ∈ {z : Shell n | χ a z = 1} := interior_subset hz
    change 1 - (∏ b ∈ s, (1 - χ b z)) = 1
    rw [Finset.prod_eq_zero haS (sub_eq_zero.mpr (Eq.symm (show χ a z = 1 from hEq))), sub_zero]

end QG.Scalar.Binding.PressureHardShapeCutoff
