import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Finite sphere nets and the operator norm of a self-adjoint quadratic test. -/

noncomputable section

open MeasureTheory Metric Set
open scoped Classical ENNReal NNReal InnerProductSpace

namespace QG.Scalar.Binding.PrivateModeNet

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem card_le_of_separated (N : ℕ) (U : Finset E)
    (hU : ∀ u ∈ U, ‖u‖ ≤ (N : ℝ))
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 1 ≤ ‖u - v‖) :
    U.card ≤ (2 * N + 1) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 2
  let ρ : ℝ := (N : ℝ) + δ
  have hδ : 0 < δ := by norm_num [δ]
  have hρ : 0 < ρ := by positivity
  let A := ⋃ u ∈ U, ball (u : E) δ
  have hdis : (U : Set E).Pairwise (fun u v => Disjoint (ball u δ) (ball v δ)) := by
    intro u hu v hv huv
    apply ball_disjoint_ball
    rw [dist_eq_norm, show δ + δ = 1 by norm_num [δ]]
    exact hsep u hu v hv huv
  have hAB : A ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun u hu => ball_subset_ball' ?_
    rw [dist_zero_right]
    simpa only [ρ, add_comm] using add_le_add_left (hU u hu) δ
  have hvol :
      (U.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ Module.finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ A := by
        rw [measure_biUnion_finset hdis (fun u _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball 0 ρ) := measure_mono hAB
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hvol' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp hvol
  have hreal : (U.card : ℝ) * (δ ^ Module.finrank ℝ E) ≤ ρ ^ Module.finrank ℝ E := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hvol'
  have hcard : (U.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ Module.finrank ℝ E := by
    calc
      _ ≤ ρ ^ Module.finrank ℝ E / δ ^ Module.finrank ℝ E :=
        (le_div_iff₀ (pow_pos hδ _)).mpr hreal
      _ = _ := by
        rw [← div_pow, show ρ / δ = 2 * (N : ℝ) + 1 by dsimp [ρ, δ]; ring]
  exact_mod_cast hcard

/-- The unit sphere has a normalized net of mesh (1/N), with at most
((2N+1)^{dim_{mathbb R} E}) points. -/
theorem exists_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ) (hN : 1 ≤ N) :
    ∃ S : Finset E, S.card ≤ (2 * N + 1) ^ Module.finrank ℝ E ∧
      (∀ u ∈ S, ‖u‖ = 1) ∧
      ∀ v : E, ‖v‖ = 1 → ∃ u ∈ S, ‖v - u‖ ≤ 1 / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hinv : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp
  let A := sphere (0 : E) (N : ℝ)
  obtain ⟨B, _, hB, hcover⟩ := Metric.exists_finite_isCover_of_isCompact
    (ε := (1/2 : ℝ≥0)) (by norm_num) (isCompact_sphere (0 : E) (N : ℝ))
  have hp : Metric.packingNumber 1 A ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ Metric.externalCoveringNumber (1/2 : ℝ≥0) A := by
        simpa using Metric.packingNumber_two_mul_le_externalCoveringNumber (1/2 : ℝ≥0) A
      _ ≤ B.encard := hcover.externalCoveringNumber_le_encard
      _ < ⊤ := hB.encard_lt_top
  let C := Metric.maximalSeparatedSet 1 A
  have hCA : C ⊆ A := Metric.maximalSeparatedSet_subset
  have hC : C.Finite := Set.encard_ne_top_iff.mp
    (fun h => hp ((Metric.encard_maximalSeparatedSet hp).symm.trans h))
  have hsep : Metric.IsSeparated 1 C := Metric.isSeparated_maximalSeparatedSet
  have hc : Metric.IsCover 1 A C := Metric.isCover_maximalSeparatedSet hp
  let U : Finset E := hC.toFinset
  have hm (u : E) (hu : u ∈ U) : ‖u‖ = (N : ℝ) := by
    simpa [A] using hCA (hC.mem_toFinset.mp hu)
  have hcard : U.card ≤ (2 * N + 1) ^ Module.finrank ℝ E := by
    refine card_le_of_separated N U (fun u hu => (hm u hu).le) ?_
    intro u hu v hv huv
    have hd := hsep (hC.mem_toFinset.mp hu) (hC.mem_toFinset.mp hv) huv
    change (1 : ℝ≥0∞) < edist u v at hd
    rw [edist_dist, ← ENNReal.ofReal_one] at hd
    simpa only [dist_eq_norm] using ((ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr huv)).mp hd).le
  let S := U.image fun u => (1 / (N : ℝ)) • u
  refine ⟨S, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hm w hw, hinv]
  · intro v hv
    have hmem : (N : ℝ) • v ∈ A := by simp [A, norm_smul, hv]
    obtain ⟨u, hu, hdist⟩ := by
      simpa only [mem_iUnion, exists_prop, Metric.mem_closedBall, NNReal.coe_one]
        using hc.subset_iUnion_closedBall hmem
    refine ⟨(1 / (N : ℝ)) • u, Finset.mem_image_of_mem _ (hC.mem_toFinset.mpr hu), ?_⟩
    rw [show v - (1 / (N : ℝ)) • u = (1 / (N : ℝ)) • ((N : ℝ) • v - u) by
      rw [smul_sub, smul_smul, hinv, one_smul], norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    exact mul_le_of_le_one_right (by positivity) hdist

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

/-- A bound on the quadratic form at a normalized quarter-net bounds
the operator norm by twice that bound. -/
theorem bound [Nontrivial E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    {S : Finset E} (hnorm : ∀ u ∈ S, ‖u‖ = 1)
    (hnet : ∀ v : E, ‖v‖ = 1 → ∃ u ∈ S, ‖v - u‖ ≤ 1 / 4)
    {ε : ℝ} (hcost : ∀ u ∈ S, |(⟪u, T u⟫_ℂ).re| ≤ ε) :
    ‖T‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    obtain ⟨u, hu, _⟩ := hnet v hv
    exact (abs_nonneg _).trans (hcost u hu)
  have hunit (v : E) (hv : ‖v‖ = 1) :
      |(⟪v, T v⟫_ℂ).re| ≤ ε + ‖T‖ / 2 := by
    obtain ⟨u, hu, hdist⟩ := hnet v hv
    have h₁ : |(⟪v - u, T v⟫_ℂ).re| ≤ ‖T‖ / 4 := by
      calc
        _ ≤ ‖v - u‖ * ‖T v‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (1/4 : ℝ) * ‖T‖ := mul_le_mul hdist
          (by simpa only [hv, mul_one] using T.le_opNorm v) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₂ : |(⟪u, T (v - u)⟫_ℂ).re| ≤ ‖T‖ / 4 := by
      calc
        _ ≤ ‖u‖ * ‖T (v - u)‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖T‖ * ‖v - u‖ := by rw [hnorm u hu, one_mul]; exact T.le_opNorm _
        _ ≤ ‖T‖ * (1/4) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
        _ = _ := by ring
    have he : (⟪v, T v⟫_ℂ).re =
        (⟪u, T u⟫_ℂ).re + (⟪v - u, T v⟫_ℂ).re + (⟪u, T (v - u)⟫_ℂ).re := by
      rw [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, Complex.sub_re]
      ring
    rw [he]
    calc
      _ ≤ |(⟪u, T u⟫_ℂ).re| + |(⟪v - u, T v⟫_ℂ).re| + |(⟪u, T (v - u)⟫_ℂ).re| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ε + ‖T‖ / 4 + ‖T‖ / 4 := add_le_add (add_le_add (hcost u hu) h₁) h₂
      _ = _ := by ring
  have hRayleigh (v : E) : |T.rayleighQuotient v| ≤ ε + ‖T‖ / 2 := by
    by_cases hv : v = 0
    · rw [hv, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      positivity
    let a : ℂ := (‖v‖ : ℂ)⁻¹
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne')
    have hw : ‖a • v‖ = 1 := by
      rw [norm_smul, show ‖a‖ = ‖v‖⁻¹ by simp [a], inv_mul_cancel₀ hn.ne']
    rw [← T.rayleigh_smul v ha]
    have he : T.rayleighQuotient (a • v) = (⟪a • v, T (a • v)⟫_ℂ).re := by
      change (⟪T (a • v), a • v⟫_ℂ).re / ‖a • v‖ ^ 2 = _
      rw [hw, one_pow, div_one]
      exact inner_re_symm (𝕜 := ℂ) (T (a • v)) (a • v)
    rw [he]
    exact hunit (a • v) hw
  have hb : ‖T‖ ≤ ε + ‖T‖ / 2 :=
    (T.norm_eq_iSup_rayleighQuotient hT.isSymmetric).le.trans (ciSup_le hRayleigh)
  linarith

end Complex

end QG.Scalar.Binding.PrivateModeNet
