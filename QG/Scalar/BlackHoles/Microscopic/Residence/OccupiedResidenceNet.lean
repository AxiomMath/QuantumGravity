import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! A fixed net of the occupied entrance suffices for a uniform
first-zero loss bound on that full entrance. -/

noncomputable section

open Set
open scoped NNReal ENNReal Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

/-- A normalized half-net of a finite-dimensional sphere. The cardinality
bound uses the disjoint ball volume estimate on its doubled sphere. -/
theorem exists_residenceHalfNet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ S : Finset E, S.Nonempty ∧ S.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ u ∈ S, ‖u‖ = 1) ∧
      ∀ v : E, ‖v‖ = 1 → ∃ u ∈ S, ‖v - u‖ ≤ 1 / 2 := by
  let A := Metric.sphere (0 : E) 2
  have hA : IsCompact A := isCompact_sphere _ _
  obtain ⟨B, _, hB, hcover⟩ := Metric.exists_finite_isCover_of_isCompact
    (ε := (1/2 : ℝ≥0)) (by norm_num) hA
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
  have hm (x : E) (hx : x ∈ U) : ‖x‖ = 2 := by
    simpa [A] using hCA (hC.mem_toFinset.mp hx)
  have hcard : U.card ≤ 5 ^ Module.finrank ℝ E := by
    refine Besicovitch.card_le_of_separated U (fun x hx => (hm x hx).le) ?_
    intro x hx y hy hxy
    have h := hsep (hC.mem_toFinset.mp hx) (hC.mem_toFinset.mp hy) hxy
    change (1 : ℝ≥0∞) < edist x y at h
    rw [edist_dist, ← ENNReal.ofReal_one] at h
    simpa only [dist_eq_norm] using ((ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp h).le
  let S := U.image fun x => (1/2 : ℝ) • x
  have happrox (v : E) (hv : ‖v‖ = 1) : ∃ u ∈ S, ‖v - u‖ ≤ 1 / 2 := by
    have hmem : (2 : ℝ) • v ∈ A := by
      simp [A, norm_smul, hv]
    obtain ⟨x, hx, hdist⟩ := by
      simpa only [mem_iUnion, exists_prop, Metric.mem_closedBall, NNReal.coe_one]
        using hc.subset_iUnion_closedBall hmem
    refine ⟨(1/2 : ℝ) • x, Finset.mem_image_of_mem _ (hC.mem_toFinset.mpr hx), ?_⟩
    rw [show v - (1/2 : ℝ) • x = (1/2 : ℝ) • ((2 : ℝ) • v - x) by
      rw [smul_sub, smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul],
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
    linarith
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  obtain ⟨u, hu, _⟩ := happrox v hv
  refine ⟨S, ⟨u, hu⟩, Finset.card_image_le.trans hcard, ?_, happrox⟩
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  rw [norm_smul, hm w hw]
  norm_num

private theorem norm_le_of_residenceHalfNet
    {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (T : V →L[ℂ] Z) {S : Finset V}
    (hnet : ∀ v : V, ‖v‖ = 1 → ∃ u ∈ S, ‖v - u‖ ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) (hcost : ∀ u ∈ S, ‖T u‖ ≤ t) : ‖T‖ ≤ 2 * t := by
  have hb : ‖T‖ ≤ t + ‖T‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    obtain ⟨u, hu, hd⟩ := hnet v hv
    calc
      ‖T v‖ = ‖T u + T (v-u)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖T u‖ + ‖T (v-u)‖ := norm_add_le ..
      _ ≤ t + ‖T‖ / 2 :=
        add_le_add (hcost u hu) ((T.le_opNorm _).trans (by
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  linarith

private theorem matrix_gram_norm_sq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) K z‖ ^ 2 =
      (dotProduct (star (WithLp.ofLp z)) ((Kᴴ * K) *ᵥ WithLp.ofLp z)).re := by
  rw [EuclideanSpace.norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]
  simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := (K *ᵥ WithLp.ofLp z) i
  change ‖a‖ ^ 2 = (star a * a).re
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A positive quadratic loss bounded by `t` on the chosen half-net is
bounded by `4 * t` on the entire coherent entrance. -/
theorem occupiedQuadratic_le_of_halfNet
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}
    (enter : V →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef)
    {S : Finset V} (hnet : ∀ v : V, ‖v‖ = 1 → ∃ u ∈ S, ‖v-u‖ ≤ 1/2)
    {t : ℝ} (ht : 0 ≤ t)
    (hcost : ∀ u ∈ S,
      (dotProduct (star (WithLp.ofLp (enter u))) (M *ᵥ WithLp.ofLp (enter u))).re ≤ t)
    (v : V) :
    (dotProduct (star (WithLp.ofLp (enter v))) (M *ᵥ WithLp.ofLp (enter v))).re ≤
      4 * t * ‖v‖ ^ 2 := by
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  change M = Kᴴ * K at hK
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) K).comp enter.toContinuousLinearMap
  have hnorm (u : V) : ‖T u‖ ^ 2 =
      (dotProduct (star (WithLp.ofLp (enter u))) (M *ᵥ WithLp.ofLp (enter u))).re := by
    rw [hK]
    exact matrix_gram_norm_sq K (enter u)
  have htrace := norm_le_of_residenceHalfNet T hnet (Real.sqrt_nonneg t) (fun u hu => by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg t)).mp
    rw [Real.sq_sqrt ht, hnorm]
    exact hcost u hu)
  have h := (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right htrace (norm_nonneg v))
  rw [← hnorm]
  calc
    _ ≤ (2 * Real.sqrt t * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt ht]; ring

end QG.Scalar.Microscopic
