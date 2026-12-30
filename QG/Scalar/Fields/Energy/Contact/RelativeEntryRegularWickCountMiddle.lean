import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountOccupation

/-! The bounded middle ladder with the smooth count insertion. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Oscillator

variable {H : Hilbert} {n : ℕ}

private def countMiddleOccupations (cap : ℕ) : Finset (Occupation n) :=
  (Finset.univ.image (fun a : Fin n → Fin (cap+1) => fun j => (a j).val)).filter
    (fun a => level a ≤ cap)

private theorem mem_countMiddleOccupations (cap : ℕ) (a : Occupation n) :
    a ∈ countMiddleOccupations cap ↔ level a ≤ cap := by
  rw [countMiddleOccupations, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact Finset.mem_image.mpr
    ⟨fun j => ⟨a j, Nat.lt_succ_of_le ((occupation_le_level a j).trans h)⟩, Finset.mem_univ _, rfl⟩

private def countMiddleEmbedding (T : Columns H (Occupation n)) (a : Occupation n) :
    Between T.rem H := (T.V a).toContinuousLinearMap

private theorem countMiddleEmbedding_adjoint (T : Columns H (Occupation n))
    (a b : Occupation n) (w : T.rem.E) :
    (countMiddleEmbedding T a).adjoint (T.V b w) = if a = b then w else 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact (T.V a).inner_map_map u w
  · rw [ite_eq_right h, inner_zero_right]
    exact T.orthogonal a b h u w

private theorem countMiddle_bessel (T : Columns H (Occupation n))
    (R : Finset (Occupation n)) (v : H.E) :
    (∑ a ∈ R, ‖(countMiddleEmbedding T a).adjoint v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let b (a : Occupation n) := (countMiddleEmbedding T a).adjoint v
  let z := ∑ a ∈ R, T.V a (b a)
  have hO : OrthogonalFamily ℂ (fun _ : Occupation n => T.rem.E) T.V :=
    fun _ _ hab u w => T.orthogonal _ _ hab u w
  have hnorm : ‖z‖ ^ 2 = ∑ a ∈ R, ‖b a‖ ^ 2 := hO.norm_sum b R
  have hpair : ⟪z, v⟫_ℂ = ((∑ a ∈ R, ‖b a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show z = ∑ a ∈ R, T.V a (b a) from rfl, sum_inner, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => by
      change ⟪countMiddleEmbedding T a (b a), v⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← show b a = _ from rfl,
        inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
  have hle : ‖z‖ ^ 2 ≤ ‖z‖ * ‖v‖ := by
    simpa only [hpair, ← hnorm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      using norm_inner_le_norm (𝕜 := ℂ) z v
  have hnv : ‖z‖ ≤ ‖v‖ := by
    by_cases h : ‖z‖ = 0
    · rw [h]; positivity
    · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hle)
        ((norm_nonneg z).lt_of_ne' h)
  rw [← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) hnv 2

/-- The mode-`j` creator after applying the occupation multiplier. The cap
truncates only this finite-mode count and the complementary carrier is
passed through by the two column embeddings. -/
def relativeEntry_countMiddle (T : Columns H (Occupation n))
    (cap : ℕ) (j : Fin n) (F : ℕ → ℝ) : Op H :=
  ∑ a ∈ countMiddleOccupations cap,
    ((F (level a) * Real.sqrt ((a j : ℝ) + 1) : ℝ) : ℂ) •
      (countMiddleEmbedding T (a + step j)).comp (countMiddleEmbedding T a).adjoint

theorem relativeEntry_countMiddle_apply (T : Columns H (Occupation n))
    (cap : ℕ) (j : Fin n) (F : ℕ → ℝ) (a : Occupation n) (w : T.rem.E) :
    relativeEntry_countMiddle T cap j F (T.V a w) =
      if level a ≤ cap then
        ((F (level a) * Real.sqrt ((a j : ℝ) + 1) : ℝ) : ℂ) • T.V (a + step j) w
      else 0 := by
  simp only [relativeEntry_countMiddle, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding_adjoint, apply_ite (countMiddleEmbedding T _), map_zero, smul_ite,
    smul_zero, Finset.sum_ite_eq', mem_countMiddleOccupations]
  rfl

/-- The cap proof uses only the profile estimate and works uniformly in all
spectators. Choosing the cap to be the pre-creation sector bound gives the
uncut ladder's square-root growth at every occupation. -/
theorem relativeEntry_countMiddle_norm (T : Columns H (Occupation n))
    (cap : ℕ) (j : Fin n) (F : ℕ → ℝ) (hF : ∀ k, |F k| ≤ 1) :
    ‖relativeEntry_countMiddle T cap j F‖ ≤ Real.sqrt ((cap : ℝ) + 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  let R := countMiddleOccupations (n := n) cap
  let b (a : Occupation n) := (countMiddleEmbedding T a).adjoint v
  let scalar (a : Occupation n) : ℂ := (F (level a) * Real.sqrt ((a j : ℝ) + 1) : ℝ)
  have hO : OrthogonalFamily ℂ (fun _ : Occupation n => T.rem.E)
      (fun a => T.V (a + step j)) :=
    fun a l h u w => T.orthogonal _ _ (fun e => h (add_right_cancel e)) u w
  have hnorm : ‖relativeEntry_countMiddle T cap j F v‖ ^ 2 =
      ∑ a ∈ R, ‖scalar a • b a‖ ^ 2 := by
    convert hO.norm_sum (fun a => scalar a • b a) R using 2
    simp only [relativeEntry_countMiddle, R, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      countMiddleEmbedding, LinearIsometry.coe_toContinuousLinearMap, map_smul, scalar, b]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm, mul_pow]
  have hsum : (∑ a ∈ R, ‖b a‖ ^ 2) ≤ ‖v‖ ^ 2 := countMiddle_bessel T R v
  calc
    _ ≤ ∑ a ∈ R, (Real.sqrt ((cap : ℝ)+1)) ^ 2 * ‖b a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hcoord : (a j : ℝ) + 1 ≤ (cap : ℝ)+1 := by
        exact_mod_cast Nat.succ_le_succ ((occupation_le_level a j).trans
          ((mem_countMiddleOccupations cap a).mp ha))
      have hscalar : ‖scalar a‖ ≤ Real.sqrt ((cap : ℝ)+1) := by
        rw [show scalar a = (F (level a) : ℂ) * (Real.sqrt ((a j : ℝ) + 1) : ℂ)
          from Complex.ofReal_mul _ _, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hF _)).trans (Real.sqrt_le_sqrt hcoord)
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hscalar 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

end QG.Scalar.Fields
