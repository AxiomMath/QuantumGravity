import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts

/-! Order-six Lebesgue product bounds for the first-order terms of the
differentiated radial ADM equations. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

private theorem radial_memLp_mul_of_sup {f g : Function3} {B G : ℝ}
    (hf : Continuous f) (hg : MemLp g 2 volume) (hB : 0 ≤ B)
    (hSup : ∀ x, ‖f x‖ ≤ B) (hNorm : lpNorm g 2 volume ≤ G) :
    MemLp (fun x => f x * g x) 2 volume ∧
      lpNorm (fun x => f x * g x) 2 volume ≤ B * G := by
  have hdom : ∀ x, ‖f x * g x‖ ≤ B * ‖g x‖ := fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hSup x) (norm_nonneg _)
  refine ⟨(hg.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall hdom), ?_⟩
  refine (lpNorm_mono_real (hg.norm.const_mul B) hdom).trans ?_
  change lpNorm (B • (fun x => ‖g x‖)) 2 volume ≤ B * G
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hB, lpNorm_norm hg.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hNorm hB

private theorem radial_productLists_length (l : List Axis) : (productLists l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [productLists, List.length_cons, List.length_append, List.length_map, ih,
      pow_succ, mul_two]

private theorem radial_ordered_product_of_splits {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {D : ℝ} (hD : 0 ≤ D) (l : List Axis) (hl : l.length ≤ 6)
    (h : ∀ p ∈ productLists l,
      let u := fun x => spatialDerivative f p.1 x * spatialDerivative g p.2 x
      MemLp u 2 volume ∧ lpNorm u 2 volume ≤ D) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ 64 * D := by
  let P := productLists l
  let U (i : Fin P.length) := fun x => spatialDerivative f P[i].1 x * spatialDerivative g P[i].2 x
  have hu (i : Fin P.length) := h P[i] (List.getElem_mem (l := P) i.isLt)
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  change MemLp (fun x => ∑ i, U i x) 2 volume ∧ lpNorm (fun x => ∑ i, U i x) 2 volume ≤ _
  have he : (fun x => ∑ i, U i x) = ∑ i, U i :=
    funext fun x => (Finset.sum_apply x _ _).symm
  have hU : MemLp (∑ i, U i) 2 volume := by
    rw [← he]
    exact memLp_finsetSum Finset.univ fun i _ => (hu i).1
  rw [he]
  refine ⟨hU, (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hu i).1) (by norm_num)).trans ?_⟩
  calc
    (∑ i, lpNorm (U i) 2 volume) ≤ ∑ _ : Fin P.length, D := Finset.sum_le_sum fun i _ => (hu i).2
    _ = (P.length : ℝ) * D := by simp
    _ ≤ 64 * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      change ((productLists l).length : ℝ) ≤ 64
      rw [radial_productLists_length]
      exact_mod_cast (show 2 ^ l.length ≤ 64 from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

/-- Multiplication by a coefficient with bounded ordered jets costs at
most (64) times the common coefficient bound on each L² word through six. -/
theorem radial_ordered_rate_product_price {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hSup : ∀ a : List Axis, a.length ≤ 6 → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hNorm : ∀ a : List Axis, a.length ≤ 6 →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ G)
    (l : List Axis) (hl : l.length ≤ 6) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ 64 * (B * G) := by
  apply radial_ordered_product_of_splits hf hg (mul_nonneg hB hG) l hl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := productLists_spec hp
  obtain ⟨hm,hp⟩ := hNorm p.2 (h₂.length_le.trans hl)
  exact radial_memLp_mul_of_sup (spatial_smooth hf p.1 0).continuous hm hB
    (hSup p.1 (h₁.length_le.trans hl)) hp

/-- A value variation may be homogeneous at order zero. Its positive
ordered jets are in L², and its value is bounded. The coefficient's L²
jets cover the Leibniz term with no derivatives on the variation. -/
theorem radial_ordered_value_product_price {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hSup : ∀ a : List Axis, a.length ≤ 6 → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hCoeff : ∀ a : List Axis, a.length ≤ 6 →
      MemLp (spatialDerivative f a) 2 volume ∧ lpNorm (spatialDerivative f a) 2 volume ≤ B)
    (hValue : ∀ x, ‖g x‖ ≤ G)
    (hNorm : ∀ a : List Axis, 0 < a.length → a.length ≤ 6 →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ G)
    (l : List Axis) (hl : l.length ≤ 6) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ 64 * (B * G) := by
  apply radial_ordered_product_of_splits hf hg (mul_nonneg hB hG) l hl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := productLists_spec hp
  cases h : p.2 with
  | nil =>
    obtain ⟨hm,hp⟩ := hCoeff p.1 (h₁.length_le.trans hl)
    simpa only [mul_comm, h, spatialDerivative, List.foldr_nil] using
      radial_memLp_mul_of_sup (hg 0).continuous hm hG hValue hp
  | cons i a =>
    obtain ⟨hm,hp⟩ := hNorm p.2 (by simp [h]) (h₂.length_le.trans hl)
    simpa only [h] using radial_memLp_mul_of_sup (spatial_smooth hf p.1 0).continuous hm hB
      (hSup p.1 (h₁.length_le.trans hl)) hp

end QG.Scalar.Geometry.Dirichlet
