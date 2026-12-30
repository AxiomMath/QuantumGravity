import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

/-! Uniform reciprocal jets of the radial conformal metric. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

open private radial_ordered_product_of_splits radial_memLp_mul_of_sup radial_productLists_length
  from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option backward.isDefEq.respectTransparency false

private theorem radial_cropped_prod_sup {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (l : List Axis) (hl : l.length ≤ 6)
    (hF : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hG : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative g a x‖ ≤ C)
    (x : Space3) : ‖spatialDerivative (fun x => f x * g x) l x‖ ≤ 64 * (B * C) := by
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (productLists l).length, B * C := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁,h₂,_⟩ := productLists_spec (List.getElem_mem i.isLt)
      rw [norm_mul]
      exact mul_le_mul (hF _ h₁.length_le x) (hG _ h₂.length_le x) (norm_nonneg _) hB
    _ = ((productLists l).length : ℝ) * (B * C) := by simp
    _ ≤ 64 * (B * C) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hC)
      rw [radial_productLists_length]
      exact_mod_cast (show 2 ^ l.length ≤ 64 from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

private theorem radial_cropped_prod_l2 {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (l : List Axis) (hl : l.length ≤ 6)
    (hF : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hG : ∀ a : List Axis, a.length ≤ l.length →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ C) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ 64 * (B * C) := by
  apply radial_ordered_product_of_splits hf hg (mul_nonneg hB hC) l hl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := productLists_spec hp
  obtain ⟨hm, hb⟩ := hG p.2 h₂.length_le
  exact radial_memLp_mul_of_sup (spatial_smooth hf p.1 0).continuous hm hB
    (hF p.1 h₁.length_le) hb

private theorem radial_diff_word_concat (f : Function3) (l : List Axis) (i : Axis) :
    spatialDerivative (partialD f i) l = spatialDerivative f (l ++ [i]) := by
  simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

/-- One bound for the inverse conformal coefficients on any family with
a common positive lower bound and common controlled gradient jets. -/
theorem radial_reciprocal_jet_price {ι : Type*} {f : ι → Function3}
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t (n : ℕ), ContDiff ℝ n (f t)) (hlo : ∀ t x, ε ≤ f t x)
    (hF : ∀ t i, RadialCoefficientJets C (partialD (f t) i))
    (hR : ∀ t i, RadialRateJets C (partialD (f t) i)) :
    ∃ B ≥ (0 : ℝ), ∀ t,
      RadialCoefficientJets B (fun x => (f t x)⁻¹) ∧ RadialValueJets B (fun x => (f t x)⁻¹) := by
  let b (t : ι) (x : Space3) := (f t x)⁻¹
  have hpos (t : ι) (x : Space3) : 0 < f t x := hε.trans_le (hlo t x)
  have hb (t : ι) (n : ℕ) : ContDiff ℝ n (b t) :=
    (hf t n).inv fun x => (hpos t x).ne'
  have hb₀ (t : ι) (x : Space3) : ‖b t x‖ ≤ ε⁻¹ := by
    change ‖(f t x)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos t x).le)]
    exact (inv_le_inv₀ (hpos t x) hε).mpr (hlo t x)
  have hdiff (t : ι) (i : Axis) : partialD (b t) i =
      (-1 : ℝ) • (fun x => b t x * (b t x * partialD (f t) i x)) := by
    funext x
    have hd := (hasDerivAt_inv (hpos t x).ne').comp_hasFDerivAt x
      ((hf t 1).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ f t) x (axis i) = _
    rw [hd.fderiv]
    simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, partialD, b, pow_two]
    ring
  have h (n : ℕ) (hn : n ≤ 6) : ∃ B ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n →
      (∀ x, ‖spatialDerivative (b t) l x‖ ≤ B) ∧
      (0 < l.length → MemLp (spatialDerivative (b t) l) 2 volume ∧
        lpNorm (spatialDerivative (b t) l) 2 volume ≤ B) := by
    induction n with
    | zero =>
      refine ⟨ε⁻¹, inv_nonneg.mpr hε.le, fun t l hl => ?_⟩
      have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      subst l
      exact ⟨hb₀ t, fun h => by simp at h⟩
    | succ n ih =>
      obtain ⟨B, hB, hJets⟩ := ih (n.le_succ.trans hn)
      let D := 64 * (B * (64 * (B * C)))
      refine ⟨max B D, hB.trans (le_max_left _ _), fun t l hl => ?_⟩
      rcases l.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
      · exact ⟨fun x => ((hJets t [] (by simp)).1 x).trans (le_max_left _ _), fun h => by simp at h⟩
      have ha : a.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have ha₆ : a.length ≤ 6 := by omega
      let v := partialD (f t) i
      let w := fun x => b t x * v x
      have hw (k : ℕ) : ContDiff ℝ k w := (hb t k).mul ((hF t i).smooth k)
      have hSup (k : List Axis) (hk : k.length ≤ a.length) (x : Space3) :
          ‖spatialDerivative w k x‖ ≤ 64 * (B * C) :=
        radial_cropped_prod_sup (hb t) (hF t i).smooth hB hC k (hk.trans ha₆)
          (fun r hr => (hJets t r (hr.trans (hk.trans ha))).1)
          (fun r hr => (hF t i).bound r (hr.trans (hk.trans ha₆))) x
      have hL2 (k : List Axis) (hk : k.length ≤ a.length) :
          MemLp (spatialDerivative w k) 2 volume ∧ lpNorm (spatialDerivative w k) 2 volume ≤ 64 * (B * C) :=
        radial_cropped_prod_l2 (hb t) (hR t i).smooth hB hC k (hk.trans ha₆)
          (fun r hr => (hJets t r (hr.trans (hk.trans ha))).1)
          (fun r hr => (hR t i).bound r (hr.trans (hk.trans ha₆)))
      have hSup' := radial_cropped_prod_sup (hb t) hw hB (by positivity) a ha₆
        (fun r hr => (hJets t r (hr.trans ha)).1) hSup
      have hL2' := radial_cropped_prod_l2 (hb t) hw hB (by positivity) a ha₆
        (fun r hr => (hJets t r (hr.trans ha)).1) hL2
      rw [← radial_diff_word_concat, hdiff, radial_word_scale]
      simp only [neg_one_smul, Pi.neg_apply, norm_neg, lpNorm_neg]
      exact ⟨fun x => (hSup' x).trans (le_max_right _ _),
        fun _ => ⟨hL2'.1.neg, hL2'.2.trans (le_max_right _ _)⟩⟩
  obtain ⟨B,hB,hJets⟩ := h 6 le_rfl
  exact ⟨B,hB,fun t => ⟨⟨hb t,fun l hl => (hJets t l hl).1⟩,
    ⟨hb t,(hJets t [] (by simp)).1,fun l hp hl => (hJets t l hl).2 hp⟩⟩⟩

/-- A bounded coefficient whose positive jets are in L² preserves
homogeneous value estimates. -/
theorem radial_coefficient_mul_homogeneous {f g : Function3} {B G : ℝ}
    (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hf : RadialCoefficientJets B f) (hfV : RadialValueJets B f) (hg : RadialValueJets G g) :
    RadialValueJets (64 * (B * G)) (fun x => f x * g x) := by
  refine ⟨fun n => (hf.smooth n).mul (hg.smooth n), fun x => ?_, fun l h₀ hl => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hfV.value x) (hg.value x) (norm_nonneg _) hB).trans
      (le_mul_of_one_le_left (mul_nonneg hB hG) (by norm_num))
  · apply radial_ordered_product_of_splits hf.smooth hg.smooth (mul_nonneg hB hG) l hl
    intro p hp
    obtain ⟨h₁,h₂,hlen⟩ := productLists_spec hp
    by_cases h : p.2 = []
    · have hpos : 0 < p.1.length := by simp only [h, List.length_nil, add_zero] at hlen; omega
      obtain ⟨hm,hb⟩ := hfV.bound p.1 hpos (h₁.length_le.trans hl)
      simpa only [h, spatialDerivative, List.foldr_nil, mul_comm] using
        radial_memLp_mul_of_sup (hg.smooth 0).continuous hm hG hg.value hb
    · have hpos : 0 < p.2.length :=
        Nat.pos_of_ne_zero (fun hlen => h (List.length_eq_zero_iff.mp hlen))
      obtain ⟨hm,hb⟩ := hg.bound p.2 hpos (h₂.length_le.trans hl)
      exact radial_memLp_mul_of_sup (spatial_smooth hf.smooth p.1 0).continuous hm hB
        (hf.bound p.1 (h₁.length_le.trans hl)) hb

end QG.Scalar.Geometry.Dirichlet
