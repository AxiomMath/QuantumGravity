import QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
import QG.Scalar.Geometry.Dirichlet.SpatialLpJets

/-! Uniform order-ten gradient jets of a logarithmic frame factor. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry
open private radial_productLists_length radial_memLp_mul_of_sup
  from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem frame_log_product_count (l : List Axis) (hl : l.length ≤ 10) :
    ((productLists l).length : ℝ) ≤ 1024 := by
  rw [radial_productLists_length]
  exact_mod_cast (show 2 ^ l.length ≤ 1024 from
    pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

private theorem frame_log_product_sup {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (l : List Axis) (hl : l.length ≤ 10)
    (hF : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative f a x‖ ≤ A)
    (hG : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative g a x‖ ≤ B)
    (x : Space3) : ‖spatialDerivative (fun x => f x * g x) l x‖ ≤ 1024 * (A * B) := by
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (productLists l).length, A * B := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁, h₂, _⟩ := productLists_spec (List.getElem_mem i.isLt)
      rw [norm_mul]
      exact mul_le_mul (hF _ h₁.length_le x) (hG _ h₂.length_le x) (norm_nonneg _) hA
    _ = ((productLists l).length : ℝ) * (A * B) := by simp
    _ ≤ 1024 * (A * B) :=
      mul_le_mul_of_nonneg_right (frame_log_product_count l hl) (mul_nonneg hA hB)

private theorem frame_log_product_l2 {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (l : List Axis) (hl : l.length ≤ 10)
    (hF : ∀ a : List Axis, a.length ≤ 10 → ∀ x, ‖spatialDerivative f a x‖ ≤ A)
    (hG : ∀ a : List Axis, a.length ≤ 10 →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ B) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ 1024 * (A * B) := by
  let P := productLists l
  let U (i : Fin P.length) := fun x => spatialDerivative f P[i].1 x * spatialDerivative g P[i].2 x
  have hU (i : Fin P.length) : MemLp (U i) 2 volume ∧ lpNorm (U i) 2 volume ≤ A * B := by
    obtain ⟨h₁, h₂, _⟩ := productLists_spec (List.getElem_mem (l := P) i.isLt)
    obtain ⟨hm, hb⟩ := hG P[i].2 (h₂.length_le.trans hl)
    exact radial_memLp_mul_of_sup (spatial_smooth hf P[i].1 0).continuous hm hA
      (hF P[i].1 (h₁.length_le.trans hl)) hb
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  change MemLp (fun x => ∑ i, U i x) 2 volume ∧ lpNorm (fun x => ∑ i, U i x) 2 volume ≤ _
  have hsum : (fun x => ∑ i, U i x) = ∑ i, U i :=
    funext fun x => (Finset.sum_apply x _ _).symm
  have hmem : MemLp (∑ i, U i) 2 volume := by
    rw [← hsum]
    exact memLp_finsetSum Finset.univ fun i _ => (hU i).1
  rw [hsum]
  refine ⟨hmem,
    (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hU i).1) (by norm_num)).trans ?_⟩
  calc
    (∑ i, lpNorm (U i) 2 volume) ≤ ∑ _ : Fin P.length, A * B :=
      Finset.sum_le_sum fun i _ => (hU i).2
    _ = (P.length : ℝ) * (A * B) := by simp
    _ ≤ 1024 * (A * B) :=
      mul_le_mul_of_nonneg_right (frame_log_product_count l hl) (mul_nonneg hA hB)

private theorem frame_log_reciprocal_sup {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (n : ℕ) (hn : n ≤ 10) :
    ∃ A ≥ (0 : ℝ), ∀ {u : Function3}, (∀ k : ℕ, ContDiff ℝ k u) →
      (∀ x, δ ≤ u x) →
      (∀ (i : Axis) (a : List Axis), a.length ≤ 10 → ∀ x,
        ‖spatialDerivative (partialD u i) a x‖ ≤ B) →
      ∀ (l : List Axis), l.length ≤ n → ∀ x,
        ‖spatialDerivative (fun x => (u x)⁻¹) l x‖ ≤ A := by
  induction n with
  | zero =>
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, ?_⟩
    intro u _ hlo _ l hl x
    have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst l
    change ‖(u x)⁻¹‖ ≤ δ⁻¹
    have hpos := hδ.trans_le (hlo x)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_le_inv₀ hpos hδ).mpr (hlo x)
  | succ n ih =>
    obtain ⟨A, hA, hJets⟩ := ih (n.le_succ.trans hn)
    let D := 1024 * (A * (1024 * (A * B)))
    refine ⟨max A D, hA.trans (le_max_left _ _), ?_⟩
    intro u hu hlo hgrad l hl
    rcases l.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
    · exact fun x => (hJets hu hlo hgrad [] (by simp) x).trans (le_max_left _ _)
    have ha : a.length ≤ n := by
      simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hl
    have ha₁₀ := ha.trans (n.le_succ.trans hn)
    let r : Function3 := fun x => (u x)⁻¹
    have hr (k : ℕ) : ContDiff ℝ k r := (hu k).inv fun x => (hδ.trans_le (hlo x)).ne'
    have hdiff : partialD r i =
        (-1 : ℝ) • (fun x => r x * (r x * partialD u i x)) := by
      funext x
      have hd := (hasDerivAt_inv (hδ.trans_le (hlo x)).ne').comp_hasFDerivAt x
        ((hu 1).differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ u) x (axis i) = _
      rw [hd.fderiv]
      simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, partialD, r, pow_two]
      ring
    let w : Function3 := fun x => r x * partialD u i x
    have hdu (k : ℕ) : ContDiff ℝ k (partialD u i) := partialD_smooth (hu (k + 1)) i
    have hw (k : ℕ) : ContDiff ℝ k w := (hr k).mul (hdu k)
    have hw_bound (k : List Axis) (hk : k.length ≤ a.length) (x : Space3) :
        ‖spatialDerivative w k x‖ ≤ 1024 * (A * B) :=
      frame_log_product_sup hr hdu hA hB k (hk.trans ha₁₀)
        (fun b hb => hJets hu hlo hgrad b (hb.trans (hk.trans ha)))
        (fun b hb => hgrad i b (hb.trans (hk.trans ha₁₀))) x
    change ∀ x, ‖spatialDerivative r (a ++ [i]) x‖ ≤ max A D
    rw [← radial_diff_word_concat, hdiff, radial_word_scale]
    simp only [neg_one_smul, Pi.neg_apply, norm_neg]
    exact fun x => (frame_log_product_sup hr hw hA (by positivity) a ha₁₀
      (fun b hb => hJets hu hlo hgrad b (hb.trans ha)) hw_bound x).trans (le_max_right _ _)

theorem flight_frame_log {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C ≥ (0:ℝ), ∀ {f : Function3}, (∀ n : ℕ, ContDiff ℝ n f) →
      (∀ x, δ ≤ 1 + f x) →
      (∀ (i : Axis) (l : List Axis), l.length ≤ 10 →
        let g := spatialDerivative (partialD f i) l
        (∀ x, ‖g x‖ ≤ B) ∧ MemLp g 2 volume ∧ lpNorm g 2 volume ≤ B) →
      ∀ σ : ℝ, |σ| ≤ 1 →
        let g := fun x => σ * Real.log (1 + f x)
        (∀ i : Axis, SpatialLpJets 2 10 (partialD g i)) ∧
        ∀ (i : Axis) (l : List Axis), l.length ≤ 10 →
          lpNorm (spatialDerivative (partialD g i) l) 2 volume ≤ C := by

  obtain ⟨A, hA, hrecip⟩ := frame_log_reciprocal_sup hB hδ 10 le_rfl
  refine ⟨1024 * (A * B), by positivity, ?_⟩
  intro f hf hlo hgrad σ hσ
  let u : Function3 := fun x => 1 + f x
  let r : Function3 := fun x => (u x)⁻¹
  let g : Function3 := fun x => σ * Real.log (u x)
  change (∀ i : Axis, SpatialLpJets 2 10 (partialD g i)) ∧
    ∀ (i : Axis) (l : List Axis), l.length ≤ 10 →
      lpNorm (spatialDerivative (partialD g i) l) 2 volume ≤ 1024 * (A * B)
  have hu (n : ℕ) : ContDiff ℝ n u := contDiff_const.add (hf n)
  have hu_pos (x : Space3) : 0 < u x := hδ.trans_le (hlo x)
  have hr (n : ℕ) : ContDiff ℝ n r := (hu n).inv fun x => (hu_pos x).ne'
  have hg (n : ℕ) : ContDiff ℝ n g :=
    contDiff_const.mul ((hu n).log fun x => (hu_pos x).ne')
  have hdu (i : Axis) : partialD u i = partialD f i := by
    funext x
    simp only [u, partialD, fderiv_const_add]
  have hr_bound (l : List Axis) (hl : l.length ≤ 10) (x : Space3) :
      ‖spatialDerivative r l x‖ ≤ A :=
    hrecip hu hlo (fun i a ha => by rw [hdu]; exact (hgrad i a ha).1) l hl x
  have hdg (i : Axis) : partialD g i = σ • (fun x => r x * partialD f i x) := by
    have hlog (x : Space3) :
        partialD (fun y => Real.log (u y)) i x = r x * partialD u i x := by
      have h := ((hu 1).differentiable one_ne_zero x).hasFDerivAt.log (hu_pos x).ne'
      change fderiv ℝ (fun y => Real.log (u y)) x (axis i) = _
      rw [h.fderiv]
      rfl
    change partialD (fun x => σ * Real.log (u x)) i = _
    rw [partialD_scale]
    funext x
    rw [hlog, hdu]
    rfl
  have hjet (i : Axis) (l : List Axis) (hl : l.length ≤ 10) :
      MemLp (spatialDerivative (partialD g i) l) 2 volume ∧
        lpNorm (spatialDerivative (partialD g i) l) 2 volume ≤ 1024 * (A * B) := by
    obtain ⟨hm, hb⟩ := frame_log_product_l2 hr (fun n => partialD_smooth (hf (n + 1)) i)
      hA hB l hl hr_bound (fun a ha => (hgrad i a ha).2)
    rw [hdg, radial_word_scale]
    refine ⟨hm.const_smul σ, ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg σ)).trans
      (mul_le_of_le_one_left (by positivity) hσ)
  exact ⟨fun i => ⟨fun n => partialD_smooth (hg (n + 1)) i,
    fun l hl => (hjet i l hl).1⟩, fun i l hl => (hjet i l hl).2⟩

end QG.Scalar.Fields
