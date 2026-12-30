import QG.Scalar.BlackHoles.Records.Histories.ContactLaw

/-! The finite history law, its support and its monotone energy process. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private def prefixWeight (s : Finset t.Port) (π : Path t) :=
  ∏ u ∈ s, contactLaw t u (prior t π u.val) (π u).val

theorem prior_single (π : Path t) (u : t.Port) (k : Fin (s₀+1)) {m : ℕ}
    (hm : m ≤ u.val) : prior t (π + Pi.single u k) m = prior t π m := by
  unfold prior
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · have hju : j ≠ u := ne_of_lt (show j < u from hj.trans_le hm)
    simp only [Pi.add_apply,Pi.single_eq_of_ne hju,add_zero]
  · simp only [ite_eq_right hj]

private theorem sum_step (hR : 0 < R) (s : Finset t.Port) (u : t.Port) (hu : ∀ j ∈ s, j < u) :
    (s₀+1:ℝ) * (∑ π, prefixWeight t (insert u s) π) = ∑ π, prefixWeight t s π := by
  have hnot : u ∉ s := fun h => (hu u h).false
  let shift (k : Fin (s₀+1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hshift (k : Fin (s₀+1)) (π : Path t) :
      prefixWeight t (insert u s) (shift k π) =
        contactLaw t u (prior t π u.val) (π u + k).val * prefixWeight t s π := by
    unfold prefixWeight
    rw [Finset.prod_insert hnot]
    rw [show shift k π = π + Pi.single u k from rfl]
    rw [prior_single t π u k le_rfl,Pi.add_apply,Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hju := hu j hj
    rw [prior_single t π u k (Fin.le_iff_val_le_val.mp hju.le),Pi.add_apply,
      Pi.single_eq_of_ne hju.ne,add_zero]
  calc
    _ = ∑ _ : Fin (s₀+1), ∑ π, prefixWeight t (insert u s) π := by simp
    _ = ∑ k : Fin (s₀+1), ∑ π, prefixWeight t (insert u s) (shift k π) := by
      exact Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [hshift,← Finset.sum_mul]
      have hs : prior t π u.val ≤ s₀ := Nat.sub_le _ _
      have hsum := Equiv.sum_comp (Equiv.addLeft (π u))
        (fun k : Fin (s₀+1) => contactLaw t u (prior t π u.val) k.val)
      change (∑ k, contactLaw t u (prior t π u.val) (π u + k).val) = _ at hsum
      rw [hsum,contactLaw_sum t hR u hs,one_mul]

theorem path_probability_sum (hR : 0 < R) : ∑ π, probability t π = 1 := by
  have h (s : Finset t.Port) :
      (s₀+1:ℝ) ^ s.card * (∑ π, prefixWeight t s π) = (s₀+1:ℝ) ^ Fintype.card t.Port := by
    induction s using Finset.induction_on_max with
    | empty => simp [prefixWeight,Driven.Path]
    | insert u s hu ih =>
      rw [Finset.card_insert_of_notMem (fun h => (hu u h).false),pow_succ,mul_assoc,
        sum_step t hR s u hu,ih]
  have he := h Finset.univ
  rw [Finset.card_univ] at he
  exact (mul_left_cancel₀ (by positivity : (s₀+1:ℝ)^Fintype.card t.Port ≠ 0))
    (he.trans (mul_one _).symm)

theorem path_probability_nonneg (hR : 0 < R) (π : Path t) : 0 ≤ probability t π :=
  Finset.prod_nonneg fun u _ => contactLaw_nonneg t hR u _ _

theorem prior_antitone (π : Path t) : Antitone (prior t π) := by
  intro m n h
  apply Nat.sub_le_sub_left
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : u.val < m
  · rw [ite_eq_left hu,ite_eq_left (hu.trans_le h)]
  · rw [ite_eq_right hu]
    exact Nat.zero_le _

theorem meanEnergy_antitone (hR : 0 < R) : Antitone (meanEnergy t) := by
  intro x y hxy
  have hcard := Finset.card_le_card (show (Finset.univ.filter fun u => t.date u ≤ x) ⊆
      (Finset.univ.filter fun u => t.date u ≤ y) from fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.trans hxy⟩)
  exact Finset.sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (prior_antitone t π hcard)) (div_pos d.positive.2.1 hR).le)
      (path_probability_nonneg t hR π)

theorem meanEnergy_bounds (hR : 0 < R) (x : ℝ) :
    meanEnergy t x ∈ Set.Icc 0 (massLevel d R s₀) := by
  have hg := (div_pos d.positive.2.1 hR).le
  refine ⟨Finset.sum_nonneg (fun π _ => mul_nonneg (path_probability_nonneg t hR π)
    (mul_nonneg (Nat.cast_nonneg _) hg)),?_⟩
  calc
    _ ≤ ∑ π, probability t π * massLevel d R s₀ := by
      refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (path_probability_nonneg t hR π)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hg
    _ = _ := by rw [← Finset.sum_mul,path_probability_sum t hR,one_mul]

end QG.Scalar.Records
