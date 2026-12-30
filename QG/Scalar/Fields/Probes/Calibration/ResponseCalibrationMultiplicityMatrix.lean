import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMultiplicityWeights

/-! The occupation-order error on finite joint sectors with arbitrary spectators. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields

variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [∀ j, DecidableEq (I j)] in
/-- The matrix error from changing a divided quintic to creator-left
order keeps the exact occupation shift. Summing over that partial
bijection costs the norms of the two spectator-valued superpositions. -/
theorem responseCalibration_five_order_multiplicity_matrix_le
    (R T : Finset (∀ j, I j → ℕ)) (u v : (∀ j, I j → ℕ) → E)
    (p q : ∀ j, I j → ℕ) (n : J → ℕ) (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j)
    (hdeg : ∑ j, ∑ i, (p j i + q j i) = 5)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hscale : ∀ j, (n j + 5 : ℕ) ≤ (M*r)^2) :
    ‖∑ b ∈ T, ∑ a ∈ R,
        (responseCalibrationDividedEntry I a b p q r - responseCalibrationWickEntry I a b p q r) *
          ⟪v b, u a⟫_ℂ‖ ≤
      (M^5 * responseCalibrationPairedSlots I p q / r^2) *
        (Real.sqrt (∑ a ∈ R, ‖u a‖^2) * Real.sqrt (∑ b ∈ T, ‖v b‖^2)) := by
  classical
  let D (a b : ∀ j, I j → ℕ) := responseCalibrationDividedEntry I a b p q r -
    responseCalibrationWickEntry I a b p q r
  let f (a : ∀ j, I j → ℕ) := a + q - p
  let S := R.filter fun a => f a ∈ T ∧ a + q = f a + p
  let C := M^5 * responseCalibrationPairedSlots I p q / r^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf (a b : ∀ j, I j → ℕ) (h : a + q = b + p) : f a = b := by
    change a + q - p = b
    rw [h, add_tsub_cancel_right]
  have hZero (a b : ∀ j, I j → ℕ) (h : a + q ≠ b + p) : D a b = 0 := by
    simp [D, responseCalibrationDividedEntry, responseCalibrationWickEntry, h]
  have hSub : S ⊆ R := Finset.filter_subset _ _
  have hMap (a) (ha : a ∈ S) : f a ∈ T ∧ a + q = f a + p :=
    (Finset.mem_filter.mp ha).2
  have hInjective : Set.InjOn f ↑S := by
    intro a ha b hb hab
    apply add_right_cancel (b := q)
    rw [(hMap a ha).2, (hMap b hb).2, hab]
  have hsum : (∑ b ∈ T, ∑ a ∈ R, D a b * ⟪v b, u a⟫_ℂ) =
      ∑ a ∈ S, D a (f a) * ⟪v (f a), u a⟫_ℂ := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset (f := fun a => ∑ b ∈ T, D a b * ⟪v b, u a⟫_ℂ) hSub]
    · apply Finset.sum_congr rfl
      intro a ha
      refine Finset.sum_eq_single_of_mem (f a) (hMap a ha).1 ?_
      intro b _ hb
      rw [hZero a b (fun h => hb (hf a b h).symm), zero_mul]
    · intro a ha hSa
      apply Finset.sum_eq_zero
      intro b hb
      rw [hZero a b (fun h => hSa (Finset.mem_filter.mpr ⟨ha, hf a b h ▸ hb, hf a b h ▸ h⟩)), zero_mul]
  change ‖∑ b ∈ T, ∑ a ∈ R, D a b * ⟪v b, u a⟫_ℂ‖ ≤ _
  rw [hsum]
  refine (norm_sum_le S _).trans ?_
  have hPair (a : ∀ j, I j → ℕ) (ha : a ∈ S) :
      ‖D a (f a) * ⟪v (f a), u a⟫_ℂ‖ ≤ C * (‖u a‖ * ‖v (f a)‖) := by
    rw [norm_mul, mul_comm ‖u a‖]
    exact mul_le_mul (responseCalibration_five_order_multiplicity_entry_le I a (f a) p q n (hn a (hSub ha))
      hdeg r M hr hM hscale) (norm_inner_le_norm _ _) (norm_nonneg _) hC
  refine (Finset.sum_le_sum hPair).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun a => ‖u a‖) (fun a => ‖v (f a)‖)).trans ?_
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hSub fun a _ _ => sq_nonneg ‖u a‖)
  · apply Real.sqrt_le_sqrt
    rw [← Finset.sum_image (f := fun b => ‖v b‖^2) hInjective]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun a ha => (hMap a ha).1) (fun b _ _ => sq_nonneg ‖v b‖)
  · positivity
  · positivity

end QG.Scalar.Fields
