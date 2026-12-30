import QG.Scalar.Scattering.Collision.Occupation.AddedMarkSupport

/-! The full added block on the conserving measure, after summing the
three possible distinguished slots. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem norm_marked_true_sub_false_sq_le (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    ‖marked A c true p q i j - marked A c false p q i j‖^2 ≤
      3 * ∑ a, ‖addedMarkSlot A c p q a i j‖^2 := by
  let f (a : Fin 3) := addedMarkSlot A c p q a i j
  rw [marked_true_sub_false_eq_sum_addedMarkSlot]
  change ‖∑ a, f a‖ ^ 2 ≤ 3 * ∑ a, ‖f a‖^2
  have h := (sq_le_sq₀ (norm_nonneg (∑ a, f a))
    (Finset.sum_nonneg fun a _ => norm_nonneg (f a))).mpr (norm_sum_le Finset.univ f)
  simp only [Fin.sum_univ_three] at h ⊢
  nlinarith only [h, sq_nonneg (‖f 0‖ - ‖f 1‖), sq_nonneg (‖f 0‖ - ‖f 2‖),
    sq_nonneg (‖f 1‖ - ‖f 2‖)]

/-- Boost-uniform squared coarea estimate for the difference of the two
canonical marked blocks on each spin entry and on any measurable
common-total localization in the small-mass range. -/
theorem exists_lintegral_addedMark_block_on_total_set_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (S : Set Four),
      A.Rs ≤ 1/2 → MeasurableSet S → S ⊆ futureCone →
      (∀ P ∈ S, c.vertex * invariantMass P < 1) →
      ∀ (i : Spins 2) (j : Spins 3),
      (∫⁻ z in (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
        ENNReal.ofReal (‖marked A c true z.1 z.2 i j - marked A c false z.1 z.2 i j‖^2)
          ∂conservingMeasure 2 3) ≤
        9 * (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
          ∫⁻ P in S, let m := invariantMass P
                     let z := c.vertex * m
                     addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z) := by
  obtain ⟨C, hC, b, hslot⟩ := exists_lintegral_addedMark_all_slots_on_total_set_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A S hA hS hSF hz i j
  let U := (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S
  let f (a : Fin 3) (z : Shell 2 × Shell 3) :=
    ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2)
  let G := ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
    ∫⁻ P in S, let m := invariantMass P
               let z := c.vertex * m
               addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z
  have hf (a : Fin 3) : Measurable (f a) :=
    ((measurable_addedMarkSlot A c a i j).norm.pow_const 2).ennreal_ofReal
  have hentry (a : Fin 3) :
      (∫⁻ z in U, f a z ∂conservingMeasure 2 3) ≤ G := by
    rw [show (∫⁻ z in U, f a z ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranchAt a ∩ U, f a z ∂conservingMeasure 2 3 from
        lintegral_addedMarkSlot_full_eq_branch A c hA a i j]
    exact hslot A S hA hS hSF hz a i j
  change _ ≤ 9 * G
  calc
    _ ≤ ∫⁻ z in U, 3 * (∑ a, f a z) ∂conservingMeasure 2 3 := by
      apply lintegral_mono
      intro z
      have h := ENNReal.ofReal_le_ofReal (norm_marked_true_sub_false_sq_le A c z.1 z.2 i j)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
      exact h
    _ = 3 * ∑ a, ∫⁻ z in U, f a z ∂conservingMeasure 2 3 := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ (fun a _ => hf a)]
    _ ≤ 3 * ∑ _a : Fin 3, G := by gcongr; exact hentry _
    _ = 9 * G := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
                     rw [← mul_assoc]; norm_num

end QG.Scalar.Scattering
