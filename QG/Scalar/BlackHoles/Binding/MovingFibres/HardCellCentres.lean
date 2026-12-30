import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellGrid
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthCoordinates

/-! Countably many separated centres in one regular length chart.
The seventh length distinguishes dyads and the final length restores
the exact unit total. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical

namespace QG.Scalar.Binding.HardCellCentres

open MovingHardQuotient HardCellGrid

private def step {n : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ) (i : ℕ) : Fin (n+1) → ℝ :=
  (∑ j : Fin 7, Pi.single (e j).castSucc (δ * center i j)) +
    Pi.single (Fin.last n) (-(∑ j : Fin 7, δ * center i j))

private theorem step_sum {n : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ) (i : ℕ) :
    ∑ k, step e δ i k = 0 := by
  simp only [step, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Fintype.sum_pi_single']
  rw [Finset.sum_comm]
  simp

private theorem step_at {n : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ) (i : ℕ) (j : Fin 7) :
    step e δ i (e j).castSucc = δ * center i j := by
  simp only [step, Pi.add_apply, Finset.sum_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last (e j)),
    add_zero]
  rw [Finset.sum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro k _ hkj
    exact Pi.single_eq_of_ne (fun h => hkj.symm (e.injective (Fin.castSucc_injective _ h))) _
  · simp

private theorem step_norm {n : ℕ} (e : Fin 7 ↪ Fin n) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) :
    ‖step e δ i‖ ≤ 14 * δ := by
  have h (k : Fin (n+1)) (t : ℝ) : ‖(Pi.single k t : Fin (n+1) → ℝ)‖ ≤ ‖t‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    by_cases hj : j = k
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj]
  have ht (j : Fin 7) : ‖δ * center i j‖ ≤ δ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (center_abs_le_one i j)
  have hsum : ∑ j : Fin 7, ‖δ * center i j‖ ≤ 7 * δ :=
    (Finset.sum_le_sum fun j _ => ht j).trans_eq (by norm_num [Finset.sum_const])
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) =>
      h (e j).castSucc (δ * center i j))
  have h₂ := h (Fin.last n) (-(∑ j : Fin 7, δ * center i j))
  rw [norm_neg] at h₂
  have hsum' : ‖∑ j : Fin 7, δ * center i j‖ ≤ 7 * δ := (norm_sum_le _ _).trans hsum
  exact (add_le_add (h₁.trans hsum) (h₂.trans hsum')).trans_eq (by ring)

/-- The physical half-width for each label is one fixed multiple of
its grid width. All centres lie in the same allowed chart. -/
theorem centres {m : ℕ} (F : Bands (m+2)) (e : Fin 7 ↪ Fin (m+1))
    {y : Shell (m+2)} (hy : y ∈ F.sets 0) {ε : ℝ} (hε : 0 < ε)
    (hChart : ∀ t : Fin (m+2) → ℝ, dist t (fun j => ‖y j‖) < ε →
      (∑ j, t j) = 1 → ∃ z ∈ F.sets 0, ∀ j, ‖z j‖ = t j) :
    ∃ (a : ℝ) (Y : ℕ → Shell (m+2)), 0 < a ∧ a ≤ 1 ∧ a ≤ ε ∧
      (∀ i, Y i ∈ F.sets 0 ∧ dist (fun j => ‖Y i j‖) (fun j => ‖y j‖) < ε) ∧
      ∀ i j, i ≠ j → ∃ k : Fin 7, a * width i + a * width j ≤
        |‖Y i (e k).castSucc‖ ^ 2 - ‖Y j (e k).castSucc‖ ^ 2| := by
  let δ := ε / 16
  have hδ : 0 < δ := by unfold δ; positivity
  let t := fun i => (fun j => ‖y j‖) + step e δ i
  have hd (i) : dist (t i) (fun j => ‖y j‖) < ε := by
    rw [dist_eq_norm,show t i - (fun j => ‖y j‖) = step e δ i from add_sub_cancel_left _ _]
    exact (step_norm e hδ i).trans_lt (by unfold δ; linarith)
  have ht (i) : ∑ j, t i j = 1 := by
    simp only [t, Pi.add_apply, Finset.sum_add_distrib, step_sum, add_zero]
    exact (F.subset 0 hy).1.2
  choose Y hY heq using fun i => hChart (t i) (hd i) (ht i)
  let L : ℝ := (99/100) / ((m+2 : ℕ) : ℝ)
  have hL : 0 < L := by unfold L; positivity
  let a := min (min 1 ε) (L * δ)
  have ha : 0 < a := lt_min (lt_min one_pos hε) (mul_pos hL hδ)
  refine ⟨a,Y,ha,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),fun i => ⟨hY i,?_⟩,?_⟩
  · simp only [heq]; exact hd i
  intro i j hij
  obtain ⟨k,hk⟩ := separated hij
  let t₀ := (e k).castSucc
  have hdiff : |‖Y i t₀‖ - ‖Y j t₀‖| = δ * |center i k - center j k| := by
    simp only [heq,t,Pi.add_apply,t₀,step_at,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hδ]
  have hlo : L ≤ ‖Y i t₀‖ + ‖Y j t₀‖ :=
    le_add_of_le_of_nonneg (((F.subset 0 (hY i)).2.1 t₀).1.le) (norm_nonneg _)
  use k
  change _ ≤ |‖Y i t₀‖ ^ 2 - ‖Y j t₀‖ ^ 2|
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    hdiff,← mul_add]
  calc
    _ ≤ (L * δ) * |center i k - center j k| :=
      mul_le_mul (min_le_right _ _) hk (add_nonneg (width_pos _).le (width_pos _).le)
        (mul_pos hL hδ).le
    _ = L * (δ * |center i k - center j k|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)

end QG.Scalar.Binding.HardCellCentres
