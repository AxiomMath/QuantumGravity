import QG.Scalar.Laboratory.Paths.PathComovingGram
import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberBound

/-! Uniform mass of the masked physical cubic in the original white prefix. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Boson

private theorem resetMask_cubicMass (T : ℕ → ℕ → ℕ → ℝ)
    (h₁ : ∀ i a d, T i a d = T a i d) (h₂ : ∀ i a d, T i a d = T i d a)
    (m n : ℕ) :
    (∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, resetMask T m i.val a.val d.val ^ 2) ≤
      3 * ∑ i ∈ Finset.range m, ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2 := by
  let q (i a d : ℕ) := if i < m then T i a d ^ 2 else 0
  have hq (i a d : ℕ) : 0 ≤ q i a d := by unfold q; split <;> positivity
  have hpoint (i a d : ℕ) : resetMask T m i a d ^ 2 ≤ q i a d + q a i d + q d i a := by
    by_cases hi : i < m
    · rw [resetMask, ite_eq_left (Or.inl hi), show q i a d = T i a d ^ 2 from ite_eq_left hi]
      linarith only [hq a i d, hq d i a]
    by_cases ha : a < m
    · rw [resetMask, ite_eq_left (Or.inr (Or.inl ha)), h₁ i a d,
        show q a i d = T a i d ^ 2 from ite_eq_left ha]
      linarith only [hq i a d, hq d i a]
    by_cases hd : d < m
    · rw [resetMask, ite_eq_left (Or.inr (Or.inr hd)), h₂ i a d, h₁ i d a,
        show q d i a = T d i a ^ 2 from ite_eq_left hd]
      linarith only [hq i a d, hq a i d]
    · simp [resetMask, q, hi, ha, hd]
  have h₀ : (∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q i.val a.val d.val) ≤
      ∑ i ∈ Finset.range m, ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2 := by
    have hrange : (∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q i.val a.val d.val) =
        ∑ i ∈ Finset.range n, ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, q i a d := by
      calc
        _ = ∑ i : Fin n, ∑ a : Fin n, ∑ d ∈ Finset.range n, q i.val a.val d :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Fin.sum_univ_eq_sum_range (q i.val a.val) n
        _ = ∑ i : Fin n, ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, q i.val a d :=
          Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range
            (fun a => ∑ d ∈ Finset.range n, q i.val a d) n
        _ = _ := Fin.sum_univ_eq_sum_range (fun i =>
          ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, q i a d) n
    rw [hrange]
    have he (i : ℕ) : (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, q i a d) =
        if i < m then (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2) else 0 := by
      by_cases hi : i < m <;> simp [q, hi]
    simp_rw [he]
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun d _ => sq_nonneg _)
  have hswap₁ : (∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q a.val i.val d.val) =
      ∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q i.val a.val d.val := Finset.sum_comm
  have hswap₂ : (∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q d.val i.val a.val) =
      ∑ i : Fin n, ∑ a : Fin n, ∑ d : Fin n, q i.val a.val d.val := by
    calc
      _ = ∑ i : Fin n, ∑ d : Fin n, ∑ a : Fin n, q d.val i.val a.val :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ =>
    hpoint i.val a.val d.val).trans
  simp only [Finset.sum_add_distrib, hswap₁, hswap₂]
  linarith only [h₀]

/-- Masking the physical cubic to entries meeting the fixed reset head
bounds its coefficient square sum uniformly in the full prefix and the cut.
The bound only uses the weighted one-leg moments of the fixed head. -/
theorem pathReset_comovingCubicMass {c : Constants} (b : WhiteBasis) (m : ℕ)
    (hm : ∀ i < m, ∀ a : Component, Integrable (fun p : Space3 =>
      (1 + ‖p‖ ^ 2) ^ 2 * ‖Boson.frame b i p a‖ ^ 2)) :
    ∃ C₀ > (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L) (n : ℕ),
      let B (i a d : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
      cubicCoefficientSq B ≤ 3 * ((Fintype.card (Spins 3) : ℝ) * resetRowCost C₀ L *
        ∑ i : Fin m, ∑ a : Spins 3, resetMoment (Boson.frame b i.val) (a 0)) := by
  obtain ⟨C₀, hC₀, hphysical⟩ := resetPhysicalSymbol_exists c
  refine ⟨C₀, hC₀, fun A L hL n => ?_⟩
  obtain ⟨K, hKm, _, hK, hCoeff⟩ := hphysical A
  let T := comovingResetCoeff A hL b
  let P (i : ℕ) := ∑ a : Spins 3, resetMoment (Boson.frame b i) (a 0)
  let D := (Fintype.card (Spins 3) : ℝ) * resetRowCost C₀ L
  have hS (i : ℕ) (hi : i < m) :
      ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2 ≤ D * P i := by
    obtain ⟨u, hEq, _, hscalar⟩ := resetComovingSlice A b hL hKm hK hCoeff i (hm i hi)
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ d ∈ Finset.range n, ‖(u d).val‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro d _
        simpa only [hEq, Real.norm_eq_abs, sq_abs, T, comovingResetCoeff] using
          b.orthonormal.sum_inner_products_le (s := Finset.range n) (u d).val
      _ ≤ _ := by simpa only [D, P, mul_assoc] using hscalar n
  dsimp only
  rw [cubicCoefficientSq_eq]
  refine (resetMask_cubicMass T (fun i a d => A.swap₁ _ _ _) (fun i a d => A.swap₂ _ _ _) m n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fin.sum_univ_eq_sum_range P m, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hS i (Finset.mem_range.mp hi)

end QG.Scalar.Laboratory
