import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberLowering

/-! Exact square sums for weighted ordered removal words on the Hermite core. -/

noncomputable section

open QG.ScalarModel QG.Oscillator
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

local notation "G" => core hh U
local notation "W" => weight hh U

private theorem create_weight_remove (f : Occupation n → ℝ) (i : Fin n) :
    create hbar i * W f * annihilate hbar i =
      W (fun m => (m i : ℝ) * f (m - step i)) := by
  apply (polyBasis hh U).ext
  intro m
  simp only [polyBasis_apply, Module.End.mul_apply, weight_unitPoly]
  by_cases hi : m i = 0
  · simp [unitPoly_annihilate hh U, hi]
  have he := tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))
  have hm : (m - step i) i + 1 = m i := by
    simpa only [Pi.add_apply, step_self] using congrFun he i
  have hm' : ((m - step i) i : ℝ) + 1 = (m i : ℝ) := by exact_mod_cast hm
  rw [unitPoly_annihilate, map_smul, weight_unitPoly, map_smul, map_smul, unitPoly_create,
    hm', he]
  simp only [smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]

private theorem removal_weight_form (f : Occupation n → ℝ) (i : Fin n) (p : CorePoly n) :
    ⟪G (annihilate hbar i p), G (W f (annihilate hbar i p))⟫_ℂ =
      ⟪G p, G (W (fun m => (m i : ℝ) * f (m - step i)) p)⟫_ℂ := by
  rw [core_annihilate_inner]
  exact congrArg (fun y => ⟪G p, G y⟫_ℂ)
    (LinearMap.congr_fun (create_weight_remove hh U f i) p)

/-- Sum of squared core outputs over all choices of weighted removal indices. -/
def oneDateRemovalWordsSq (a : List (Fin n → ℝ))
    (f : Occupation n → ℝ) (p : CorePoly n) : ℝ :=
  match a with
  | [] => ‖G (W f p)‖^2
  | w :: rest => ∑ i, (w i)^2 * oneDateRemovalWordsSq rest f (annihilate hbar i p)

/-- Diagonal occupation multiplier of the same squared removal sum. -/
def oneDateRemovalWordsSymbol (a : List (Fin n → ℝ))
    (f : Occupation n → ℝ) (m : Occupation n) : ℝ :=
  match a with
  | [] => f m ^ 2
  | w :: rest => ∑ i, (w i)^2 * (m i : ℝ) * oneDateRemovalWordsSymbol rest f (m - step i)

/-- The square sum over an ordered word with individual weights on its
removed coordinates is a diagonal form in the original occupations.
The formula permits exactly one marked weight and any word length. -/
theorem oneDateRemovalWordsSq_eq (a : List (Fin n → ℝ))
    (f : Occupation n → ℝ) (p : CorePoly n) :
    oneDateRemovalWordsSq hh U a f p =
      (⟪G p, G (W (oneDateRemovalWordsSymbol a f) p)⟫_ℂ).re := by
  induction a generalizing p with
  | nil =>
    change ‖G (W f p)‖^2 = (⟪G p, G (W (fun m => f m ^ 2) p)⟫_ℂ).re
    rw [weight_norm_sq, weight_form]
  | cons w rest ih =>
    simp only [oneDateRemovalWordsSq, ih, removal_weight_form hh U, weight_form, oneDateRemovalWordsSymbol]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem remove_level_le (m : Occupation n) (i : Fin n) :
    level (m - step i) ≤ level m :=
  Finset.sum_le_sum fun _ _ => Nat.sub_le _ _

/-- On each occupation, the unweighted ordered-word mass is bounded by
the corresponding power of the original number. -/
theorem oneDateRemovalWordsSymbol_unweighted (r : ℕ) (m : Occupation n) :
    oneDateRemovalWordsSymbol (List.replicate r (fun _ : Fin n => 1)) (fun _ => 1) m ≤
      (level m : ℝ)^r := by
  induction r generalizing m with
  | zero => simp [oneDateRemovalWordsSymbol]
  | succ r ih =>
    simp only [List.replicate_succ, oneDateRemovalWordsSymbol, one_pow, one_mul]
    calc
      _ ≤ ∑ i : Fin n, (m i : ℝ) * (level m : ℝ)^r := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left ((ih _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast remove_level_le m i) _)) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, ← level, pow_succ, mul_comm]

/-- One designated weighted removal followed by an ordinary word costs
exactly one weighted occupation sum, times the unweighted count price. -/
theorem oneDateRemovalWordsSymbol_marked (r : ℕ) (w : Fin n → ℝ) (m : Occupation n) :
    oneDateRemovalWordsSymbol (w :: List.replicate r (fun _ : Fin n => 1)) (fun _ => 1) m ≤
      (∑ i, (w i)^2 * (m i : ℝ)) * (level m : ℝ)^r := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    ((oneDateRemovalWordsSymbol_unweighted r (m - step i)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast remove_level_le m i) _))
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

/-- The marked slot can occur anywhere in the ordinary ordered word,
with the same count price and with no additional weighted removals. -/
theorem oneDateRemovalWordsSymbol_marked_at (l r : ℕ) (w : Fin n → ℝ) (m : Occupation n) :
    oneDateRemovalWordsSymbol
      (List.replicate l (fun _ : Fin n => 1) ++
        (w :: List.replicate r (fun _ : Fin n => 1))) (fun _ => 1) m ≤
      (∑ i, (w i)^2 * (m i : ℝ)) * (level m : ℝ)^(l+r) := by
  induction l generalizing m with
  | zero => simpa using oneDateRemovalWordsSymbol_marked r w m
  | succ l ih =>
    simp only [List.replicate_succ, List.cons_append, oneDateRemovalWordsSymbol, one_pow, one_mul]
    have hWeight (i : Fin n) :
        (∑ j, (w j)^2 * ((m - step i) j : ℝ)) ≤ ∑ j, (w j)^2 * (m j : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (m j) ((step i) j)) (sq_nonneg _)
    calc
      _ ≤ ∑ i, (m i : ℝ) * ((∑ j, (w j)^2 * (m j : ℝ)) * (level m : ℝ)^(l+r)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (ih _).trans
        exact mul_le_mul (hWeight i) (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast remove_level_le m i) _) (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← level, Nat.succ_add, pow_succ]
        ring

end QG.Scalar.Laboratory
