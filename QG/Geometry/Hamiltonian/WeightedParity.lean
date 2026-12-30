import QG.Geometry.Constraints.GaugePlanes
import QG.Geometry.Constraints.WeightedTT

/-! Momentum reversal and scalar parity on the completed data and potential spaces. -/

noncomputable section

namespace QG.Geometry.Parity
open ScalarModel

variable (e : Parity)

private def negateRight (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] : A × B →L[ℝ] A × B :=
  (ContinuousLinearMap.id ℝ A).prodMap (-ContinuousLinearMap.id ℝ B)

/-- The two label parities act componentwise by signs on the completion. -/
def dataMap (s : ℕ) : FreeData s →L[ℝ] FreeData s :=
  match e with
  | .reversal => negateRight _ _
  | .scalar =>
    (negateRight (Axis → Axis → Sob (s + 3) 0) (Sob (s + 3) 0)).prodMap
      (negateRight (Axis → Axis → Sob (s + 2) 1) (Sob (s + 2) 1))

/-- Momentum reversal negates the vector potential and scalar parity fixes both potentials. -/
def potentialMap (s : ℕ) : Unknown s →L[ℝ] Unknown s :=
  match e with
  | .reversal => negateRight _ _
  | .scalar => ContinuousLinearMap.id ℝ _

private theorem negateRight_includeSlice (n d : ℕ) (a : Slice) :
    negateRight (Axis → Axis → Sob n d) (Sob n d) (includeSlice n d a) =
      includeSlice n d (a.1, -a.2) := by
  change ((fun i j => includeTest n d (a.1.val i j)), -(includeTest n d a.2)) =
    ((fun i j => includeTest n d (a.1.val i j)), includeTest n d (-a.2))
  rw [map_neg]

theorem dataMap_label (s : ℕ) (z : Label) :
    e.dataMap s (includeLabel s z) = includeLabel s (e.act z) := by
  cases e with
  | reversal =>
    change (includeSlice (s + 3) 0 z.1, -includeSlice (s + 2) 1 z.2) =
      (includeSlice (s + 3) 0 z.1, includeSlice (s + 2) 1 (-z.2))
    rw [map_neg]
  | scalar =>
    exact Prod.ext (negateRight_includeSlice (s + 3) 0 z.1)
      (negateRight_includeSlice (s + 2) 1 z.2)

theorem potentialMap_apply {s : ℕ} (u : Unknown s) : e.potentialMap s u = e.unknown u := by
  cases e <;> rfl

theorem norm_dataMap {s : ℕ} (Z : FreeData s) : ‖e.dataMap s Z‖ = ‖Z‖ := by
  cases e with
  | reversal =>
    change ‖(Z.1, -Z.2)‖ = ‖Z‖
    simp only [Prod.norm_def, norm_neg]
  | scalar =>
    change ‖((Z.1.1, -Z.1.2), (Z.2.1, -Z.2.2))‖ = ‖Z‖
    simp only [Prod.norm_def, norm_neg]

theorem norm_potentialMap {s : ℕ} (u : Unknown s) : ‖e.potentialMap s u‖ = ‖u‖ := by
  cases e with
  | reversal =>
    change ‖(u.1, -u.2)‖ = ‖u‖
    simp only [Prod.norm_def, norm_neg]
  | scalar => rfl

theorem dataMap_tt {s : ℕ} {Z : FreeData s} (ht : (readData Z).IsTT) :
    (readData (e.dataMap s Z)).IsTT := by
  cases e with
  | scalar => exact ht
  | reversal =>
    refine ⟨ht.1, ?_⟩
    have hp : (readData (reversal.dataMap s Z)).p = -(readData Z).p := by
      funext i j x
      exact map_neg (sobEval (s + 1) 1 x) (Z.2.1 i j)
    rw [hp]
    have h := ht.2
    refine ⟨fun i j => by simp only [Pi.neg_apply, h.symm i j], ?_, ?_⟩
    · intro x
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, h.trace, neg_zero]
    · intro j x
      change (∑ i, partialD (-(readData Z).p i j) i x) = 0
      simp only [partialD_neg, Pi.neg_apply, Finset.sum_neg_distrib, h.div, neg_zero]

end QG.Geometry.Parity
